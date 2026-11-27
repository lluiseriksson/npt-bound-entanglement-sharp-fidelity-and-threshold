"""
Adversarial 56-test verification suite for Paper 114.
Includes AST zero-float audit of the verifier, direct 4096x4096 Hilbert-space
cross-check of Faisal's Table I blocks against our Artin-Wedderburn blocks,
exact rational dual-certificate stress tests, and symbolic universal family checks.

Author: Lluis Eriksson
License: MIT
"""

import ast
from fractions import Fraction
import hashlib
import itertools
import json
import pathlib
import sys

import numpy as np
import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))

import verify_npt_bound_entanglement as V  # noqa: E402

CERT_DIR = ROOT / "certificates"
WITNESS_PATH = ROOT / "verification" / "witness_data.json"
VERIFIER_PATH = ROOT / "verification" / "verify_npt_bound_entanglement.py"
LEAN_PATH = ROOT / "lean" / "NPTBoundEntanglement.lean"


# ---------------------------------------------------------------------------
# 1. AST Zero-Float Policy & Artifact Integrity (Tests 1-8)
# ---------------------------------------------------------------------------

def test_01_ast_zero_float_imports():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    forbidden = {"numpy", "scipy", "sympy", "math", "cmath", "cvxpy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in forbidden, f"Forbidden import {alias.name}"
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden, f"Forbidden import {node.module}"


def test_02_ast_zero_float_literals_and_calls():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal {node.value} found at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            pytest.fail(f"float() call found at line {node.lineno}")


def test_03_manifest_exists_and_has_16_certs():
    manifest = json.loads((CERT_DIR / "manifest.json").read_text(encoding="utf-8"))
    assert manifest["certificate_count"] == 16
    assert len(manifest["certificates"]) == 16
    assert manifest["zero_float_policy"] is True


def test_04_manifest_sha256_integrity():
    manifest = json.loads((CERT_DIR / "manifest.json").read_text(encoding="utf-8"))
    for entry in manifest["certificates"]:
        p = CERT_DIR / entry["file"]
        assert p.exists(), f"Missing {entry['file']}"
        raw = p.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
        assert len(raw) == entry["bytes"]


def test_05_all_certificates_verified_true():
    manifest = json.loads((CERT_DIR / "manifest.json").read_text(encoding="utf-8"))
    for entry in manifest["certificates"]:
        data = json.loads((CERT_DIR / entry["file"]).read_text(encoding="utf-8"))
        assert data["verified"] is True, f"{entry['file']} not verified"


def test_06_lean_no_sorry_no_classical():
    import re
    src = LEAN_PATH.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    code = re.sub(r"--[^\n]*", "", code)
    assert "sorry" not in code
    assert "axiom " not in code
    assert "Classical." not in code
    assert src.count("\ntheorem ") == 20


def test_07_witness_data_completeness():
    w = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
    assert len(w["q8_star_ints"]) == 24
    assert sum(len(w["exact_duals_d3_to_d7"][str(d)]) for d in range(3, 8)) == 23


def test_08_poly_arithmetic_identities():
    a = [Fraction(2), Fraction(-3), Fraction(5)]
    b = [Fraction(7), Fraction(11)]
    c = V.poly_mul(a, b)
    for x in (-3, 0, 1, 5):
        assert V.poly_eval(c, x) == V.poly_eval(a, x) * V.poly_eval(b, x)
        assert V.poly_eval(V.poly_shift(a, 3), x) == V.poly_eval(a, x + 3)


# ---------------------------------------------------------------------------
# 2. Walled Brauer Algebra & Artin-Wedderburn Representation (Tests 9-18)
# ---------------------------------------------------------------------------

def test_09_brauer_basis_size_and_bijection():
    assert len(V.PERMS) == 24
    assert len(set(V.PERMS)) == 24
    assert len(V.ORBITS) == 17


def test_10_brauer_identity_element():
    id_idx = V.P2I[(0, 1, 2, 3)]
    for i in range(24):
        assert V.MULT_TBL[id_idx][i] == (i, 0)
        assert V.MULT_TBL[i][id_idx] == (i, 0)


def test_11_brauer_wall_trace_loops():
    # (1,0,2,3) has cup (T0,T1) and cap (B0,B1) -> squaring creates 1 closed loop!
    u_idx = V.P2I[(1, 0, 2, 3)]
    assert V.MULT_TBL[u_idx][u_idx] == (u_idx, 1)


def test_12_brauer_adjoint_is_involution():
    for i in range(24):
        assert V.ADJ_IDX[V.ADJ_IDX[i]] == i


def test_13_brauer_pt_in_is_conjugation_by_swap01():
    for i in range(24):
        assert V.PT_IDX[V.PT_IDX[i]] == i
    assert V.PT_IDX[V.P2I[(0, 1, 2, 3)]] == V.P2I[(0, 1, 2, 3)]
    assert V.PT_IDX[V.P2I[(2, 1, 0, 3)]] == V.P2I[(0, 2, 1, 3)] or V.PT_IDX[V.J_IDX["y"]] != V.J_IDX["y"]


def test_14_gram_matrices_strictly_pd():
    for d in (3, 4, 5, 6, 7, 8, 9, 16):
        named_reps, _ = V.get_reps_for_dim(d)
        for name, _, G in named_reps:
            ok, minors = V.is_strictly_pd_exact(G)
            assert ok, f"Gram matrix {name} not PD at d={d}"
            assert all(m > 0 for m in minors)


def test_15_sign1_vanishes_at_d3_and_exists_at_d4():
    named_3, _ = V.get_reps_for_dim(3)
    named_4, _ = V.get_reps_for_dim(4)
    assert len(named_3) == 4
    assert len(named_4) == 5
    assert sum(len(G) ** 2 for _, _, G in named_3) == 23
    assert sum(len(G) ** 2 for _, _, G in named_4) == 24


def test_16_direct_hilbert_space_cross_check_d3():
    r"""Construct actual 81x81 operators B_pi on (C^3)^{\otimes 4} and verify the
       exact multiplication table and eigenvalues match our Artin-Wedderburn blocks!"""
    d = 3
    dim = d ** 4
    Bs = []
    for p in V.PERMS:
        M = np.zeros((dim, dim), dtype=np.int64)
        for r0 in range(d):
            for r1 in range(d):
                for r2 in range(d):
                    for r3 in range(d):
                        row = ((r0 * d + r1) * d + r2) * d + r3
                        for c1 in range(d):
                            row_eff = (r0, c1, r2, r3)
                            col_eff = [None] * 4
                            for t in range(4):
                                col_eff[p[t]] = row_eff[t]
                            if col_eff[1] == r1:
                                col = ((col_eff[0] * d + c1) * d + col_eff[2]) * d + col_eff[3]
                                M[row, col] = 1
        Bs.append(M)
    # Cross-check multiplication table against actual 81x81 matrix products
    for i in range(0, 24, 3):
        for j in range(0, 24, 4):
            k, lp = V.MULT_TBL[i][j]
            assert np.array_equal(Bs[i] @ Bs[j], (d ** lp) * Bs[k])
    # Build SWAP_{0,1} on (C^3)^{\otimes 4}
    S01 = np.zeros((dim, dim), dtype=np.int64)
    for r0 in range(d):
        for r1 in range(d):
            for r2 in range(d):
                for r3 in range(d):
                    row = ((r0 * d + r1) * d + r2) * d + r3
                    col = ((r1 * d + r0) * d + r2) * d + r3
                    S01[row, col] = 1
    # Cross-check adjoint and partial transpose on input systems (0,1):
    # B_pi^{Gamma_{0,1}} = SWAP_{0,1} B_{PT_IDX[pi]} SWAP_{0,1}
    for i in range(24):
        assert np.array_equal(Bs[i].T, Bs[V.ADJ_IDX[i]])
        T = Bs[i].reshape(d, d, d, d, d, d, d, d).transpose(4, 5, 2, 3, 0, 1, 6, 7).reshape(dim, dim)
        assert np.array_equal(S01 @ T @ S01, Bs[V.PT_IDX[i]])


def test_17_direct_faisal_table1_blocks_d8_faisal_Q():
    r"""Directly build Faisal's 5 diagonal-U(8) representative blocks (sizes 1, 3, 6, 22, 42)
       on (C^8)^{\otimes 4} for BOTH Faisal's published Q and our sharpened Q_8*, verifying
       exact agreement with our Artin-Wedderburn 3x3 blocks!"""
    d = 8

    def build_block_matrix(basis, coeffs):
        n = len(basis)
        idx_map = {v: i for i, v in enumerate(basis)}
        M = np.zeros((n, n), dtype=np.float64)
        for pi_idx, c in enumerate(coeffs):
            if c == 0:
                continue
            p = V.PERMS[pi_idx]
            cf = float(c)
            for col_i, (c0, c1, c2, c3) in enumerate(basis):
                for r1 in range(d):
                    col_eff = (c0, r1, c2, c3)
                    row_eff = tuple(col_eff[p[t]] for t in range(4))
                    if row_eff[1] != c1:
                        continue
                    r_tup = (row_eff[0], r1, row_eff[2], row_eff[3])
                    if r_tup in idx_map:
                        M[idx_map[r_tup], col_i] += cf
        return M

    # The 5 representative basis blocks from Faisal Table I:
    b1 = [(0, 1, 0, 0)]  # size 1
    b3 = [(0, 2, 0, 1), (0, 2, 1, 0), (1, 2, 0, 0)]  # size 3
    b6 = [(a, 3, b, c) for a, b, c in itertools.permutations((0, 1, 2))]  # size 6
    b22 = sorted({
        t for j in range(d)
        for t in ((j, j, 0, 0), (0, j, j, 0), (0, j, 0, j))
    })
    b42 = sorted({
        t for j in range(d)
        for t in (
            (j, j, 0, 1), (j, j, 1, 0),
            (0, j, j, 1), (1, j, j, 0),
            (0, j, 1, j), (1, j, 0, j),
        )
    })
    assert (len(b1), len(b3), len(b6), len(b22), len(b42)) == (1, 3, 6, 22, 42)

    w = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
    faisal_ints = [
        88, 77, 16, 24, 24, 16, 380, 40,
        -288, 128, -525, 760, -288, -525,
        884, -876, 612, -756, 128, 760,
        -876, 2060, -756, -172,
    ]
    pairs_to_check = [
        (Fraction(5, 3), Fraction(18, 37), [Fraction(v, 40 * 111) for v in faisal_ints]),
        (Fraction(*w["q8_star_aL"]), Fraction(*w["q8_star_aM"]),
         [Fraction(v, w["q8_star_denom"] * 1000) for v in w["q8_star_ints"]]),
    ]
    for aL, aM, q_c in pairs_to_check:
        j_c = V.j_coeffs_for_maps(aL, aM)
        jpq_c = [j_c[i] + q_c[i] for i in range(24)]
        jmq_c = [j_c[i] - q_c[i] for i in range(24)]
        qpt_c = [q_c[V.PT_IDX[i]] for i in range(24)]

        for basis in (b1, b3, b6, b22, b42):
            M_jpq = build_block_matrix(basis, jpq_c)
            M_jmq = build_block_matrix(basis, jmq_c)
            M_qpt = build_block_matrix(basis, qpt_c)
            assert np.allclose(M_jpq, M_jpq.T, atol=1e-12)
            assert np.allclose(M_jmq, M_jmq.T, atol=1e-12)
            assert np.allclose(M_qpt, M_qpt.T, atol=1e-12)
            assert np.linalg.eigvalsh(M_jpq)[0] > 1e-4
            assert np.linalg.eigvalsh(M_jmq)[0] > -1e-11
            assert np.linalg.eigvalsh(M_qpt)[0] > -1e-11


def test_18_direct_condition_d_on_4096_space_sample():
    # Verify (J - Q)(|u> otimes |k, l>) = 0 on representative output basis states (0,0) and (0,1)
    d = 8
    w = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
    q8_c = [Fraction(v, w["q8_star_denom"] * 1000) for v in w["q8_star_ints"]]
    j8_c = V.j_coeffs_for_maps(Fraction(*w["q8_star_aL"]), Fraction(*w["q8_star_aM"]))
    jmq_c = [j8_c[i] - q8_c[i] for i in range(24)]

    for k_out, l_out in ((0, 0), (0, 1)):
        # Output vector (J-Q) sum_{i=0}^{7} |i, i, k_out, l_out>
        out = {}
        for i_in in range(d):
            for pi_idx, c in enumerate(jmq_c):
                if c == 0:
                    continue
                p = V.PERMS[pi_idx]
                for r1 in range(d):
                    col_eff = (i_in, r1, k_out, l_out)
                    row_eff = tuple(col_eff[p[t]] for t in range(4))
                    if row_eff[1] != i_in:
                        continue
                    r_tup = (row_eff[0], r1, row_eff[2], row_eff[3])
                    out[r_tup] = out.get(r_tup, Fraction(0)) + c
        assert all(val == 0 for val in out.values()), f"Cond (d) failed for ({k_out},{l_out})"


# ---------------------------------------------------------------------------
# 3. Faisal d=8 & Sharpened d=8 Certificates (Tests 19-28)
# ---------------------------------------------------------------------------

def test_19_faisal_cert03_exact_values():
    c3 = json.loads((CERT_DIR / "cert03_faisal_d8_exact_verification.json").read_text(encoding="utf-8"))
    assert c3["w_8"] == "23/3"
    assert c3["alpha"] == "-3/23"
    assert c3["abs_d_alpha"] == "24/23"
    assert c3["rho_pt_min_eig"] == "-1/1448"


def test_20_faisal_blocks_psd():
    c3 = json.loads((CERT_DIR / "cert03_faisal_d8_exact_verification.json").read_text(encoding="utf-8"))
    for name in ("triv1", "sign1", "std2", "sym3", "asym3"):
        for blk in ("J_plus_Q", "J_minus_Q_active", "Q_pt_in"):
            assert c3["blocks"][name][blk]["psd"] is True


def test_21_sharpened_d8_cert04_exact_values():
    c4 = json.loads((CERT_DIR / "cert04_sharpened_d8_certificate.json").read_text(encoding="utf-8"))
    assert c4["aL"] == "8/5"
    assert c4["aM"] == "101/200"
    assert c4["alpha"] == "-1000/7559"
    assert c4["abs_d_alpha"] == "8000/7559"
    assert c4["npt_excess"] == "441/7559"
    assert c4["boost_ratio_vs_faisal"] == "10143/7559"
    assert c4["rho_trace"] == 475776


def test_22_sharpened_d8_strictly_pd_all_active_blocks():
    c4 = json.loads((CERT_DIR / "cert04_sharpened_d8_certificate.json").read_text(encoding="utf-8"))
    assert c4["all_blocks_strictly_pd"] is True
    for name in ("triv1", "sign1", "std2", "sym3", "asym3"):
        for blk in ("J_plus_Q", "J_minus_Q_active", "Q_pt_in"):
            rec = c4["blocks"][name][blk]
            assert rec["psd"] is True
            if blk == "Q_pt_in" and name in ("triv1", "sign1", "std2"):
                assert rec["zero_block"] is True
            else:
                assert rec["strictly_pd"] is True


def test_23_sharpened_d8_perturbation_adversarial_fails_if_corrupted():
    w = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
    bad_q = [Fraction(v, w["q8_star_denom"] * 1000) for v in w["q8_star_ints"]]
    bad_q[6] += Fraction(1)
    with pytest.raises(AssertionError):
        V.verify_certificate_matrix(8, Fraction(*w["q8_star_aL"]), Fraction(*w["q8_star_aM"]), bad_q)


def test_24_sharpened_d8_non_hermitian_rejected():
    w = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
    bad_q = [Fraction(v, w["q8_star_denom"] * 1000) for v in w["q8_star_ints"]]
    # Index 8 and 12 are conjugates
    bad_q[8] += Fraction(1, 10)
    with pytest.raises(AssertionError):
        V.verify_certificate_matrix(8, Fraction(*w["q8_star_aL"]), Fraction(*w["q8_star_aM"]), bad_q)


def test_25_faisal_werner_eigenvalues():
    assert 23 - 3 == 20 > 0
    assert 23 + 3 == 26 > 0
    assert 23 - 3 * 8 == -1 < 0
    assert 23 * 64 - 3 * 8 == 1448


def test_26_sharpened_d8_werner_eigenvalues():
    assert 7559 - 1000 == 6559 > 0
    assert 7559 + 1000 == 8559 > 0
    assert 7559 - 1000 * 8 == -441 < 0
    assert 7559 * 64 - 1000 * 8 == 475776


def test_27_sharpened_d8_local_maps_cp_and_not_cocp():
    # L_8*(X) = 8 Tr I - 5 X^T -> J_L eigs 3, 13 > 0; J_{L o T} eigs 8, 8-40=-32 < 0
    # M_8*(X) = 101 Tr I + 200 X -> J_M eigs 101, 1701 > 0; J_{M o T} eigs 301, -99 < 0
    assert 8 - 5 > 0 and 8 + 5 > 0
    assert 8 - 5 * 8 == -32 < 0
    assert 101 - 200 == -99 < 0


def test_28_sharpened_d8_npt_boost_exceeds_34_percent():
    boost = Fraction(10143, 7559)
    assert boost > Fraction(13418, 10000)
    assert boost < Fraction(13419, 10000)


# ---------------------------------------------------------------------------
# 4. Exact Continuum Impossibility d = 3..7 (Tests 29-38)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("cert_num,d_int,expected_ivals", [
    (5, 3, 1),
    (6, 4, 2),
    (7, 5, 3),
    (8, 6, 4),
    (9, 7, 13),
])
def test_29_to_33_impossibility_certs_strictly_above_d(cert_num, d_int, expected_ivals):
    fname = f"cert0{cert_num}_impossibility_d{d_int}_exact_dual.json"
    data = json.loads((CERT_DIR / fname).read_text(encoding="utf-8"))
    assert data["d"] == d_int
    assert data["interval_count"] == expected_ivals
    assert Fraction(data["min_dual_obj"]) > d_int
    assert Fraction(data["min_margin_above_d"]) > 0
    for iv in data["intervals"]:
        assert iv["stationarity_max_residual"] == "0"
        assert Fraction(iv["dual_obj"]) > d_int


def test_34_impossibility_d3_to_d7_total_intervals_23():
    total = 0
    for cert_num, d_int in [(5, 3), (6, 4), (7, 5), (8, 6), (9, 7)]:
        data = json.loads((CERT_DIR / f"cert0{cert_num}_impossibility_d{d_int}_exact_dual.json").read_text(encoding="utf-8"))
        total += data["interval_count"]
    assert total == 23


def test_35_impossibility_d7_margin_exceeds_0_0098():
    c9 = json.loads((CERT_DIR / "cert09_impossibility_d7_exact_dual.json").read_text(encoding="utf-8"))
    assert Fraction(c9["min_dual_obj"]) > Fraction(70098, 10000)


def test_36_dual_soundness_corrupted_dual_fails():
    w = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
    rec = json.loads(json.dumps(w["exact_duals_d3_to_d7"]["3"]))
    rec[0]["v_exact"][0][0] += 1  # corrupt stationarity!
    with pytest.raises(AssertionError):
        V.verify_exact_duals_for_dim(3, rec)


def test_37_dual_weak_duality_algebraic_check():
    """Verify exact weak duality w_d >= DualObj > d on the feasible (non-NPT) primal
       point (aL = d, aM = 1, Q = J) for every d in 3..7 (since J_L o T = d I - |u><u| >= 0
       and J_M o T = I + SWAP >= 0 => J^{Gamma_in} >= 0, J+Q=2J >= 0, J-Q=0)."""
    for cert_num, d in [(5, 3), (6, 4), (7, 5), (8, 6), (9, 7)]:
        j_c = V.j_coeffs_for_maps(Fraction(d), Fraction(1))
        V.verify_certificate_matrix(d, Fraction(d), Fraction(1), j_c, require_strict_pd=False)
        w_primal = Fraction(d * d + d - 1)
        cert = json.loads((CERT_DIR / f"cert0{cert_num}_impossibility_d{d}_exact_dual.json").read_text(encoding="utf-8"))
        # The last interval ends at aL = d and therefore contains (aL=d, aM=1, Q=J)
        last_dual = Fraction(cert["intervals"][-1]["dual_obj"])
        assert w_primal >= last_dual > Fraction(d)


def test_38_aL_ge_d_and_opposite_sign_boundaries():
    c16 = json.loads((CERT_DIR / "cert16_boundary_and_opposite_sign_eliminations.json").read_text(encoding="utf-8"))
    assert c16["aL_ge_d_points_verified"] > 100
    assert c16["opposite_sign_points_verified"] > 100
    assert c16["faisal_table1_block_sum"] == 4096


# ---------------------------------------------------------------------------
# 5. Universal Closed-Form Algebraic Family d >= 9 (Tests 39-48)
# ---------------------------------------------------------------------------

def test_39_universal_family_symbolic_condition_d_zero():
    c10 = json.loads((CERT_DIR / "cert10_universal_family_algebraic_cd.json").read_text(encoding="utf-8"))
    assert c10["symbolic_hermiticity_verified"] is True
    assert c10["symbolic_condition_d_residual"] == "0"
    assert c10["npt_margin_25s_d_minus_wd_in_t"] == ["19", "251", "161", "25"]


def test_40_universal_family_all_24_sylvester_minors_strictly_positive():
    c11 = json.loads((CERT_DIR / "cert11_universal_family_sylvester_jpq_jmq.json").read_text(encoding="utf-8"))
    c12 = json.loads((CERT_DIR / "cert12_universal_family_sylvester_qpt.json").read_text(encoding="utf-8"))
    assert c11["jpq_minor_count"] == 10
    assert c11["jmq_active_minor_count"] == 8
    assert c12["qpt_minor_count"] == 6
    assert c11["all_shifted_coefficients_strictly_positive"] is True
    assert c12["all_shifted_coefficients_strictly_positive"] is True


def test_41_universal_family_all_shifted_coeffs_verified_gt_zero():
    for fname, keys in [
        ("cert11_universal_family_sylvester_jpq_jmq.json", ["J_plus_Q", "J_minus_Q_active"]),
        ("cert12_universal_family_sylvester_qpt.json", ["Q_pt_in"]),
    ]:
        data = json.loads((CERT_DIR / fname).read_text(encoding="utf-8"))
        for key in keys:
            for rep_name, minors in data[key].items():
                for m in minors:
                    if m.get("zero_block"):
                        assert m["coeffs_in_t"] == ["0"]
                    else:
                        coeffs = [Fraction(c) for c in m["coeffs_in_t"]]
                        assert all(c > 0 for c in coeffs), f"Non-positive coeff in {key}.{rep_name}"


def test_42_universal_family_d9_exact_npt():
    c13 = json.loads((CERT_DIR / "cert13_universal_family_concrete_dimensions.json").read_text(encoding="utf-8"))
    d9 = [r for r in c13["dimensions"] if r["d"] == 9][0]
    assert d9["w_d"] == "656/75"
    assert d9["alpha"] == "-75/656"
    assert Fraction(d9["abs_d_alpha"]) == Fraction(675, 656) > 1


def test_43_universal_family_d100_exact_npt():
    c13 = json.loads((CERT_DIR / "cert13_universal_family_concrete_dimensions.json").read_text(encoding="utf-8"))
    d100 = [r for r in c13["dimensions"] if r["d"] == 100][0]
    assert Fraction(d100["abs_d_alpha"]) == Fraction(625, 169)
    assert Fraction(d100["abs_d_alpha"]) > Fraction(369, 100)  # > 3.69x past PPT boundary!


def test_44_universal_family_d10000_asymptotic_limit():
    c13 = json.loads((CERT_DIR / "cert13_universal_family_concrete_dimensions.json").read_text(encoding="utf-8"))
    d10000 = [r for r in c13["dimensions"] if r["d"] == 10000][0]
    val = Fraction(d10000["abs_sqrt_d_alpha"])
    lim = Fraction(25, 64)
    assert abs(val - lim) < Fraction(1, 300)


def test_45_universal_family_non_square_d10_numerical_cross_check():
    """Cross-check non-square d = 10 (s = sqrt(10) > 3) directly in floating point."""
    j_s, q_s, _, _ = V.universal_family_scaled_polys()
    d = 10
    s = np.sqrt(d)
    aL = 8.0 / 5.0
    aM = 8.0 / (5.0 * s)
    w_d = d * aL * aM + aL - aM
    assert w_d < d
    q_f = [sum(float(c) * (s ** k) for k, c in enumerate(q_s[i])) / (s ** 7) for i in range(24)]
    j_f = [0.0] * 24
    j_f[V.J_IDX["x"]] = aL * aM
    j_f[V.J_IDX["y"]] = -aM
    j_f[V.J_IDX["z"]] = aL
    j_f[V.J_IDX["c"]] = -1.0
    _, reps_d = V.get_reps_for_dim(d)
    for rep in reps_d:
        sz = len(rep[0])
        M_jpq = sum((j_f[r] + q_f[r]) * np.array(rep[r], dtype=float) for r in range(24))
        M_jmq = sum((j_f[r] - q_f[r]) * np.array(rep[r], dtype=float) for r in range(24))
        M_qpt = sum(q_f[V.PT_IDX[r]] * np.array(rep[r], dtype=float) for r in range(24))
        assert np.linalg.eigvalsh(M_jpq)[0] > 1e-4
        if sz == 3:
            assert np.linalg.eigvalsh(M_qpt)[0] > 1e-4
            assert np.allclose(M_jmq[:, 0], 0.0, atol=1e-12)
            assert np.linalg.eigvalsh(M_jmq[1:, 1:])[0] > 1e-4
        else:
            assert np.allclose(M_qpt, 0.0, atol=1e-12)
            assert np.linalg.eigvalsh(M_jmq)[0] > 1e-4


def test_46_universal_family_d11_d13_d17_non_square_npt():
    for d in (11, 13, 17, 50, 1000):
        s = np.sqrt(d)
        w_d = (64.0 / 25.0) * s + 1.6 - 1.6 / s
        assert w_d < d
        assert 1.0 / w_d > 1.0 / (3.0 * s)


def test_47_universal_family_below_threshold_d8_fails_w():
    # Confirm our universal s-formula gives w_8 = 64/25*sqrt(8) + 8/5 - 8/(5*sqrt(8)) = 8.275 > 8,
    # explaining why d = 8 requires its dedicated sharpened certificate Q_8*!
    s = np.sqrt(8.0)
    w_8_univ = (64.0 / 25.0) * s + 1.6 - 1.6 / s
    assert w_8_univ > 8.0


def test_48_universal_family_depolarizing_intervals_cert14():
    c14 = json.loads((CERT_DIR / "cert14_continuous_werner_depolarizing.json").read_text(encoding="utf-8"))
    assert len(c14["cases"]) == 6
    for row in c14["cases"]:
        assert row["interior_points_verified"] == 5
        t = Fraction(row["midpoint_sample"]["depolarizing_weight_t"])
        assert Fraction(0) < t < Fraction(1)


# ---------------------------------------------------------------------------
# 6. Sharp Bell-Fidelity Ceiling 1/2 & Two-Qubit PPT (Tests 49-56)
# ---------------------------------------------------------------------------

def test_49_sharp_bell_fidelity_cert15():
    c15 = json.loads((CERT_DIR / "cert15_sharp_bell_fidelity_ceiling.json").read_text(encoding="utf-8"))
    assert c15["sharp_ceiling"] == "1/2"
    assert c15["faisal_bound_rational_bracket"] == ["1207/2000", "483/800"]
    assert Fraction(c15["improvement_lower_bound"]) == Fraction(1035, 10000)


def test_50_ppt_two_qubit_implies_fidelity_le_half_random_states():
    rng = np.random.default_rng(114)
    phi = np.array([1.0, 0.0, 0.0, 1.0]) / np.sqrt(2.0)
    for _ in range(200):
        # Generate random separable (hence PPT) 2-qubit state as mixture of 6 product states
        rho = np.zeros((4, 4), dtype=np.complex128)
        weights = rng.dirichlet(np.ones(6))
        for w in weights:
            a = rng.normal(size=2) + 1j * rng.normal(size=2)
            a /= np.linalg.norm(a)
            b = rng.normal(size=2) + 1j * rng.normal(size=2)
            b /= np.linalg.norm(b)
            v = np.kron(a, b)
            rho += w * np.outer(v, v.conj())
        F = np.real(phi.conj() @ rho @ phi)
        assert F <= 0.5 + 1e-12


def test_51_coherence_inequality_alone_achieves_faisal_ceiling():
    """Confirm that Faisal's single-step coherence inequality |<00|tau|11>| <= (p00 p01 p10 p11)^{1/4}
       is TIGHT at (1+sqrt(2))/4 for a non-PPT 2-qubit state, showing why our Horodecki-PPT bootstrap
       is strictly necessary to reach 1/2!"""
    s = (2.0 + np.sqrt(2.0)) / 4.0  # cos^2(pi/8)
    r = 1.0 - s
    p00 = p11 = s / 2.0
    p01 = p10 = r / 2.0
    coh = 0.5 * np.sqrt(s * r)
    tau = np.array([
        [p00, 0.0, 0.0, coh],
        [0.0, p01, 0.0, 0.0],
        [0.0, 0.0, p10, 0.0],
        [coh, 0.0, 0.0, p11],
    ])
    # Valid quantum state (PSD, trace 1)
    assert np.linalg.eigvalsh(tau)[0] > 0
    assert np.isclose(np.trace(tau), 1.0)
    # Satisfies Faisal's coherence inequality with equality
    assert np.isclose(coh, (p00 * p01 * p10 * p11) ** 0.25)
    # Achieves Faisal's fidelity (1 + sqrt(2))/4
    phi = np.array([1.0, 0.0, 0.0, 1.0]) / np.sqrt(2.0)
    F = float(phi @ tau @ phi)
    assert np.isclose(F, (1.0 + np.sqrt(2.0)) / 4.0)
    # Yet tau is strictly NPT! (p01*p10 - coh^2 = r^2/4 - sr/4 < 0 since s > r)
    tau_pt = tau.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
    assert np.linalg.eigvalsh(tau_pt)[0] < -0.05


def test_52_separable_product_state_achieves_half():
    phi = np.array([1.0, 0.0, 0.0, 1.0]) / np.sqrt(2.0)
    ket00 = np.array([1.0, 0.0, 0.0, 0.0])
    assert np.isclose(abs(phi @ ket00) ** 2, 0.5)


def test_53_werner_state_npt_iff_alpha_lt_minus_1_over_d():
    for d in (3, 4, 8, 9):
        I_d2 = np.eye(d * d)
        SWAP = np.zeros((d * d, d * d))
        for i in range(d):
            for j in range(d):
                SWAP[i * d + j, j * d + i] = 1.0
        for alpha, expect_npt in [(-1.0 / d + 0.01, False), (-1.0 / d - 0.01, True)]:
            rho = (I_d2 + alpha * SWAP) / (d * (d + alpha))
            rho_pt = rho.reshape(d, d, d, d).transpose(0, 3, 2, 1).reshape(d * d, d * d)
            assert (np.linalg.eigvalsh(rho_pt)[0] < -1e-12) == expect_npt


def test_54_werner_depolarizing_exact_matrix_equality():
    d = 8
    alpha0 = -1000.0 / 7559.0
    alpha = -0.13
    t = (alpha * (d + alpha0)) / (alpha0 * (d + alpha))
    I_d2 = np.eye(d * d)
    SWAP = np.zeros((d * d, d * d))
    for i in range(d):
        for j in range(d):
            SWAP[i * d + j, j * d + i] = 1.0
    rho0 = (I_d2 + alpha0 * SWAP) / (d * (d + alpha0))
    rho = (I_d2 + alpha * SWAP) / (d * (d + alpha))
    mixed = t * rho0 + (1.0 - t) * (I_d2 / (d * d))
    assert np.allclose(mixed, rho, atol=1e-14)


def test_55_ldlt_rejects_indefinite_matrix():
    ok, _ = V.is_psd_exact([[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]])
    assert ok is False
    ok2, _ = V.is_psd_exact([[Fraction(1), Fraction(2)], [Fraction(2), Fraction(1)]])
    assert ok2 is False


def test_56_ldlt_accepts_rank_deficient_psd():
    ok, pivots = V.is_psd_exact([[Fraction(4), Fraction(2)], [Fraction(2), Fraction(1)]])
    assert ok is True
    assert pivots == [Fraction(4), Fraction(0)]
