"""
Publication-grade 300-DPI figure generator for Paper 114.
Generates:
  1. figures/fig1_threshold_and_universal_family.png
     (Left: Dimension Phase Diagram d = 3..100 showing exact threshold d_min = 8,
      critical d_crit ~ 7.238, Faisal's d = 8 point vs our sharpened d = 8 interval,
      and our universal Theta(1/sqrt(d)) continuous NPT bound-entangled band for all d >= 9.
      Right: Scaling of certified NPT excess d*|alpha(d)| = Theta(sqrt(d)) up to d = 10000.)
  2. figures/fig2_fidelity_and_impossibility_duals.png
     (Left: Sharp Bell-state fidelity ceiling 1/2 vs Faisal's (1+sqrt(2))/4 ~ 0.6036,
      showing why Faisal's coherence inequality saturates at (1+sqrt(2))/4 on an NPT 2-qubit
      state while our Horodecki-PPT bootstrap collapses all separable outputs to <= 1/2.
      Right: Exact 13-interval rational McCormick SDP-dual lower bound w_7(a_L) > 7 across
      [1, 7] proving continuum impossibility at d = 7.)

Author: Lluis Eriksson
License: CC-BY-4.0 / MIT
"""

from fractions import Fraction
import json
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.linewidth": 0.9,
})


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), dpi=300)

    # Panel (a): Dimension phase diagram d = 3..64, plotting |alpha(d)| vs PPT boundary 1/d
    ds_all = np.linspace(3.0, 64.0, 400)
    ppt_bdry = 1.0 / ds_all

    ds_univ = np.linspace(9.0, 64.0, 300)
    s_u = np.sqrt(ds_univ)
    w_univ = (64.0 / 25.0) * s_u + 1.6 - 1.6 / s_u
    alpha_univ = 1.0 / w_univ

    # Impossible region d = 3..7
    ax1.axvspan(2.6, 7.238, color="#f8d7da", alpha=0.55, label=r"Impossible: $d \in \{3,\dots,7\}$ (23 exact duals)")
    ax1.axvline(7.238, color="#b02a37", linestyle="--", linewidth=1.2, label=r"Continuous threshold $d_{\mathrm{crit}} \approx 7.238$")
    ax1.axvline(8.0, color="#0d6efd", linestyle=":", linewidth=1.2)

    # PPT boundary
    ax1.plot(ds_all, ppt_bdry, color="#212529", linewidth=1.8, linestyle="-", label=r"PPT/NPT boundary $|\alpha| = 1/d$")

    # Certified universal NPT band for all d >= 9
    ax1.fill_between(ds_univ, 1.0 / ds_univ, alpha_univ, color="#198754", alpha=0.28,
                     label=r"Universal NPT BE band ($d \geq 9$, Thm. 3)")
    ax1.plot(ds_univ, alpha_univ, color="#146c43", linewidth=2.0)

    # d = 8 markers: Faisal vs our sharpened Q_8*
    ax1.vlines(8.0, 1.0 / 8.0, 1000.0 / 7559.0, color="#0d6efd", linewidth=3.2, zorder=5)
    ax1.scatter([8.0], [3.0 / 23.0], color="#fd7e14", s=55, zorder=6, edgecolor="black", linewidth=0.7,
                label=r"Faisal $d=8$: $|\alpha| = 3/23$")
    ax1.scatter([8.0], [1000.0 / 7559.0], color="#0d6efd", marker="D", s=50, zorder=7, edgecolor="black", linewidth=0.7,
                label=r"Sharpened $Q_8^*$: $|\alpha| = 1000/7559$ ($+34.2\%$)")

    ax1.set_xlim(2.6, 64.0)
    ax1.set_ylim(0.0, 0.36)
    ax1.set_xlabel(r"Local Hilbert-space dimension $d$")
    ax1.set_ylabel(r"Werner NPT parameter $|\alpha|$ (for $\alpha < 0$)")
    ax1.set_title(r"(a) Exact Threshold $d_{\min} = 8$ and Universal NPT Band")
    ax1.grid(True, alpha=0.25, linestyle="--")
    ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.0)

    # Panel (b): Expansion factor d * |alpha(d)| = Theta(sqrt(d)) on log-log scale d = 8..10000
    ds_log = np.logspace(np.log10(9.0), 4.0, 300)
    s_l = np.sqrt(ds_log)
    exp_univ = ds_log / ((64.0 / 25.0) * s_l + 1.6 - 1.6 / s_l)
    asymp = (25.0 / 64.0) * s_l

    ax2.axhline(1.0, color="#212529", linestyle="--", linewidth=1.3, label=r"PPT threshold $d|\alpha| = 1$")
    ax2.plot(ds_log, asymp, color="#6c757d", linestyle=":", linewidth=1.5, label=r"Asymptote $(25/64)\sqrt{d}$")
    ax2.plot(ds_log, exp_univ, color="#146c43", linewidth=2.2, label=r"Universal family $Q(d)$ ($d \geq 9$)")

    # Exact square-dimension checkpoints from cert13
    c13 = json.loads((CERT_DIR / "cert13_universal_family_concrete_dimensions.json").read_text(encoding="utf-8"))
    d_pts = [r["d"] for r in c13["dimensions"]]
    y_pts = [float(Fraction(r["abs_d_alpha"])) for r in c13["dimensions"]]
    ax2.scatter(d_pts, y_pts, color="#198754", edgecolor="black", s=40, zorder=6, label="Zero-float verified $d = s^2$")
    ax2.scatter([8.0], [24.0 / 23.0], color="#fd7e14", edgecolor="black", s=50, zorder=7, label=r"Faisal $d=8$ ($24/23$)")
    ax2.scatter([8.0], [8000.0 / 7559.0], color="#0d6efd", marker="D", edgecolor="black", s=48, zorder=8,
                label=r"$Q_8^*$ ($8000/7559$)")

    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(6.5, 13000)
    ax2.set_ylim(0.85, 55.0)
    ax2.set_xlabel(r"Local dimension $d$ (log scale)")
    ax2.set_ylabel(r"NPT expansion ratio $d|\alpha(d)|$ (log scale)")
    ax2.set_title(r"(b) $\Theta(\sqrt{d})$ Expansion Past the PPT Boundary")
    ax2.grid(True, which="both", alpha=0.22, linestyle="--")
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_threshold_and_universal_family.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), dpi=300)

    # Panel (a): Bell-state fidelity ceiling vs s = p_00 + p_11
    s_grid = np.linspace(0.0, 1.0, 400)
    f_faisal_curve = 0.5 * (s_grid + np.sqrt(s_grid * (1.0 - s_grid)))
    f_ppt_curve = 0.5 * np.ones_like(s_grid)  # sharp ceiling 1/2 (s + 2c)/2 <= (s + (1-s))/2 = 1/2
    f_faisal_max = (1.0 + np.sqrt(2.0)) / 4.0
    s_star = (2.0 + np.sqrt(2.0)) / 4.0

    ax1.fill_between(s_grid, f_ppt_curve, f_faisal_curve, where=(f_faisal_curve > f_ppt_curve),
                     color="#ffc107", alpha=0.30, label="Eliminated by Horodecki-PPT bootstrap")
    ax1.fill_between(s_grid, 0.0, np.minimum(f_ppt_curve, f_faisal_curve),
                     color="#198754", alpha=0.18, label=r"Achievable separable/PPT region ($F \leq 1/2$)")
    ax1.plot(s_grid, f_faisal_curve, color="#d9480f", linewidth=2.2,
             label=r"Faisal coherence curve $\frac{1}{2}(s + \sqrt{s(1-s)})$")
    ax1.axhline(0.5, color="#146c43", linewidth=2.2, linestyle="-",
                label=r"Sharp Theorem 1 ceiling $F_{\max} = 1/2$")
    ax1.axhline(f_faisal_max, color="#d9480f", linewidth=1.2, linestyle="--", alpha=0.75)
    ax1.scatter([s_star], [f_faisal_max], color="#d9480f", edgecolor="black", s=55, zorder=6)
    ax1.annotate(
        r"$(1+\sqrt{2})/4 \approx 0.6036$" + "\n(NPT 2-qubit state)",
        xy=(s_star, f_faisal_max), xytext=(0.40, 0.625),
        arrowprops=dict(arrowstyle="->", color="#d9480f", lw=1.1),
        fontsize=8.3, color="#a61e4d",
    )
    ax1.scatter([1.0], [0.5], color="#146c43", marker="s", edgecolor="black", s=50, zorder=6)
    ax1.annotate(
        r"$|00\rangle\langle 00|$ achieves $1/2$",
        xy=(1.0, 0.5), xytext=(0.66, 0.37),
        arrowprops=dict(arrowstyle="->", color="#146c43", lw=1.1),
        fontsize=8.3, color="#146c43",
    )

    ax1.set_xlim(0.0, 1.02)
    ax1.set_ylim(0.0, 0.72)
    ax1.set_xlabel(r"Diagonal population sum $s = p_{00} + p_{11}$")
    ax1.set_ylabel(r"Bell-state fidelity $\langle \Phi | \tau | \Phi \rangle$")
    ax1.set_title(r"(a) Sharp Fidelity Ceiling $1/2$ vs. Faisal's $(1+\sqrt{2})/4$")
    ax1.grid(True, alpha=0.25, linestyle="--")
    ax1.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.0)

    # Panel (b): Exact 13-interval rational McCormick SDP-dual lower bound profile at d = 7
    c9 = json.loads((CERT_DIR / "cert09_impossibility_d7_exact_dual.json").read_text(encoding="utf-8"))
    ivals = c9["intervals"]
    ax2.axhline(7.0, color="#b02a37", linestyle="--", linewidth=1.6, label=r"NPT threshold $w_7 < 7$")
    for idx, iv in enumerate(ivals):
        lo = float(Fraction(iv["interval"][0]))
        hi = float(Fraction(iv["interval"][1]))
        val = float(Fraction(iv["dual_obj"]))
        lbl = "Exact rational McCormick dual lower bound" if idx == 0 else None
        ax2.hlines(val, lo, hi, color="#0d6efd", linewidth=2.6, label=lbl)
        ax2.fill_between([lo, hi], 7.0, val, color="#0d6efd", alpha=0.20)
        ax2.vlines([lo, hi], 7.0, val, color="#0d6efd", linewidth=0.7, alpha=0.45)

    # Highlight minimum margin interval [1.60, 1.65]
    min_iv = min(ivals, key=lambda x: Fraction(x["dual_obj"]))
    m_lo = float(Fraction(min_iv["interval"][0]))
    m_hi = float(Fraction(min_iv["interval"][1]))
    m_val = float(Fraction(min_iv["dual_obj"]))
    ax2.scatter([(m_lo + m_hi) / 2.0], [m_val], color="#dc3545", edgecolor="black", s=45, zorder=6)
    ax2.annotate(
        f"Global min on $[1,7]$:\n$w_7 \\geq {m_val:.6f} > 7$",
        xy=((m_lo + m_hi) / 2.0, m_val), xytext=(2.45, 7.65),
        arrowprops=dict(arrowstyle="->", color="#dc3545", lw=1.1),
        fontsize=8.3, color="#b02a37",
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#fff5f5", edgecolor="#dc3545", alpha=0.92),
    )

    ax2.set_xlim(0.9, 7.1)
    ax2.set_ylim(6.75, 15.4)
    ax2.set_xlabel(r"Map parameter $a_L \in [1, 7]$ (13 contiguous intervals)")
    ax2.set_ylabel(r"Certified lower bound on $w_7 = 7 a_L a_M + a_L - a_M$")
    ax2.set_title(r"(b) Exact Rational Dual Impossibility Profile at $d = 7$")
    ax2.grid(True, alpha=0.25, linestyle="--")
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_fidelity_and_impossibility_duals.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print(f"FIGURES GENERATED IN {FIG_DIR}")
