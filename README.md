# Sharp Bell-State Fidelity Ceiling, Exact Dimensional Threshold $d_{\min}=8$, and Universal $\Theta(1/\sqrt{d})$ Families of NPT Bound Entangled Werner States

**Author:** Lluis Eriksson
**Target Preprint:** Islam Faisal, *Bound Entanglement with Negative Partial Transpose Exists* (`arXiv:2611.34921v1`, Nov 24, 2026)
**Licenses:** MIT (code, Lean 4 proofs, certificates) / CC-BY-4.0 (manuscript, figures)

## Main Breakthroughs

1. **Theorem 1 (Sharp Bell-State Fidelity Ceiling $1/2$, Separability of Outputs, Continuous Werner Intervals):**
   - Upgrades Faisal's separable-operation Bell-state fidelity ceiling from $(1+\sqrt{2})/4 \approx 0.6036$ to the **exact optimal separable ceiling $1/2$** (saturated by $|00\rangle\langle 00|$), proving via a multi-copy Horodecki–PPT bootstrap that every two-qubit output of any separable operation on $\rho^{\otimes n}$ is PPT and separable.
   - Lifts any certified Werner endpoint $\rho(d,\alpha_0)$ ($\alpha_0 < -1/d$) via an explicit local depolarizing LOCC channel $\Lambda_t$ ($t = \frac{\alpha(d+\alpha_0)}{\alpha_0(d+\alpha)} \in (0,1]$) to the entire continuous NPT interval $\alpha \in [\alpha_0, -1/d)$.
2. **Theorem 2 (Walled Brauer Artin–Wedderburn Collapse & Exact Sharp Threshold $d_{\min} = 8$):**
   - Collapses Faisal's $d^4 \times d^4$ ($4096 \times 4096$ at $d=8$) SDP to pure-integer Gram-twisted Artin–Wedderburn blocks of size $\le 3 \times 3$ (and $\le 2 \times 2$ on $J - Q$), a $14\times$ compression over Faisal's Table I $42\times 42$ blocks.
   - Proves via **23 exact rational piecewise-McCormick SDP-dual certificates** (`cert05`–`cert09`, exact zero stationarity residual, strictly PD dual blocks) that Faisal's covariant CP-map certificate method is strictly impossible across the continuum of parameters for every $d \in \{3, 4, 5, 6, 7\}$ ($w_7 \ge 7.009875 > 7$, continuous threshold $d_{\mathrm{crit}} \approx 7.2384$), establishing **$d_{\min} = 8$** as the exact sharp dimensional threshold.
3. **Theorem 3 (Zero-Float $d=8$ Verification, $+34.18\%$ Sharpened $Q_8^*$, and Universal Closed-Form $\Theta(1/\sqrt{d})$ Family for All $d \ge 9$):**
   - First complete zero-float rational verification of Faisal's $d=8$ certificate (`cert03`).
   - Explicit 6-entry-sparse all-integer sharpened $d=8$ witness $Q_8^*$ (`cert04`) certifying $\alpha \in [-1000/7559, -1/8)$ ($+34.18\%$ larger NPT excess $|8\alpha|-1$ than Faisal's $1/23$).
   - Single explicit closed-form algebraic family $Q(d)$ (`cert10`–`cert13`) whose **24 nontrivial leading Sylvester minors** have **strictly positive shifted polynomial coefficients** in $t = \sqrt{d} - 3 \ge 0$, certifying continuous NPT bound-entangled Werner intervals of width $\Theta(1/\sqrt{d})$ ($d|\alpha(d)| \sim \frac{25}{64}\sqrt{d}$) for **every integer $d \ge 9$ simultaneously**.

## Verification & Reproduction

```bash
# 1. Constructive Lean 4.36.0 formalization (20 theorems, 0 sorry, 0 Classical.choice, 0 warnings)
lean -DwarningAsError=true lean/NPTBoundEntanglement.lean

# 2. AST-audited zero-float exact rational verifier (16 SHA-256 certificates)
python verification/verify_npt_bound_entanglement.py

# 3. Adversarial 56-test suite (including AST audit & 4096x4096 Hilbert-space cross-check)
pytest -q tests/test_adversarial.py

# 4. Regenerate 300-DPI publication figures
python scripts/generate_figures.py
```

## AI Disclosure
Google Antigravity assisted with symbolic Artin–Wedderburn algebra computations, rational McCormick dual rounding, Lean 4 formalization, and manuscript drafting. All mathematical proofs, certificates, and claims were audited and verified by Lluis Eriksson.
