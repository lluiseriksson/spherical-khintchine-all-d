# Complete All-Dimension Sharp Negative-Moment Spherical Khintchine Inequalities, the Exact Exponential Haagerup Phase Transition $p_*(d)$, and Uniqueness of Polydisc Slicing

**Author:** Lluis Eriksson  
**License:** MIT (`LICENSE`)  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`-only, zero Mathlib, zero `Classical.choice`, zero `sorry`)

## Overview

For independent random vectors $\xi_1, \dots, \xi_n$ uniformly distributed on the unit sphere $S^{d-1} \subset \mathbb{R}^d$ and unit weights $a = (a_1, \dots, a_n) \in S^{n-1}$, this repository provides a complete, self-contained proof and five-layer verification suite for the sharp negative-moment spherical Khintchine inequality across **every ambient dimension $d \ge 5$ and every exponent $p \in (0, d - 1)$** (combining with Chasapis–König–Tkocz 2021 for $d = 3$ and Chasapis–Singh–Tkocz 2024 for $d = 4$ to resolve all $d \ge 3$):

$$\mathbb{E}\!\left[\left\|\sum_{i=1}^n a_i \xi_i\right\|_2^{-p}\right] \;\le\; \max\!\bigl(G(d, p),\; \mathrm{n2}(d, p)\bigr),$$

where $G(d, p) = \mathbb{E}[\|G_d\|_2^{-p}]$ for $G_d \sim \mathcal{N}(0, \frac{1}{d} I_d)$ and $\mathrm{n2}(d, p) = \mathbb{E}[\|\frac{\xi_1 + \xi_2}{\sqrt{2}}\|_2^{-p}]$.

### Main Results

1. **Theorem 1 (Uniqueness of $p_*(d)$, Polydisc-Slicing Uniqueness, & Exact Exponential Asymptotic Law — all integers $d \ge 3$ and real $d \ge 4$):**
   - For every integer $d \ge 3$ (and real $d \ge 4$), $R_d(p) := \mathrm{n2}(d, p)/G(d, p) = 1$ has a **unique** root $p_*(d) \in (0, d - 1)$ (4-line Laplace sign-change proof).
   - **Polydisc-Slicing Uniqueness:** $p_*(d) = d - 2 \iff d = 4$; strictly $p_*(3) < 1$ and $p_*(d) \in (d - 2, d - 1)$ for all $d \ge 5$.
   - **Exact Exponential Collapse:** $(d - 1) - p_*(d) = \sqrt{\frac{d}{2\pi}}\left(\frac{2}{e}\right)^{d/2}\bigl(1 + O(d^{-1})\bigr)$ as $d \to \infty$, supplemented by certified non-asymptotic exact-$\mathbb{Q}$ brackets in Appendix A.
2. **Theorem 2 (Complete Case A, $\max_i a_i^2 \ge \frac{1}{2}$ — all $d \ge 5$, all $p \in (0, d - 1)$):**
   - $0 < p \le d - 4$: Baernstein–Culverhouse bisubharmonicity.
   - $p \in [d - 2, d - 1)$: 3-line Gauss Hypergeometric Shell Theorem.
   - $p \in (d - 4, d - 2)$: 2-line Euler–Gauss strict decrease on $[1, \infty)$, 2-line proof $2^{p/2} < G(d, p)$ for all $d \ge 20$, and global 4th-moment quadratic majorants certified continuously in exact $\mathbb{Q}$ for $5 \le d \le 19$.
3. **Theorem 3 (Complete Case B, $\max_i a_i^2 \le \frac{1}{2}$, & All-Dimension Sharp Spherical Khintchine Theorem — all $d \ge 5$, all $p \in (0, d - 1)$):**
   - **$d \ge 38 \to \infty$:** 100% explicit, hand-checkable zero-integral, zero-citation Robbins–Stirling analytic proof via 3-line Sturm lower bound ($d \ge 4$), 6-line Liouville–Green Sonine–Pólya envelope, 1-line linearized-quartic Gamma bound, unconditional log-linearized convexity, and a single closed-form strictly decreasing universal tail envelope $T_{\mathrm{env}}(d,q)$.
   - **$21 \le d \le 37$:** 100% zero-integral exact-$\mathbb{Q}$ proof using alternating Bessel series zero enclosures $j_{\nu,1}^-$.
   - **$5 \le d \le 20$:** 100% continuous exact-$\mathbb{Q}$ interval-box certification over $(d - 4, d - 1) \times [2, \infty)$ using exact derivative lobe extrema $M_2(d) = |\Lambda_d(j_1(d+2))|$, $M_3(d) = |\Lambda_d(j_2(d+2))|$ with mandatory $\ge 0.4\%$ headroom ($\le 0.996$ at $d=5$, $\le 0.995$ for $d \ge 6$).
4. **Corollary 4 (Unified Sharp Polyball Slicing for $(B_2^m)^n$, all $m \ge 2$):**
   - Setting $p = d - 2 = m$ simultaneously unifies Oleszkiewicz–Pełczyński ($m = 2$, unique coincidence $R_4(2) = 1$) and Brzezinski ($m \ge 3$, strict Gaussian dominance $R_{m+2}(m) < 1$).

## Five-Layer Verification

```bash
# 1. Pure Init-only Lean 4.36.0 (60 theorems, 0 sorry, 0 Classical.choice)
cd lean && lake build && lake env lean -DwarningAsError=true SphericalKhintchineAllD.lean && lake env lean AuditAxioms.lean

# 2. AST-pure zero-float exact-Q verifier (C01-C12 -> MANIFEST.json)
python3 scripts/verify_zero_float.py

# 3. Adversarial 40-digit mpmath + Fourier + tamper control test suite
pytest -v tests/test_adversarial.py

# 4. Regenerate Appendix A exact-Q tables, 300-DPI STIX figures & compile LaTeX manuscript
python3 scripts/render_appendix_tables.py
python3 scripts/make_figures.py
cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```
