#!/usr/bin/env python3
"""
Programmatically renders Appendix B (appendix_kernel.tex):
- Exact-Q transcendental enclosure formulas used in verify_zero_float.py
- Finite-dimensional grid schedules (Case A 5..19, Case B 5..20)
- Exact-Q Bessel zero brackets for d = 21, 22 (j1, j2)
- Full 4-region per-dimension table for ALL d = 21..37 (j1, kappa_d, B1, max(B2a,B2b), mid, low, q>=6).
"""
import os
import sys
from fractions import Fraction

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
import scripts.verify_zero_float as v


def fmt_dec(f, nd=4, mode="round"):
    scale = 10 ** nd
    num = f.numerator * scale
    den = f.denominator
    if mode == "down":
        q = num // den
    elif mode == "up":
        q = (num + den - 1) // den
    else:
        q = (num * 2 + den) // (2 * den)
    sign = "-" if q < 0 else ""
    q = abs(q)
    whole, frac = divmod(q, scale)
    return f"{sign}{whole}.{frac:0{nd}d}"


def main():
    v.run_c06_bessel_zeros_and_lobes()
    rows_21_37 = []
    for d in range(21, 38):
        fd = Fraction(d, 1)
        nu = Fraction(d - 2, 2)
        bd = v.BESSEL_DATA[d]
        j1_lo, j1_hi = bd["j1_lo"], bd["j1_hi"]
        log_Csp_hi = v.HALF * v.q_ln_bounds(v.q_div(v.TWO, v.PI_LO))[1] + v.q_lgamma_bounds(Fraction(d, 2))[1] + (v.HALF * fd - v.ONE) * v.LN2_HI
        om_lo = v.ONE - v.q_div(nu * nu - v.QUARTER, j1_lo * j1_lo)
        log_A_hi = log_Csp_hi - v.QUARTER * v.q_ln_bounds(om_lo)[0]
        log_rho_hi = log_A_hi - v.HALF * (fd - v.ONE) * v.q_ln_bounds(j1_lo)[0]

        t3g_ub = v.ZERO
        for pi in range(32):
            pa = Fraction(d - 2, 1) + Fraction(pi, 32)
            pb = pa + Fraction(1, 32)
            al_min = Fraction(3, 2) * (fd - v.ONE) - pb
            lg_lo = v.q_lgamma_bounds(v.HALF * pa)[0]
            lt = (
                v.HALF * pb * v.LN2_HI
                + v.THREE * log_A_hi
                - (Fraction(3, 2) * (fd - v.ONE) - pb) * v.q_ln_bounds(j1_lo)[0]
                - v.q_ln_bounds(al_min)[0]
                + v.LN2_HI
                - v.HALF * pa * v.q_ln_bounds(v.TWO * fd)[0]
                - lg_lo
            )
            val = v.q_exp_bounds(lt)[1]
            if val > t3g_ub:
                t3g_ub = val

        im2 = v.q_gamma_main_ub(d, Fraction(d - 2, 1), v.TWO)
        chosen_k, b1_v, b2_v = None, None, None
        for k_cand in [Fraction(1, 1), Fraction(3, 2), Fraction(2, 1), Fraction(5, 2), Fraction(3, 1), Fraction(7, 2)]:
            q1 = v.TWO + v.q_div(k_cand, fd)
            q2 = min(Fraction(5, 2), v.TWO + v.q_div(Fraction(11, 5) * k_cand, fd))
            if q1 >= Fraction(5, 2):
                continue
            th1, th2 = q1 - v.TWO, q2 - v.TWO
            e1 = v.q_exp_bounds(v.QUARTER * (fd - v.ONE) * th1)[1]
            e2 = v.q_exp_bounds(v.QUARTER * (fd - v.ONE) * th2)[1]
            g1 = e1 * v.q_pow_real_bounds(t3g_ub, t3g_ub, th1, th1)[1]
            g2 = e2 * v.q_pow_real_bounds(t3g_ub, t3g_ub, th2, th2)[1]
            b1 = e1 * im2 + g1
            b2a = v.q_gamma_main_ub(d, Fraction(d - 2, 1), q2) + g1
            b2b = v.q_gamma_main_ub(d, Fraction(d - 2, 1), Fraction(5, 2)) + g2
            if b1 < v.ONE and b2a < v.ONE and b2b < v.ONE:
                chosen_k = k_cand
                b1_v = b1
                b2_v = max(b2a, b2b)
                break

        max_mid = v.ZERO
        for qa, qb in [(Fraction(5, 2), v.THREE), (v.THREE, v.FOUR), (v.FOUR, Fraction(6, 1))]:
            m_ub = v.q_gamma_main_ub(d, Fraction(d - 4, 1), qb)
            for pi in range(12):
                pa = Fraction(d - 4, 1) + Fraction(pi, 4)
                pb = pa + Fraction(1, 4)
                t_ub = v._tail_sp_box_ub(d, j1_lo, log_A_hi, log_rho_hi, pa, pb, qa, qb)
                if m_ub + t_ub > max_mid:
                    max_mid = m_ub + t_ub

        max_low = v.ZERO
        m_low = v.q_gamma_main_ub(d, Fraction(d - 4, 1), Fraction(5, 2))
        for pi in range(8):
            pa = Fraction(d - 4, 1) + Fraction(pi, 4)
            pb = pa + Fraction(1, 4)
            t_ub = v._tail_sp_box_ub(d, j1_lo, log_A_hi, log_rho_hi, pa, pb, v.TWO, Fraction(5, 2))
            if m_low + t_ub > max_low:
                max_low = m_low + t_ub

        c_dp_lo = v.q_div(Fraction(9, 49) * (fd - v.FOUR) * (fd - v.FOUR), fd + v.TWO)
        main_saving_lo = v.q_div(c_dp_lo, v.ONE + v.q_div(c_dp_lo, Fraction(6, 1)))
        max_6t6 = v.ZERO
        for pi in range(6):
            pa = Fraction(d - 4, 1) + Fraction(pi, 2)
            pb = pa + Fraction(1, 2)
            t6_ub = v._tail_sp_box_ub(d, j1_lo, log_A_hi, log_rho_hi, pa, pb, Fraction(6, 1), Fraction(6, 1))
            if Fraction(6, 1) * t6_ub > max_6t6:
                max_6t6 = Fraction(6, 1) * t6_ub
        q6_rat = v.q_div(max_6t6, main_saving_lo)
        assert max(b1_v, b2_v, max_mid, max_low, q6_rat) < v.ONE
        rows_21_37.append((d, j1_lo, j1_hi, chosen_k, b1_v, b2_v, max_mid, max_low, q6_rat))

    b21 = v.BESSEL_DATA[21]
    b22 = v.BESSEL_DATA[22]

    lines = [
        "For standalone auditability directly from the manuscript, we record the exact-$\\Q$ transcendental enclosure kernel implemented in \\texttt{scripts/\\allowbreak verify\\_zero\\_float.py} (at $80$-bit relative outward rounding via pure integer bit-shifts) together with the finite-dimensional grid schedules and full per-region $21\\le d\\le 37$ certificate parameters.",
        "",
        "\\paragraph{Exact-$\\Q$ transcendental enclosure kernel.}",
        "\\begin{itemize}[leftmargin=1.8em,itemsep=1pt]",
        "  \\item \\textbf{Constants $\\pi$, $\\ln 2$, $e$:} $\\pi = 16\\arctan(1/5) - 4\\arctan(1/239)$ via $40$-term alternating series (error $<2^{-185}$); $\\ln 2 = 2\\operatorname{atanh}(1/3)$ via $36$ terms plus exact geometric remainder (error $<2^{-115}$); $e=\\exp(1)$ via halving.",
        "  \\item \\textbf{Square root, $\\exp$, $\\ln$, and real powers:} $\\sqrt{p/q}$ uses exact integer square root $\\lfloor\\sqrt{pq\\cdot 2^{2k}}\\rfloor$; $\\exp(x)$ halves $m$ times until $|x/2^m|\\le\\frac{1}{2}$, evaluates the degree-$26$ Taylor polynomial ($27$ terms) with remainder $\\le 2|x/2^m|^{27}/27!<2^{-119}$, and squares $m$ times outwardly; $\\ln(x)$ scales $x=y\\cdot 2^k$ to $y\\in[\\frac{3}{4},\\frac{3}{2}]$, takes one square root so $|\\sqrt{y}-1|\\le\\frac{1}{4}$, and applies the $18$-term $\\operatorname{atanh}$ series with exact geometric remainder; $b^e$ evaluates $\\exp(e\\ln b)$ across all four endpoint products.",
        "  \\item \\textbf{Log-Gamma and Gamma minimum:} $\\ln\\Gamma(x)$ shifts via $\\Gamma(x)=\\Gamma(x+M)/\\prod_{j=0}^{M-1}(x+j)$ until $z=x+M\\ge 24$, then applies the Binet--Stieltjes alternating Stirling expansion $S_4(z) = (z-\\frac{1}{2})\\ln z - z + \\frac{1}{2}\\ln(2\\pi) + \\frac{1}{12z} - \\frac{1}{360z^3} + \\frac{1}{1260z^5} - \\frac{1}{1680z^7}$ whose remainder lies strictly in $(0, \\frac{1}{1188z^9})$ ($<10^{-15}$ for $z\\ge 24$). On $[a,b]$, $\\min_{[a,b]}\\Gamma$ uses strict convexity of $\\Gamma$ with certified minimum $x_{\\min}\\in[1.461,1.462]$ (check \\texttt{C01}).",
        "  \\item \\textbf{Spherical characteristic function $\\Lambda_d(u)$:} Alternating series $\\sum_{k\\ge 0}(-1)^k(u^2/4)^k/(k!(d/2)_k)$, whose terms strictly decrease once $u^2<4k(k+\\frac{d}{2}-1)$, bracketing $\\Lambda_d(u)$ between consecutive partial sums.",
        "\\end{itemize}",
        "",
        "\\paragraph{Finite-dimensional schedules ($5\\le d\\le 20$) and interlacing endpoints ($d=21,22$).}",
        "In Case~A (\\texttt{C04}), initial $p$-partitions of $(d-4,d-2)$ use $16$ boxes for $5\\le d\\le 9$ and $10$ boxes for $10\\le d\\le 19$ (adaptive bisection up to depth $5$ for $d\\le 7$, depth $4$ for $d\\ge 8$), with $N_t=48$ ($d\\in\\{5,8,9,10\\}$), $N_t=28$ ($d\\in\\{6,7\\}$), and $N_t=20$ ($d\\ge 11$). In Case~B (\\texttt{C08, C09}), the $[0,j_1^+]$ quadrature grid uses $N_u=136,104,76,60,52$ for $d=5,6,7,8,9$ and $N_u=48$ for $10\\le d\\le 20$ (with $\\max(8,\\lfloor N_u/4\\rfloor)$ cells on $[0,1]$), initial $(N_{p,\\mathrm{low}},N_{p,\\mathrm{hi}})$ splits of $(16,16)$, $(14,14)$, $(12,12)$, $(10,10)$ ($d=8..10$), and $(8,8)$ ($d=11..20$) with adaptive depth $\\le 5$ ($d\\le 6$) or $\\le 4$ ($d\\ge 7$), and $q$-partition nodes $\\{q_*,2.4,2.6,2.8,3,3.5,4,5,6,8\\}$ (adaptive depth $\\le 3$). For the interlacing check $j_k(d)<j_k(d+2)<j_{k+1}(d)$ at $d=19,20$ (completing Table~\\ref{tab:bessel}), check \\texttt{C06} certifies:",
        f"\\begin{{align*}} d=21:\\quad & j_1\\in[{fmt_dec(b21['j1_lo'],4,'down')},\\,{fmt_dec(b21['j1_hi'],4,'up')}],\\quad j_2\\in[{fmt_dec(b21['j2_lo'],4,'down')},\\,{fmt_dec(b21['j2_hi'],4,'up')}], \\\\ d=22:\\quad & j_1\\in[{fmt_dec(b22['j1_lo'],4,'down')},\\,{fmt_dec(b22['j1_hi'],4,'up')}],\\quad j_2\\in[{fmt_dec(b22['j2_lo'],4,'down')},\\,{fmt_dec(b22['j2_hi'],4,'up')}]. \\end{{align*}}",
        "",
        "\\begin{table}[ht]",
        "\\centering",
        "\\caption{Complete four-region exact-$\\Q$ quadrature-free certificate table for all $21\\le d\\le 37$ (\\texttt{C06, C07}): first zero bracket $[j_1^-,j_1^+]$, split $\\kappa_d$ ($q_1=2+\\kappa_d/d$), endpoint bound $B_1$, near-$2$ upper strip $\\max(B_{2a},B_{2b})$, mid-range $[2.5,6]$, lower strip $[d-4,d-2]\\times[2,2.5]$, and tail-to-saving ratio $6T_{\\mathrm{SP}}(6)/c_{d,d-4,6}$ on $q\\ge 6$ (all strictly $<1$).}",
        "\\label{tab:c07_full}",
        "\\footnotesize",
        "\\begin{tabular}{@{}cccccccc@{}}",
        "\\toprule",
        "$d$ & $[j_1^-,\\, j_1^+]$ & $\\kappa_d$ & $B_1$ & $\\max(B_{2a},B_{2b})$ & $[2.5,6]$ & Lower strip & $q\\ge 6$ ratio \\\\",
        "\\midrule",
    ]
    for d1, l1, h1, k1, b1, b2, mid, low, q6r in rows_21_37:
        ks = f"{k1.numerator}" if k1.denominator == 1 else f"{k1.numerator}/{k1.denominator}"
        lines.append(
            f"${d1}$ & $[{fmt_dec(l1,4,'down')},\\,{fmt_dec(h1,4,'up')}]$ & ${ks}$ & "
            f"${fmt_dec(b1,4,'up')}$ & ${fmt_dec(b2,4,'up')}$ & ${fmt_dec(mid,4,'up')}$ & "
            f"${fmt_dec(low,4,'up')}$ & ${fmt_dec(q6r,4,'up')}$ \\\\"
        )
    lines.extend([
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
    ])

    out_path = os.path.join(REPO, "paper", "appendix_kernel.tex")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"Wrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
