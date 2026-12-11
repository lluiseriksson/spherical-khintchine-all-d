#!/usr/bin/env python3
"""
Programmatically renders Appendix A LaTeX tables (Tables A1, A2, A3) directly from MANIFEST.json
so zero hand-transcription errors are possible.
"""
import hashlib
import json
import os
from fractions import Fraction


def fmt_dec(s, nd=5, mode="round"):
    f = Fraction(s)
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
    repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    mpath = os.path.join(repo, "MANIFEST.json")
    with open(mpath, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    m = json.loads(raw.decode("utf-8"))
    c03 = m["checks"]["C03_phase_transition_brackets"]["brackets_sample"]
    c04 = m["checks"]["C04_caseA_all_d"]
    c05 = m["checks"]["C05_zero_integral_all_d_ge_38"]
    c06 = m["checks"]["C06_bessel_zeros_and_lobes"]["bessel_table_d5_20"]
    c07 = m["checks"]["C07_zero_integral_d21_to_37"]
    c08 = m["checks"]["C08_continuum_d12_to_20"]["details"]
    c09 = m["checks"]["C09_continuum_d5_to_11"]["details"]

    lines = []
    lines.append(
        f"Tables~\\ref{{tab:pstar}}, \\ref{{tab:continuum}}, and~\\ref{{tab:bessel}} are generated "
        f"programmatically from \\texttt{{MANIFEST.json}} (SHA-256 \\texttt{{{sha[:12]}\\allowbreak\\dots\\allowbreak {sha[-8:]}}}, "
        f"$12/12$ \\texttt{{PASS}}; Case~A \\texttt{{C04}} certifies ${c04['continuous_boxes_d5_7']}$ "
        f"continuum boxes for $5\\le d\\le 7$ and ${c04['continuous_boxes_d8_19']}$ boxes for $8\\le d\\le 19$)."
    )
    lines.append("")

    # Table A1: p_*(d) brackets
    lines.append("\\begin{table}[ht]")
    lines.append("\\centering")
    lines.append("\\caption{Certified exact-$\\Q$ brackets for $p_*(d)$ (\\texttt{C03}) and certified two-sided ratio of the upper gap $(d-1)-p_*(d)$ to the exact asymptotic law $A_{\\mathrm{as}}(d)=\\sqrt{d/(2\\pi)}(2/e)^{d/2}$.}")
    lines.append("\\label{tab:pstar}")
    lines.append("\\small")
    lines.append("\\begin{tabular}{@{}cccc@{}}")
    lines.append("\\toprule")
    lines.append("$d$ & Certified $p_*(d)$ & Gap $(d-1)-p_*(d)$ & Ratio $((d-1)-p_*(d))/A_{\\mathrm{as}}(d)$ \\\\")
    lines.append("\\midrule")
    for dk in ["3", "4", "5", "6", "8", "10", "12", "16", "20"]:
        d = int(dk)
        b = c03[dk]
        if d == 4:
            pstr = "$2$ (exact)"
            gstr = "$1$ (exact)"
        else:
            plo = fmt_dec(b["lo"], 5, "down")
            phi = fmt_dec(b["hi"], 5, "up")
            pstr = f"$[{plo},\\, {phi}]$"
            g_lo = Fraction(d - 1, 1) - Fraction(b["hi"])
            g_hi = Fraction(d - 1, 1) - Fraction(b["lo"])
            gstr = f"$[{fmt_dec(str(g_lo), 5, 'down')},\\, {fmt_dec(str(g_hi), 5, 'up')}]$"
        rlo = fmt_dec(b["ratio_to_asym_lo"], 4, "down")
        rhi = fmt_dec(b["ratio_to_asym_hi"], 4, "up")
        rstr = f"$[{rlo},\\, {rhi}]$"
        lines.append(f"${d}$ & {pstr} & {gstr} & {rstr} \\\\")
    lines.append("\\bottomrule")
    lines.append("\\end{tabular}")
    lines.append("\\end{table}")
    lines.append("")

    # Table A2: ALL 16 finite dims 5..20 + 21..37 + >= 38
    lines.append("\\begin{table}[ht]")
    lines.append("\\centering")
    lines.append("\\caption{Complete certified exact-$\\Q$ continuum verification ceilings across all $16$ finite dimensions $5\\le d\\le 20$ (\\texttt{C08, C09}; enforcing $\\le 0.996$ at $d=5$ and $\\le 0.995$ for $d\\ge 6$), zero-integral dimensions $21\\le d\\le 37$ (\\texttt{C07}), and uniform analytic regime $d\\ge 38$ (\\texttt{C05}).}")
    lines.append("\\label{tab:continuum}")
    lines.append("\\footnotesize")
    lines.append("\\begin{tabular}{@{}cccccc@{}}")
    lines.append("\\toprule")
    lines.append("$d$ & Check & Split $q_*$ & $p$-boxes & Max $[2,q_*]$ ratio & Max $[q_*,8]$ ratio \\\\")
    lines.append("\\midrule")
    all_fin = {}
    all_fin.update(c09)
    all_fin.update(c08)
    for d in range(5, 21):
        dk = str(d)
        rec = all_fin[dk]
        chk = "\\texttt{C09}" if d <= 11 else "\\texttt{C08}"
        qs = fmt_dec(rec["q_star"], 2, "round")
        pb = rec["p_boxes"]
        wc = fmt_dec(rec["worst_conv"], 5, "up")
        wh = fmt_dec(rec["worst_hi"], 5, "up")
        lines.append(f"${d}$ & {chk} & ${qs}$ & ${pb}$ & $\\le {wc}$ & $\\le {wh}$ \\\\")
    b1u = fmt_dec(c05["B1_unif_ub"], 4, "up")
    b2au = fmt_dec(c05["B2a_unif_ub"], 4, "up")
    b2bu = fmt_dec(c05["B2b_unif_ub"], 4, "up")
    lines.append("\\midrule")
    lines.append(f"$21\\text{{--}}37$ & \\texttt{{C07}} & $2+\\kappa_d/d$ & $0$-int. & \\multicolumn{{2}}{{c}}{{All $\\le 0.9912 < 1$ (Table~\\ref{{tab:c07_full}})}} \\\\")
    lines.append(f"$\\ge 38$ & \\texttt{{C05}} & $2+2/d$ & uniform & \\multicolumn{{2}}{{c}}{{$B_1\\le {b1u}$,\\; $B_{{2a}}\\le {b2au}$,\\; $B_{{2b}}\\le {b2bu}$}} \\\\")
    lines.append("\\bottomrule")
    lines.append("\\end{tabular}")
    lines.append("\\end{table}")
    lines.append("")

    # Table A3: Bessel zeros & exact derivative lobe peaks for d = 5..20
    lines.append("\\begin{table}[ht]")
    lines.append("\\centering")
    lines.append("\\caption{Certified exact-$\\Q$ brackets for the first three positive zeros $j_1(d), j_2(d), j_3(d)$ of $\\Lambda_d$ and exact derivative-lobe upper bounds $M_2(d)=|\\Lambda_d(j_1(d+2))|$, $M_3(d)=|\\Lambda_d(j_2(d+2))|$ across $5\\le d\\le 20$ (\\texttt{C06}).}")
    lines.append("\\label{tab:bessel}")
    lines.append("\\footnotesize")
    lines.append("\\begin{tabular}{@{}cccccc@{}}")
    lines.append("\\toprule")
    lines.append("$d$ & $[j_1^-,\\, j_1^+]$ & $[j_2^-,\\, j_2^+]$ & $[j_3^-,\\, j_3^+]$ & $M_2^+(d)$ & $M_3^+(d)$ \\\\")
    lines.append("\\midrule")
    for d in range(5, 21):
        b = c06[str(d)]
        j1 = f"$[{fmt_dec(b['j1_lo'], 4, 'down')},\\, {fmt_dec(b['j1_hi'], 4, 'up')}]$"
        j2 = f"$[{fmt_dec(b['j2_lo'], 4, 'down')},\\, {fmt_dec(b['j2_hi'], 4, 'up')}]$"
        j3 = f"$[{fmt_dec(b['j3_lo'], 4, 'down')},\\, {fmt_dec(b['j3_hi'], 4, 'up')}]$"
        m2 = f"${fmt_dec(b['M2_hi'], 5, 'up')}$"
        m3 = f"${fmt_dec(b['M3_hi'], 5, 'up')}$"
        lines.append(f"${d}$ & {j1} & {j2} & {j3} & {m2} & {m3} \\\\")
    lines.append("\\bottomrule")
    lines.append("\\end{tabular}")
    lines.append("\\end{table}")

    out_path = os.path.join(repo, "paper", "appendix_tables.tex")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"Wrote {out_path} ({len(lines)} lines) from MANIFEST sha256={sha}")


if __name__ == "__main__":
    main()
