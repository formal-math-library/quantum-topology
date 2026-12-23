import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

namespace Complex

open Real in
/-- Faddeev's non-compact quantum dilogarithm in Kashaev's normalisation:
for `γ > 0` and `|Re p| < π + γ`,
`S_γ(p) = exp ((1/4) ∫_C e^{px} / (sinh (πx) sinh (γx) x) dx)`. The contour `C` runs along the
real axis with the singularity at `x = 0` below it. Here `C` is the horizontal line `Im x = c`,
with `c = min 1 (π / γ) / 2`. The integrand has no pole in `0 < Im x < min 1 (π / γ)`, and for
`|Re p| < π + γ` it decays exponentially in that strip. So every such line gives the same value.
Junk values: for `γ > 0` and `p` off the strip the integrand is not integrable, so the
integral is `0` and `S_γ(p) = 1`; at `γ = 0` the integrand is `e^{px} / 0 = 0`, so
`S_0(p) = 1`. For `γ < 0` the line is `Im x = π / (2γ)`, below `0`. It misses the poles unless
`π / (2γ) ∈ ℤ`, and the integral is generally not `0` (`γ = -2`, `p = 0` gives
`S ≈ 0.9585 + 0.2849 i`). This value means nothing in the sources. The extension of `S_γ` to
all of `ℂ` by its functional equation is not defined here. Fock–Goncharov (p. 7) print a like
integral for positive real `ħ`; that their `Φ^ħ` is the same function in other variables is not
shown here.
Kashaev (p. 4) prints the integral for `γ > 0` on the strip (3.1) and extends `S_γ` beyond it.
This declaration is a function of every real `γ` and every complex `p`, with no hypothesis: it is
the printed integral for `γ > 0` on the strip (3.1), and outside that range its values are the
junk values above, not the printed extension. A statement about `S_γ` carries `0 < γ` and its
strip condition itself.

See more: kashaev-hyperbolic-volume-conjecture, Eqs. (3.1)-(3.3).
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered.
See more: fock-goncharov-quantum-dilogarithm, §4.2, recalled formula preceding Proposition 4.2.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered (Faddeev 1995 formula).
Catalogue: qt-def-faddeev-s-non-compact-quantum-dilogarithm. -/
def faddeevDilog (γ : ℝ) (p : ℂ) : ℂ :=
  let c : ℝ := min 1 (π / γ) / 2
  exp ((1 / 4) * ∫ t : ℝ, exp (p * (t + c * I)) /
    ((t + c * I) * sinh (π * (t + c * I)) * sinh (γ * (t + c * I))))

open Real in
/-- Kashaev's auxiliary function `f_γ(p) = S_γ(γ - π) / S_γ(p)`, built from Faddeev's
quantum dilogarithm `S_γ = Complex.faddeevDilog γ`. Kashaev prints it on p. 4 for the range
described at `Complex.faddeevDilog`; this declaration is a function of every real `γ` and every
complex `p`, and outside the printed range it is the quotient of the values of
`Complex.faddeevDilog` described there.

See more: kashaev-hyperbolic-volume-conjecture, Eqs. (3.1)-(3.3).
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered.
See more: fock-goncharov-quantum-dilogarithm, §4.2, recalled formula preceding Proposition 4.2.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered (Faddeev 1995 formula).
Catalogue: qt-def-faddeev-s-non-compact-quantum-dilogarithm. -/
def faddeevF (γ : ℝ) (p : ℂ) : ℂ :=
  faddeevDilog γ (γ - π) / faddeevDilog γ p

open Real in
/-- Kashaev's auxiliary function `f̄_γ(p) = S_γ(-p) / S_γ(π - γ)`, built from Faddeev's
quantum dilogarithm `S_γ = Complex.faddeevDilog γ`. Kashaev prints it on p. 4 for the range
described at `Complex.faddeevDilog`; this declaration is a function of every real `γ` and every
complex `p`, and outside the printed range it is the quotient of the values of
`Complex.faddeevDilog` described there.

See more: kashaev-hyperbolic-volume-conjecture, Eqs. (3.1)-(3.3).
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered.
See more: fock-goncharov-quantum-dilogarithm, §4.2, recalled formula preceding Proposition 4.2.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered (Faddeev 1995 formula).
Catalogue: qt-def-faddeev-s-non-compact-quantum-dilogarithm. -/
def faddeevFBar (γ : ℝ) (p : ℂ) : ℂ :=
  faddeevDilog γ (-p) / faddeevDilog γ (π - γ)

end Complex
