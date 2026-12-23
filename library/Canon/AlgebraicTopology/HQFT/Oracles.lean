import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.PowerSeries.WellKnown

noncomputable section

open Nat

namespace PowerSeries

variable (A : Type*) [Ring A] [Algebra ℚ A]

/-- The hyperbolic sinc power series `s(X) = sinh(X) / X = ∑_{k ≥ 0} X^{2k} / (2k+1)!` over a
`ℚ`-algebra `A`: the coefficient of `X^n` is `1 / (n+1)!` for even `n` and `0` for odd `n`.
It is the quotient by `X` of the hyperbolic sine series `(exp X - exp (-X)) / 2`, which has zero
constant term, so the quotient is a genuine power series (constant term `1`), not a Laurent
series.

See more: Gilmer, Masbaum, Dimension of the skein module of a surface times a circle, §7,
unnumbered (the function `s(t)`, p. 9).

Catalogue: qt-not-the-function-s-t-sinh-t-t. -/
def sinhc : PowerSeries A :=
  mk fun n => if Even n then algebraMap ℚ A (1 / (n + 1)!) else 0

/-- The coefficients of the hyperbolic sinc series: `1 / (n+1)!` in even degree `n`, `0` in odd
degree.

See more: Gilmer, Masbaum, Dimension of the skein module of a surface times a circle, §7,
unnumbered (the function `s(t)`, p. 9).

Catalogue: qt-not-the-function-s-t-sinh-t-t. -/
@[simp]
theorem coeff_sinhc (n : ℕ) :
    coeff n (sinhc A) = if Even n then algebraMap ℚ A (1 / (n + 1)!) else 0 :=
  coeff_mk _ _

end PowerSeries

namespace Complex

/-- The hyperbolic sinc function `s(z) = sinh(z) / z` on `ℂ`, with its removable singularity
filled in: `s(0) = 1`. It is the entire function with Taylor series `PowerSeries.sinhc ℚ`,
`s(z) = ∑_{k ≥ 0} z^{2k} / (2k+1)!` for every `z`; without the case split Lean's convention
`0 / 0 = 0` would give `s(0) = 0`, which is not the value of that series. The real function
`t ↦ sinh(t) / t` of the source is its restriction to `ℝ`.

See more: Gilmer, Masbaum, Dimension of the skein module of a surface times a circle, §7,
unnumbered (the function `s(t)`, p. 9).

Catalogue: qt-not-the-function-s-t-sinh-t-t. -/
def sinhc (z : ℂ) : ℂ :=
  if z = 0 then 1 else sinh z / z

/-- Away from `0`, the hyperbolic sinc function is `sinh z / z`.

See more: Gilmer, Masbaum, Dimension of the skein module of a surface times a circle, §7,
unnumbered (the function `s(t)`, p. 9).

Catalogue: qt-not-the-function-s-t-sinh-t-t. -/
@[simp]
theorem sinhc_of_ne_zero {z : ℂ} (hz : z ≠ 0) : sinhc z = sinh z / z :=
  if_neg hz

end Complex
