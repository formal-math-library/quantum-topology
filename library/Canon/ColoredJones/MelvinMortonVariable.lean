/-
The Melvin–Morton variable `z` of the coloured Jones polynomial at a root of unity.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Melvin–Morton variable `z`

The coloured Jones polynomial of a knot for the colour `N`, the representation of dimension `N`,
is evaluated at `q = exp (2πi/k)`.  In the Melvin–Morton expansion of its reduced form, a double
series in `h = q - 1` and `N h`, the product `N h` is replaced by the variable
`z = q^{N/2} - q^{-N/2}`.

## Main definition

* `ColoredJones.melvinMortonVariable N k`: the complex number `z = exp (πiN/k) - exp (-πiN/k)`.
-/

open scoped Real

namespace ColoredJones

/-- The **Melvin–Morton variable** `z = q^{N/2} - q^{-N/2}` at `q = exp (2πi/k)`, for integers
`N` and `k`: the colour `N`, the dimension of the representation, and the level `k`.  The power
`q^{N/2}` is `exp (πiN/k)`, so that `z` is the complex number `exp (πiN/k) - exp (-πiN/k)`, which
is `2i sin (πa)` with `a = N/k`.  It stands in for the product `N h`, `h = q - 1`, in the
Melvin–Morton series of the reduced coloured Jones polynomial of a knot: the two are related by
`N h = 2 log (√(1 + z²/4) + z/2) · h / log (1 + h)`, with leading term `z`.

See more: gukov-a-polynomial p.47
See more: gukov-a-polynomial p.52
See more: gukov-a-polynomial p.47
Convention: `q^{N/2}` is `exp (πiN/k)`; the source has `N ≥ 1` and `k ≠ 0`, and the formula is taken for all integers `N`; for `k = 0`, outside the source's domain, the value is `0`. -/
noncomputable def melvinMortonVariable (N k : ℤ) : ℂ :=
  Complex.exp (π * Complex.I * N / k) - Complex.exp (-(π * Complex.I * N / k))

end ColoredJones
