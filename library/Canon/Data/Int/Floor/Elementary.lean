import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section

open Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- **The polynomial remainder `g mod h`.** For `g, h ∈ R[X]` with `lc(h)` a unit, the unique
`r ∈ R[X]` with `deg r < deg h` and `g = h q + r` for some `q ∈ R[X]` (division with remainder,
Shoup's Theorem 7.10). It is computed as the remainder `g %ₘ (h · lc(h)⁻¹)` of division by the
monic associate of `h`; over a field it is Mathlib's `g % h`. If `h` is a unit
constant, `g mod h = 0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §7.2.2, unnumbered.
Catalogue: nt-not-polynomial-remainder-mod-operator. -/
def modOfIsUnitLeadingCoeff (g h : R[X]) (hh : IsUnit h.leadingCoeff) : R[X] :=
  g %ₘ (h * C (↑hh.unit⁻¹ : R))

end Polynomial

namespace Real

/-- **The iterated logarithm `log* x`.** The minimum number `k` of applications of the base-2
logarithm `log₂` to `x` needed to obtain a number `≤ 1`: the least `k` with
`log₂^[k] x ≤ 1`, where `log₂ = Real.logb 2`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.6, Notes, unnumbered.
Catalogue: nt-def-iterated-logarithm. -/
def logStar (x : ℝ) : ℕ :=
  sInf {k : ℕ | (logb 2)^[k] x ≤ 1}

end Real

namespace Complex

/-- **The max norm `M(α)` of a complex number.** For `α = a + bi` with `a, b ∈ ℝ`,
`M(α) = max {|a|, |b|}`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, p. 456, unnumbered
(prose before Exercise 16.37).
Catalogue: nt-def-max-norm-norm. -/
def maxNorm (α : ℂ) : ℝ :=
  max |α.re| |α.im|

end Complex

end
