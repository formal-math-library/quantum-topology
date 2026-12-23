import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.LaurentSeries

/-!
# The balanced expansion of a rational function

A rational function `R = a / b` in a variable `T` has an expansion at `T = 0`, a Laurent series
in `T`, and one at `T = ∞`, a Laurent series in `T⁻¹`.  Their average, a series in both directions,
is the balanced or symmetric expansion of `R`.

## Main definitions

* `LaurentPolynomial.expansionAtOrigin`: a Laurent polynomial read as a Laurent series in `T`.
* `LaurentPolynomial.balancedExpansion a b`: the coefficients of the balanced expansion of
  `a / b`, as a function of the exponent.
-/

namespace LaurentPolynomial

/-- A Laurent polynomial over `ℚ` read as a Laurent series in `T`: the ring homomorphism that
sends `T` to the series with the single coefficient `1` at exponent `1`. -/
noncomputable def expansionAtOrigin : LaurentPolynomial ℚ →+* LaurentSeries ℚ :=
  eval₂ (HahnSeries.C : ℚ →+* LaurentSeries ℚ)
    (Units.mk0 (HahnSeries.single (1 : ℤ) (1 : ℚ)) (by simp))

/-- The **balanced** (symmetric) **expansion** of the rational function `a / b`, for Laurent
polynomials `a` and `b` in `T` with `b ≠ 0`: the function that sends an exponent `k` to the average
of the coefficient of `T ^ k` in the expansion of `a / b` at `T = 0`, a Laurent series in `T`, and
of the coefficient of `T ^ k` in its expansion at `T = ∞`, a Laurent series in `T⁻¹`.  The second
is the coefficient of `T ^ (-k)` in the expansion at `0` of the function with `T⁻¹` in place of
`T`.

See more: gukov-manolescu-two-variable-series p.9; gukov-manolescu-two-variable-series p.6
Convention: the expansion is given by its coefficients, in any variable `T` (for a function of a square root of `x`, `T ^ k` stands for `x ^ (k / 2)`); for `b = 0`, which is no rational function, every coefficient is `0`. -/
noncomputable def balancedExpansion (a b : LaurentPolynomial ℚ) (k : ℤ) : ℚ :=
  ((expansionAtOrigin a / expansionAtOrigin b).coeff k +
    (expansionAtOrigin (invert a) / expansionAtOrigin (invert b)).coeff (-k)) / 2

end LaurentPolynomial
