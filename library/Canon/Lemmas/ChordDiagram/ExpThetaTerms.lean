/-
The terms of the exponential of the chord diagram with one chord.
-/
import Canon.ChordDiagram.ExpTheta

/-!
# The terms of `exp(αΘ)`

The powers of the diagram `Θ` with one chord have one degree each, so the exponential series of `αΘ`
is read off term by term.

## Main results

* `ChordDiagram.eq_expTheta_iff`: `exp(αΘ)` is the series with the terms `αⁿ Θⁿ / n!`.
-/

open PowerSeries

namespace ChordDiagram

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The exponential series of the source.**  In the completed algebra of chord diagrams on a
circle `exp(αΘ)` is the only element whose term of degree `n`, for every `n`, is `αⁿ / n!` times the
`n`-th power of the diagram `Θ` with one chord. -/
theorem eq_expTheta_iff {α : R} {x : GradedCompletion (Space.degree R 1)} :
    x = expTheta R α ↔ ∀ n, coeff n (x : PowerSeries (Space R 1)) =
      (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * α ^ n) • Space.of R theta ^ n := by
  have key : ∀ n, coeff n (expTheta R α : PowerSeries (Space R 1)) =
      (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * α ^ n) • Space.of R theta ^ n := fun n ↦ by
    have h : ∀ j, ((thetaSeries R α : PowerSeries (Space R 1)) ^ j) =
        monomial j ((α • Space.of R theta) ^ j) := fun j ↦ by
      rw [thetaSeries, monomial_pow, mul_one]
    rw [expTheta, GradedCompletion.exp, coeff_mk, Finset.sum_eq_single_of_mem n (by simp)
      fun j _ hj ↦ by rw [h, coeff_monomial, if_neg hj.symm, smul_zero], h, coeff_monomial_same,
      smul_pow, mul_smul]
  exact ⟨fun h n ↦ h ▸ key n,
    fun h ↦ Subtype.ext (PowerSeries.ext fun n ↦ (h n).trans (key n).symm)⟩

end ChordDiagram
