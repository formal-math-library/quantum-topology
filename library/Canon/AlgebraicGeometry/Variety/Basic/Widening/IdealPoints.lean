import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Nullstellensatz

namespace AlgebraicGeometry

/-- The probe: `X₀` lies in the ideal of the origin of `ℚ^ℕ`, a space of infinitely many
coordinates. -/
theorem X_zero_mem_vanishingIdeal_origin_nat_rat :
    (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ∈
      MvPolynomial.vanishingIdeal ℚ ({0} : Set (ℕ → ℚ)) := by
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro x rfl
  simp

/-- The probe: `X₀² - 2 ∈ ℚ[X₀]` lies in the ideal of the point `√2` of `ℝ¹`, a point with
coordinates outside the field of coefficients. -/
theorem X_sq_sub_two_mem_vanishingIdeal_sqrt_two :
    (MvPolynomial.X 0 ^ 2 - 2 : MvPolynomial (Fin 1) ℚ) ∈
      MvPolynomial.vanishingIdeal ℚ ({fun _ ↦ Real.sqrt 2} : Set (Fin 1 → ℝ)) := by
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro x rfl
  norm_num

end AlgebraicGeometry
