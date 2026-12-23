/-
Integrals over the conjugacy classes of the quaternions.
-/
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrals over the conjugacy classes of the quaternions

The group of nonzero quaternions is compact modulo its centre: a conjugacy class is the orbit of one
element under the unit quaternions.  The integral of a function over the orbit is an invariant
distribution: it does not change if the function is conjugated by any nonzero quaternion.

## Main statements

* `ComplementaryLemmas.TraceFormula.integral_conj_sphere`: the integral is invariant.
-/

open MeasureTheory Metric
open scoped Quaternion

namespace ComplementaryLemmas.TraceFormula

/-- Conjugation by a nonzero quaternion is conjugation by a unit quaternion. -/
theorem exists_sphere_conj_eq (y : ℍ[ℝ]ˣ) : ∃ u : sphere (0 : ℍ[ℝ]) 1, ∀ x : ℍ[ℝ]ˣ,
    y⁻¹ * x * y = (unitSphereToUnits ℍ[ℝ] u)⁻¹ * x * unitSphereToUnits ℍ[ℝ] u := by
  have hy : ‖(y : ℍ[ℝ])‖ ≠ 0 := norm_ne_zero_iff.2 y.ne_zero
  refine ⟨⟨‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ]), by simp [norm_smul, hy]⟩, fun x => Units.ext ?_⟩
  simp [smul_inv₀, smul_smul, hy]

variable [MeasurableSpace (sphere (0 : ℍ[ℝ]) 1)] [BorelSpace (sphere (0 : ℍ[ℝ]) 1)]
  (μ : Measure (sphere (0 : ℍ[ℝ]) 1))

/-- **The integral over a conjugacy class is invariant**: it has one value at a function and at all
its conjugates. -/
theorem integral_conj_sphere [μ.IsMulLeftInvariant] (f : ℍ[ℝ]ˣ → ℂ) (s y : ℍ[ℝ]ˣ) :
    ∫ g, f (y⁻¹ * (unitSphereToUnits ℍ[ℝ] g * s * (unitSphereToUnits ℍ[ℝ] g)⁻¹) * y) ∂μ =
      ∫ g, f (unitSphereToUnits ℍ[ℝ] g * s * (unitSphereToUnits ℍ[ℝ] g)⁻¹) ∂μ := by
  obtain ⟨u, hu⟩ := exists_sphere_conj_eq y
  rw [← integral_mul_left_eq_self _ u]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [hu, map_mul]
  group

end ComplementaryLemmas.TraceFormula
