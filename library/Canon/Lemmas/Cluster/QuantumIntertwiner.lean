/-
Auxiliary facts for the intertwiners of quantum cluster varieties.
-/
import Canon.Cluster.RationalFeed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.LinearAlgebra.Determinant

/-!
# Auxiliary facts for quantum cluster intertwiners

The diagonal of an exchange matrix vanishes, and linear involutions preserve Lebesgue measure.
-/

open MeasureTheory

namespace Cluster.RationalFeed

/-- The diagonal of an exchange matrix vanishes. -/
theorem exchange_self {I : Type*} [Finite I] (f : RationalFeed I) (p : I) : f.ε p p = 0 := by
  have h := f.skew p p
  have h2 : (f.ε p p : ℚ) / f.d p = 0 := by linarith
  simpa [(f.d_pos p).ne'] using h2

end Cluster.RationalFeed

/-- A linear involution of `ℝ^I` preserves Lebesgue measure. -/
theorem LinearMap.measurePreserving_volume_of_involutive {I : Type*} [Fintype I]
    {L : (I → ℝ) →ₗ[ℝ] (I → ℝ)} (h : Function.Involutive L) :
    MeasurePreserving L volume volume := by
  have hdet : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, show L ∘ₗ L = LinearMap.id from LinearMap.ext h, LinearMap.det_id]
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (by intro h0; simp [h0] at hdet)]
  rcases mul_self_eq_one_iff.1 hdet with h1 | h1 <;> simp [h1]
