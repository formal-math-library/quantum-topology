/-
The complexification of a finite-dimensional real vector space, as a space of linear maps.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The complexification of a vector space

The complexification `T ⊗ ℂ` of a finite-dimensional real vector space `T` is the space of the real
linear maps from the dual of `T` to `ℂ`.  In this form the complexifications of the fibres of a real
vector bundle are a complex vector bundle by the constructions of Mathlib.

## Main definition

* `ComparisonTheorems.FramingNumber.Complexified`: the complexification.
-/

open Module

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The inclusion of the real numbers in the complex numbers preserves the norm. -/
theorem ringHomIsometric_algebraMap : RingHomIsometric (algebraMap ℝ ℂ) :=
  ⟨fun {x} => norm_algebraMap' ℂ x⟩

attribute [local instance] ringHomIsometric_algebraMap

/-- The complexification `T ⊗ ℂ` of a finite-dimensional real vector space `T`, as the complex
vector space of the real linear maps from the dual of `T` to `ℂ`: the vector `v ⊗ z` is the map
`ℓ ↦ ℓ v • z`. -/
abbrev Complexified (T : Type) [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] : Type :=
  (T →L[ℝ] ℝ) →SL[algebraMap ℝ ℂ] ℂ

/-- The complexification of a finite-dimensional space is finite-dimensional. -/
theorem finiteDimensional_complexified (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] : FiniteDimensional ℂ (Complexified T) := by
  let β := finBasis ℝ (T →L[ℝ] ℝ)
  let ε : Complexified T →ₗ[ℂ] Fin (finrank ℝ (T →L[ℝ] ℝ)) → ℂ :=
    { toFun := fun L i => L (β i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective ε fun L L' h => ContinuousLinearMap.ext fun ℓ => ?_
  rw [← β.sum_repr ℓ]
  simp only [map_sum, map_smulₛₗ]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun h i)

end ComparisonTheorems.FramingNumber
