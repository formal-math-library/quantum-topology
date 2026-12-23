import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Left fibrations and inner fibrations

## Main results

* `SSet.leftHornInclusions_eq_sup`: the left horn inclusions are the inner ones and the initial
  ones.
* `SSet.leftFibrations_iff_innerFibrations`: the left fibrations are the inner fibrations that lift
  against the horns `Λ[n, 0]`.
-/

universe u

open CategoryTheory Simplicial

namespace SSet

/-- **Left horn inclusions** are the inner horn inclusions and the inclusions of the horns `Λ[n, 0]`
with `n ≥ 1`. -/
theorem leftHornInclusions_eq_sup : leftHornInclusions.{u} =
    innerHornInclusions ⊔ .ofHoms fun n : ℕ => Λ[n + 1, 0].ι := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ _ _ ⟨i, hi⟩
    obtain rfl | h := eq_or_ne i 0
    · exact Or.inr ⟨_⟩
    · exact Or.inl (horn_ι_mem_innerHornInclusions (Fin.pos_of_ne_zero h) hi)
  · rintro _ _ _ ⟨i, h0, hi⟩
    exact .intro i hi
  · rintro _ _ _ ⟨n⟩
    exact .intro 0 Fin.last_pos

/-- **Left fibrations** are the inner fibrations with the right lifting property against the
inclusions of the horns `Λ[n, 0]` with `n ≥ 1`. -/
theorem leftFibrations_iff_innerFibrations {X S : SSet.{u}} {p : X ⟶ S} :
    leftFibrations p ↔ innerFibrations p ∧ ∀ n : ℕ, HasLiftingProperty Λ[n + 1, 0].ι p := by
  rw [leftFibrations, leftHornInclusions_eq_sup]
  refine ⟨fun h => ⟨fun _ _ i hi => h i (Or.inl hi), fun n => h _ (Or.inr ⟨n⟩)⟩, fun h _ _ i => ?_⟩
  rintro (hi | ⟨⟨n⟩⟩)
  exacts [h.1 i hi, h.2 n]

end SSet
