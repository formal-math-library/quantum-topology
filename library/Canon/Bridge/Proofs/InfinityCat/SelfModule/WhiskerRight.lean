import Canon.Bridge.Proofs.InfinityCat.SelfModule.Segal

/-!
# Products of equivalences with an infinity-category

## Main results

* `InfinityCat.isCategoricalEquivalence_whiskerRight`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- A categorical equivalence times a quasicategory is one. -/
theorem isCategoricalEquivalence_whiskerRight {X Y : SSet.{u}} (Z : SSet.{u}) [Quasicategory Z]
    [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y} (hf : IsCategoricalEquivalence_o f) :
    IsCategoricalEquivalence_o (f ▷ Z) := by
  have : Quasicategory (X ⊗ Z) := quasicategory_tensor
  have : Quasicategory (Y ⊗ Z) := quasicategory_tensor
  have : Quasicategory (Z ⊗ X) := quasicategory_tensor
  have : Quasicategory (Z ⊗ Y) := quasicategory_tensor
  rw [show f ▷ Z = (β_ X Z).hom ≫ Z ◁ f ≫ (β_ Z Y).hom by
    rw [BraidedCategory.braiding_naturality_right, SymmetricCategory.symmetry_assoc]]
  exact (isCategoricalEquivalence_of_isIso _).comp
    ((isCategoricalEquivalence_whiskerLeft Z hf).comp (isCategoricalEquivalence_of_isIso _))

end InfinityCat
