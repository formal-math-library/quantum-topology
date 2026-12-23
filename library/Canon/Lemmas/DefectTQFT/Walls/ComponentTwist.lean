/-
The twist of the centre of a component.
-/
import Canon.Lemmas.DefectTQFT.Walls.PivotalTwistTransfer
import Canon.Lemmas.TensorCat.ComponentCenter
import Canon.Lemmas.TensorCat.ComponentPivotalModels

/-!
# The twist of the centre of a component

* `DefectTQFT.Walls.componentCenter_map_pivotalTwist`: with the duals and the pivotal
  isomorphisms of the category, the restriction to a component carries the twist of the centre
  to the twist of the centre of the component.
-/

noncomputable section

namespace DefectTQFT.Walls

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TensorCat.DrinfeldCenter (forget halfBraiding)
open TensorCat.ComponentPivotalModels (componentPivotal)

universe v u

attribute [local instance] componentRigidCategory componentPivotal

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [RigidCategory M] [PivotalCategoryB M]
  {U : M} (R : Retract U (𝟙_ M))

/-- The restriction to a component carries twists to twists. -/
theorem componentCenter_map_pivotalTwist (Y : DrinfeldCenter M) :
    (componentCenter R).map
        ((pivotalTwist (DrinfeldCenter M) pivotalIso pivotalIso_naturality).hom.app Y) =
      (pivotalTwist (DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
        pivotalIso pivotalIso_naturality).hom.app ((componentCenter R).obj Y) := by
  apply DrinfeldCenter.hom_ext
  refine eq_pivotalTwist_of_evaluation _ _ ?_
  apply ObjectProperty.hom_ext
  let P := (forget M).obj Y
  let t : P ⟶ P :=
    (forget M).map ((pivotalTwist (DrinfeldCenter M) pivotalIso pivotalIso_naturality).hom.app Y)
  let i := ComponentCenter.incl R P
  let q := ComponentCenter.proj R P
  let Q : M := (P ⊗ U)ᘁ
  change (t ▷ U) ▷ Q ≫ (i ▷ Q ≫ (halfBraiding Y Q).hom ≫ Q ◁ q) ≫ ε_ (P ⊗ U) Q ≫ R.r =
    (pivotalIso (P ⊗ U)).hom ▷ Q ≫ ε_ Q (Qᘁ : M) ≫ R.r
  have hmain : (t ▷ U) ▷ Q ≫ (i ▷ Q ≫ (halfBraiding Y Q).hom ≫ Q ◁ q) ≫ ε_ (P ⊗ U) Q =
      (pivotalIso (P ⊗ U)).hom ▷ Q ≫ ε_ Q (Qᘁ : M) := by
    have hψ : i ≫ (pivotalIso P).hom ≫ rightAdjointMate (rightAdjointMate q) =
        (pivotalIso (P ⊗ U)).hom := by
      rw [← pivotalIso_naturality q, ← Category.assoc, ComponentCenter.incl_proj, Category.id_comp]
    have ht : (t ▷ U) ≫ i = i ≫ t := ComponentCenter.incl_naturality R t
    calc
      _ = ((t ▷ U) ≫ i) ▷ Q ≫ (halfBraiding Y Q).hom ≫ Q ◁ q ≫ ε_ (P ⊗ U) Q := by
        simp only [comp_whiskerRight, Category.assoc]
      _ = i ▷ Q ≫ t ▷ Q ≫ (P ◁ rightAdjointMate q ≫ (halfBraiding Y (Pᘁ : M)).hom) ≫
            ε_ P (Pᘁ : M) := by
        rw [ht, comp_whiskerRight, Category.assoc, ← rightAdjointMate_comp_evaluation,
          DrinfeldCenter.halfBraiding_naturality, Category.assoc]
      _ = i ▷ Q ≫ P ◁ rightAdjointMate q ≫ (t ▷ (Pᘁ : M) ≫ (halfBraiding Y (Pᘁ : M)).hom ≫
            ε_ P (Pᘁ : M)) := by
        rw [Category.assoc, whisker_exchange_assoc]
      _ = i ▷ Q ≫ P ◁ rightAdjointMate q ≫ (pivotalIso P).hom ▷ (Pᘁ : M) ≫
            ε_ (Pᘁ : M) ((Pᘁ : M)ᘁ : M) := by
        rw [forget_pivotalTwist_evaluation Y]
      _ = (i ≫ (pivotalIso P).hom) ▷ Q ≫ ((Pᘁ : M)ᘁ : M) ◁ rightAdjointMate q ≫
            ε_ (Pᘁ : M) ((Pᘁ : M)ᘁ : M) := by
        rw [whisker_exchange_assoc, comp_whiskerRight, Category.assoc]
      _ = _ := by
        rw [← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc, Category.assoc, hψ]
  simpa only [Category.assoc] using congrArg (· ≫ R.r) hmain

end DefectTQFT.Walls

end
