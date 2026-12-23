/-
The values of handlebodies from the data of the contraction.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.HandlebodyValues
import Canon.Kirby.KerlerLyubashenko.Proofs.IdClass
import Canon.Kirby.KerlerLyubashenko.Proofs.Soundness
import Canon.Kirby.KerlerLyubashenko.Proofs.TopFamilies

/-!
# Values from the data of the contraction

A family of legs on the coend, an absorbing element fixed by reversal, a turning family on the
identity functor and a functional splitting the element give diagrams of one class the same action
and make identity diagrams fix top states: each morphism of handlebodies has one value.

## Main results

* `Kirby.KL.valueRule_of_data`: the rule for values.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

attribute [local instance 1100] RightRigidCategory.rightDual

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- The data of the contraction give each morphism of handlebodies one value. -/
theorem valueRule_of_data (hj : IsRightDualCoend F j) (habs : IsAbsorbing j α)
    (hrev : IsReversalFixed j α) {φ : F ⟶ 𝟙_ C} (hφ : α ≫ φ = 𝟙 (𝟙_ C))
    (hh : ∀ X : C, (Xᘁ : C) ◁ h.app X ≫ j X =
      j X ≫ φ ≫ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C))
    (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C), h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) :
    ValueRule j α h where
  coend := hj
  sim e := sim_of_twoDeformation hj hrev habs hturn hφ hh e
  mate g _ hp hn i hi := ((mate_run_idDiagram g hp (by omega)).1 i hi).1
  fix g K := eqv_run_idDiagram hj habs hφ hh g (good_top hj g K) (n_top g K).ge
    fun _ hi => m_top g K hi

end Kirby.KL
