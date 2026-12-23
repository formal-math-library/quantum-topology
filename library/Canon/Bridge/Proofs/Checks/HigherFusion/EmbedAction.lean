/-
The actions of a bimodule category and those of its ind-completion.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Bimodule
import Canon.Lemmas.CategoryTheory.IndDiagram.Embed
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.ActionMap

/-!
# Bimodule categories in their ind-completions

* `Checks.embedActionMap`: the functor that regards an object of a bimodule category as a diagram
  with one index commutes with both actions.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.IndDiagram

open scoped MonoidalLeftAction MonoidalRightAction

namespace Checks

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
variable {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable [BimoduleCategory A B M]

attribute [local instance] leftAction rightAction bimoduleCategory

variable (A B M) in
/-- The objects of a bimodule category, as diagrams with one index, are acted on as before. -/
def embedActionMap : Canon.ActionMap (embed (M := A)) (embed (M := B))
    (fun (a : A) (m : M) (b : B) => BimoduleCategory.middleAssocIso a m b)
    (fun (X : IndDiagram A) (Z : IndDiagram M) (Y : IndDiagram B) =>
      BimoduleCategory.middleAssocIso X Z Y) (embed (M := M)) where
  left a m := (((compEmbedIso (MonoidalLeftAction.curriedAction A M)).app a).app m).symm
  left_naturality f _ _ g := hom_ext fun _ => congrArg Point.mk
    (show (f ⊵ₗ _ ≫ _ ⊴ₗ g) ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊙ₗₘ g) by
      rw [Category.comp_id, Category.id_comp, MonoidalLeftAction.actionHom_def])
  left_assoc a a' m := hom_ext fun _ => congrArg Point.mk
    (show 𝟙 (a ⊗ a') ⊵ₗ m ≫ 𝟙 _ ≫ (αₗ a a' m).hom = (αₗ a a' m).hom ≫ a ⊴ₗ 𝟙 (a' ⊙ₗ m) ≫ 𝟙 _ by
      simp)
  left_unit m := hom_ext fun _ => congrArg Point.mk
    (show 𝟙 (𝟙_ A) ⊵ₗ m ≫ 𝟙 _ ≫ (λₗ[A] m).hom = (λₗ[A] m).hom by simp)
  right m b := (((compEmbedIso (MonoidalRightAction.curriedAction B M).flip).app m).app b).symm
  right_naturality g _ _ f := hom_ext fun _ => congrArg Point.mk
    (show (g ⊵ᵣ _ ≫ _ ⊴ᵣ f) ≫ 𝟙 _ = 𝟙 _ ≫ (g ⊙ᵣₘ f) by
      rw [Category.comp_id, Category.id_comp, MonoidalRightAction.actionHom_def])
  right_assoc m b b' := hom_ext fun _ => congrArg Point.mk
    (show m ⊴ᵣ 𝟙 (b ⊗ b') ≫ 𝟙 _ ≫ (αᵣ m b b').hom = (αᵣ m b b').hom ≫ 𝟙 (m ⊙ᵣ b) ⊵ᵣ b' ≫ 𝟙 _ by
      simp)
  right_unit m := hom_ext fun _ => congrArg Point.mk
    (show m ⊴ᵣ 𝟙 (𝟙_ B) ≫ 𝟙 _ ≫ (ρᵣ[B] m).hom = (ρᵣ[B] m).hom by simp)
  middle a m b := hom_ext fun _ => congrArg Point.mk
    (show 𝟙 (a ⊙ₗ m) ⊵ᵣ b ≫ 𝟙 _ ≫ (BimoduleCategory.middleAssocIso a m b).hom =
      (BimoduleCategory.middleAssocIso a m b).hom ≫ a ⊴ₗ 𝟙 (m ⊙ᵣ b) ≫ 𝟙 _ by simp)

end Checks
