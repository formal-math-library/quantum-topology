import Canon.Other.Proofs.QuantumInvariant.Evaluation
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Colours with a mark

The category of objects with a mark in `Bool`, with the morphisms of the objects, is a monoidal
category with right duals. A graph coloured in it can give one of its arcs a colour of its own,
while keeping the morphisms of its coupons.

## Main definitions

* `Canon.MarkedColour`, `Canon.MarkedColour.liftHom`

## Main results

* `Canon.MarkedColour.val_endsObject`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w

variable (C : Type u) [Category.{v} C]

/-- The object under a mark, as a map. The instances of `MarkedColour` are filed under this
name, so that they do not reach other induced categories on `C × Bool`. -/
def markedForget : C × Bool → C := Prod.fst

/-- An object with a mark. -/
abbrev MarkedColour : Type u := InducedCategory C (markedForget C)

namespace MarkedColour

variable {C}

/-- The object with the given mark. -/
def mk (X : C) (b : Bool) : MarkedColour C := (X, b)

/-- The object under a mark. -/
def val (X : MarkedColour C) : C := X.1

variable [MonoidalCategory C]

instance : MonoidalCategoryStruct (MarkedColour C) where
  tensorObj X Y := mk (X.val ⊗ Y.val) false
  whiskerLeft X _ _ f := InducedCategory.homMk (X.val ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ Y.val)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := mk (𝟙_ C) false
  associator X Y Z := InducedCategory.isoMk (α_ X.val Y.val Z.val)
  leftUnitor X := InducedCategory.isoMk (λ_ X.val)
  rightUnitor X := InducedCategory.isoMk (ρ_ X.val)

/-- Forgetting the marks keeps the products. -/
def inducingData :
    Monoidal.InducingFunctorData
      (inducedFunctor (markedForget C) : MarkedColour C ⥤ C) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X _ _ f := by
    show X.1 ◁ f.hom = 𝟙 _ ≫ X.1 ◁ f.hom ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
  whiskerRight_eq f Y := by
    show f.hom ▷ Y.1 = 𝟙 _ ≫ f.hom ▷ Y.1 ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
  tensorHom_eq f g := by
    show (f.hom ⊗ₘ g.hom) = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
  associator_eq X Y Z := by
    show (α_ X.1 Y.1 Z.1).hom =
      (𝟙 ((X.1 ⊗ Y.1) ⊗ Z.1) ≫ (𝟙 (X.1 ⊗ Y.1) ⊗ₘ 𝟙 Z.1)) ≫ (α_ X.1 Y.1 Z.1).hom ≫
        (𝟙 X.1 ⊗ₘ 𝟙 (Y.1 ⊗ Z.1)) ≫ 𝟙 (X.1 ⊗ Y.1 ⊗ Z.1)
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  leftUnitor_eq X := by
    show (λ_ X.1).hom = (𝟙 (𝟙_ C ⊗ X.1) ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X.1)) ≫ (λ_ X.1).hom
    simp only [id_tensorHom_id, Category.id_comp]
  rightUnitor_eq X := by
    show (ρ_ X.1).hom = (𝟙 (X.1 ⊗ 𝟙_ C) ≫ (𝟙 X.1 ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ X.1).hom
    simp only [id_tensorHom_id, Category.id_comp]

instance : MonoidalCategory (MarkedColour C) :=
  Monoidal.induced _ inducingData

variable [RightRigidCategory C]

instance (X : MarkedColour C) : HasRightDual X where
  rightDual := mk (X.val)ᘁ false
  exact :=
    { coevaluation' := InducedCategory.homMk (η_ X.val (X.val)ᘁ)
      evaluation' := InducedCategory.homMk (ε_ X.val (X.val)ᘁ)
      coevaluation_evaluation' := InducedCategory.hom_ext (ExactPairing.coevaluation_evaluation X.val (X.val)ᘁ)
      evaluation_coevaluation' :=
        InducedCategory.hom_ext (ExactPairing.evaluation_coevaluation X.val (X.val)ᘁ) }

instance : RightRigidCategory (MarkedColour C) where

/-- The object of an end without its mark. -/
lemma val_endObject {κ : Type w} (σ : κ → MarkedColour C) :
    ∀ a : TangleEnd κ, (endObject σ a).val = endObject (val ∘ σ) a
  | (_, true) => rfl
  | (_, false) => rfl

/-- The object of a line without its marks. -/
lemma val_endsObject {κ : Type w} (σ : κ → MarkedColour C) :
    ∀ s : List (TangleEnd κ), (endsObject σ s).val = endsObject (val ∘ σ) s
  | [] => rfl
  | a :: s => congrArg₂ (· ⊗ ·) (val_endObject σ a) (val_endsObject σ s)

/-- The morphism of a coupon between lines of marked colours. -/
def liftHom {κ : Type w} (σ : κ → MarkedColour C) {s t : List (TangleEnd κ)}
    (g : endsObject (val ∘ σ) s ⟶ endsObject (val ∘ σ) t) :
    endsObject σ s ⟶ endsObject σ t :=
  InducedCategory.homMk
    (eqToHom (val_endsObject σ s) ≫ g ≫ eqToHom (val_endsObject σ t).symm)

/-- The morphism of a coupon between lines of marked colours, without the marks. -/
def forgetHom {κ : Type w} (σ : κ → MarkedColour C) {s t : List (TangleEnd κ)}
    (g : endsObject σ s ⟶ endsObject σ t) :
    endsObject (val ∘ σ) s ⟶ endsObject (val ∘ σ) t :=
  eqToHom (val_endsObject σ s).symm ≫ g.hom ≫ eqToHom (val_endsObject σ t)

@[simp]
lemma forgetHom_liftHom {κ : Type w} (σ : κ → MarkedColour C) {s t : List (TangleEnd κ)}
    (g : endsObject (val ∘ σ) s ⟶ endsObject (val ∘ σ) t) :
    forgetHom σ (liftHom σ g) = g := by
  show eqToHom _ ≫ (eqToHom (val_endsObject σ s) ≫ g ≫ eqToHom _) ≫ eqToHom _ = g
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [eqToHom_trans]
  exact Category.comp_id g

end MarkedColour

end Canon

end
