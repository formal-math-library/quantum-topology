/-
Families of morphisms to the double duals that are natural at generators.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.TensorCat.BraidingTranspose

/-!
# Morphisms to the double dual

Let `p X : X ⟶ ᘁᘁX` be a family of morphisms in a monoidal category with left duals that is
compatible with tensor products, as a pivotal structure is.  The morphisms at which it is natural
are closed under whiskering, and they contain the braidings of a braided category.

## Main results

* `CategoryTheory.DoubleDual.naturality_whiskerLeft`,
  `CategoryTheory.DoubleDual.naturality_whiskerRight`: whiskering.
* `CategoryTheory.DoubleDual.naturality_braiding`: braidings.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.DoubleDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The comparison of the tensor product of the double duals with the double dual of the tensor
product. -/
def comparison (X Y : C) : (ᘁ(ᘁX) : C) ⊗ (ᘁ(ᘁY) : C) ⟶ ᘁ(ᘁ(X ⊗ Y)) :=
  (leftDualTensorIso (ᘁY) (ᘁX)).inv ≫ leftAdjointMate (leftDualTensorIso X Y).hom

/-- The comparison is natural in the second factor. -/
theorem whiskerLeft_comparison (Z : C) {X Y : C} (f : X ⟶ Y) :
    (ᘁ(ᘁZ) : C) ◁ (ᘁ(ᘁf)) ≫ comparison Z Y = comparison Z X ≫ ᘁ(ᘁ(Z ◁ f)) := by
  have h₁ := leftDualTensorIso_hom_natural_left (ᘁf) (ᘁZ : C)
  have h₂ := congrArg leftAdjointMate (leftDualTensorIso_hom_natural_right Z f)
  rw [comp_leftAdjointMate, comp_leftAdjointMate] at h₂
  rw [comparison, comparison, Category.assoc, ← h₂, Iso.eq_inv_comp, ← Category.assoc, h₁,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- The comparison is natural in the first factor. -/
theorem whiskerRight_comparison {X Y : C} (f : X ⟶ Y) (Z : C) :
    (ᘁ(ᘁf)) ▷ (ᘁ(ᘁZ) : C) ≫ comparison Y Z = comparison X Z ≫ ᘁ(ᘁ(f ▷ Z)) := by
  have h₁ := leftDualTensorIso_hom_natural_right (ᘁZ : C) (ᘁf)
  have h₂ := congrArg leftAdjointMate (leftDualTensorIso_hom_natural_left f Z)
  rw [comp_leftAdjointMate, comp_leftAdjointMate] at h₂
  rw [comparison, comparison, Category.assoc, ← h₂, Iso.eq_inv_comp, ← Category.assoc, h₁,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- The comparison is compatible with braidings. -/
theorem braiding_comparison [BraidedCategory C] (X Y : C) :
    (β_ (ᘁ(ᘁX) : C) (ᘁ(ᘁY))).hom ≫ comparison Y X = comparison X Y ≫ ᘁ(ᘁ(β_ X Y).hom) := by
  have h₁ := TensorCat.leftDualTensorIso_inv_comp_leftAdjointMate_braiding (ᘁX : C) (ᘁY : C)
  have h₂ := TensorCat.leftDualTensorIso_inv_comp_leftAdjointMate_braiding X Y
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv] at h₂
  have h₃ := congrArg leftAdjointMate h₂
  rw [comp_leftAdjointMate, comp_leftAdjointMate] at h₃
  rw [comparison, comparison, Category.assoc, h₃, ← Category.assoc, ← h₁, Category.assoc]

variable {p : ∀ X : C, X ⟶ ᘁ(ᘁX)}
  (hp : ∀ X Y : C, p (X ⊗ Y) = (p X ⊗ₘ p Y) ≫ comparison X Y)

include hp

/-- A family compatible with tensor products that is natural at `f` is natural at `Z ◁ f`. -/
theorem naturality_whiskerLeft (Z : C) {X Y : C} {f : X ⟶ Y} (hf : f ≫ p Y = p X ≫ ᘁ(ᘁf)) :
    Z ◁ f ≫ p (Z ⊗ Y) = p (Z ⊗ X) ≫ ᘁ(ᘁ(Z ◁ f)) := by
  rw [hp, hp, Category.assoc, ← whiskerLeft_comparison, tensorHom_def', tensorHom_def',
    ← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hf]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

/-- A family compatible with tensor products that is natural at `f` is natural at `f ▷ Z`. -/
theorem naturality_whiskerRight {X Y : C} {f : X ⟶ Y} (hf : f ≫ p Y = p X ≫ ᘁ(ᘁf)) (Z : C) :
    f ▷ Z ≫ p (Y ⊗ Z) = p (X ⊗ Z) ≫ ᘁ(ᘁ(f ▷ Z)) := by
  rw [hp, hp, Category.assoc, ← whiskerRight_comparison, tensorHom_def, tensorHom_def,
    ← Category.assoc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hf]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, whisker_exchange_assoc]

/-- A family compatible with tensor products is natural at braidings. -/
theorem naturality_braiding [BraidedCategory C] (X Y : C) :
    (β_ X Y).hom ≫ p (Y ⊗ X) = p (X ⊗ Y) ≫ ᘁ(ᘁ(β_ X Y).hom) := by
  rw [hp, hp, Category.assoc, ← braiding_comparison, BraidedCategory.braiding_naturality_assoc]

end CategoryTheory.DoubleDual
