/-
Unitary morphisms and exact pairings in dagger monoidal categories.
-/
import Canon.CategoryTheory.Dagger.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Unitary morphisms in dagger monoidal categories

Unitary morphisms can be composed, inverted and tensored.  The adjoints of the unit and the counit
of an exact pairing pair the two objects in the other order.

## Main definitions

* `CategoryTheory.ExactPairing.dagger`: the adjoint of an exact pairing.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

namespace IsUnitary

variable {X Y Z : C}

/-- Identities are unitary. -/
theorem id (X : C) : IsUnitary (𝟙 X) := ⟨by simp, by simp⟩

/-- A composite of unitary morphisms is unitary. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsUnitary f) (hg : IsUnitary g) :
    IsUnitary (f ≫ g) where
  hom_dagger_id := by
    rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc g, hg.hom_dagger_id,
      Category.id_comp, hf.hom_dagger_id]
  dagger_hom_id := by
    rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc _ f, hf.dagger_hom_id,
      Category.id_comp, hg.dagger_hom_id]

/-- The adjoint of a unitary isomorphism is its inverse. -/
theorem dagger_hom {e : X ≅ Y} (h : IsUnitary e.hom) : e.hom† = e.inv := by
  rw [← Category.comp_id (e.hom†), ← e.hom_inv_id, ← Category.assoc, h.dagger_hom_id,
    Category.id_comp]

/-- The adjoint of the inverse of a unitary isomorphism is the isomorphism. -/
theorem dagger_inv {e : X ≅ Y} (h : IsUnitary e.hom) : e.inv† = e.hom := by
  rw [← h.dagger_hom, DaggerCategory.dagger_dagger]

/-- The inverse of a unitary isomorphism is unitary. -/
theorem inv {e : X ≅ Y} (h : IsUnitary e.hom) : IsUnitary e.inv :=
  ⟨by rw [h.dagger_inv, e.inv_hom_id], by rw [h.dagger_inv, e.hom_inv_id]⟩

/-- An isomorphism whose adjoint is inverse to it on one side is unitary. -/
theorem of_hom_dagger_id {e : X ≅ Y} (h : e.hom ≫ e.hom† = 𝟙 X) : IsUnitary e.hom := by
  have h' : e.hom† = e.inv := by rw [← e.inv_hom_id_assoc e.hom†, h, Category.comp_id]
  exact ⟨h, by rw [h', e.inv_hom_id]⟩

end IsUnitary

variable [MonoidalCategory C] [IsDaggerMonoidal C]

namespace IsDaggerMonoidal

/-- The adjoint of a left whiskering is the left whiskering of the adjoint. -/
theorem dagger_whiskerLeft (Z : C) {X Y : C} (f : X ⟶ Y) : (Z ◁ f)† = Z ◁ f† := by
  rw [← id_tensorHom, dagger_tensorHom, DaggerCategory.dagger_id, id_tensorHom]

/-- The adjoint of a right whiskering is the right whiskering of the adjoint. -/
theorem dagger_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) : (f ▷ Z)† = f† ▷ Z := by
  rw [← tensorHom_id, dagger_tensorHom, DaggerCategory.dagger_id, tensorHom_id]

end IsDaggerMonoidal

open IsDaggerMonoidal

namespace IsUnitary

/-- The tensor product of unitary morphisms is unitary. -/
theorem tensorHom {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (hf : IsUnitary f) (hg : IsUnitary g) :
    IsUnitary (f ⊗ₘ g) := by
  constructor
  · rw [dagger_tensorHom, tensorHom_comp_tensorHom, hf.hom_dagger_id, hg.hom_dagger_id,
      id_tensorHom_id]
  · rw [dagger_tensorHom, tensorHom_comp_tensorHom, hf.dagger_hom_id, hg.dagger_hom_id,
      id_tensorHom_id]

/-- A left whiskering of a unitary morphism is unitary. -/
theorem whiskerLeft (Z : C) {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : IsUnitary (Z ◁ f) := by
  rw [← id_tensorHom]
  exact (IsUnitary.id Z).tensorHom hf

end IsUnitary

/-- The adjoints of the unit and the counit of an exact pairing pair the two objects in the other
order. -/
@[instance_reducible]
def ExactPairing.dagger (X Y : C) [ExactPairing X Y] : ExactPairing Y X where
  coevaluation' := (ε_ X Y)†
  evaluation' := (η_ X Y)†
  coevaluation_evaluation' := by
    have h := congrArg (·†) (ExactPairing.evaluation_coevaluation X Y)
    simp only [DaggerCategory.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight,
      (isUnitary_associator X Y X).dagger_hom, (isUnitary_leftUnitor X).dagger_hom,
      (isUnitary_rightUnitor X).dagger_inv, Category.assoc] at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg (·†) (ExactPairing.coevaluation_evaluation X Y)
    simp only [DaggerCategory.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight,
      (isUnitary_associator Y X Y).dagger_inv, (isUnitary_leftUnitor Y).dagger_inv,
      (isUnitary_rightUnitor Y).dagger_hom, Category.assoc] at h
    exact h

end CategoryTheory
