/-
Locally semisimple linear 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear

/-!
# Locally semisimple linear 2-categories

A linear 2-category is locally semisimple if and only if its categories of 1-morphisms are
semisimple: their biproducts and the additivity of composition come for free.
-/

namespace CategoryTheory.Bicategory

/-- **Locally semisimple linear 2-categories.** A linear 2-category is locally semisimple if and
only if each of its categories of 1-morphisms is a semisimple category. -/
theorem isLocallySemisimple_iff_forall_hom (k : Type*) [CommRing k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [h : BicategoryLinear k B] :
    IsLocallySemisimple B ↔ ∀ a b : B, IsSemisimpleCategory (a ⟶ b) := by
  refine ⟨fun _ => IsLocallySemisimple.isSemisimpleCategory, fun hB => ?_⟩
  have : IsLocallyAdditive B :=
    ⟨fun a b => (hB a b).toHasFiniteBiproducts, h.whiskerLeft_add, h.add_whiskerRight⟩
  exact ⟨hB⟩

end CategoryTheory.Bicategory
