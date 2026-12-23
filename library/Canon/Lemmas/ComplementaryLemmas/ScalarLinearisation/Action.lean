/-
The endomorphisms of the unit object of a monoidal category act on all objects.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The action of the endomorphisms of the unit

An endomorphism `s` of the unit object of a monoidal category acts on every object `X`, by
`X ≅ 𝟙 ⊗ X ⟶ 𝟙 ⊗ X ≅ X`. This is natural in `X`, and it is `s` itself on the unit object
(`unitAct_naturality`, `unitAct_unit`). On a product the action is the action on the first factor
(`unitAct_tensor`), and in a braided category it is also the action on the second factor
(`unitAct_tensor'`).
-/

universe v u

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.ScalarLinearisation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of an endomorphism of the unit object on an object. -/
def unitAct (s : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom

/-- The action is natural. -/
theorem unitAct_naturality (s : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    unitAct s X ≫ f = f ≫ unitAct s Y := by
  rw [unitAct, unitAct, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- On the unit object the action is composition. -/
theorem unitAct_unit (s : 𝟙_ C ⟶ 𝟙_ C) : unitAct s (𝟙_ C) = s := by
  rw [unitAct, unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- On a product the action is the action on the first factor. -/
theorem unitAct_tensor (s : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) : unitAct s (X ⊗ Y) = unitAct s X ▷ Y := by
  simp [unitAct]

/-- In a braided category, on a product the action is the action on the second factor. -/
theorem unitAct_tensor' [BraidedCategory C] (s : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    unitAct s (X ⊗ Y) = X ◁ unitAct s Y := by
  rw [← cancel_mono (β_ X Y).hom, unitAct_naturality, unitAct_tensor,
    BraidedCategory.braiding_naturality_right]

end ComplementaryLemmas.ScalarLinearisation
