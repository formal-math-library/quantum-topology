import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Whiskering with equivalences

Whiskering on the left with a 1-cell that has an inverse up to isomorphism is bijective on 2-cells.
-/

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Whiskering with a retraction is injective. -/
theorem injective_whiskerLeft_of_iso (ε : g ≫ f ≅ 𝟙 b) (h h' : b ⟶ c) :
    Function.Injective fun m : h ⟶ h' => f ◁ m := fun x y e => by
  have h₁ : (g ≫ f) ◁ x = (g ≫ f) ◁ y := by
    rw [comp_whiskerLeft, comp_whiskerLeft, show f ◁ x = f ◁ y from e]
  have h₂ : 𝟙 b ◁ x = 𝟙 b ◁ y := by
    rw [← cancel_epi (ε.hom ▷ h), ← whisker_exchange, ← whisker_exchange, h₁]
  rwa [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono] at h₂

/-- **Whiskering with an equivalence is bijective.** -/
theorem bijective_whiskerLeft_of_iso (η : f ≫ g ≅ 𝟙 a) (ε : g ≫ f ≅ 𝟙 b) (h h' : b ⟶ c) :
    Function.Bijective fun m : h ⟶ h' => f ◁ m := by
  refine ⟨injective_whiskerLeft_of_iso ε h h', fun y => ?_⟩
  let z := (α_ g f h).hom ≫ g ◁ y ≫ (α_ g f h').inv
  let x : h ⟶ h' := (λ_ h).inv ≫ ε.inv ▷ h ≫ z ≫ ε.hom ▷ h' ≫ (λ_ h').hom
  have hx : (g ≫ f) ◁ x = z := by
    rw [← cancel_mono (ε.hom ▷ h'), whisker_exchange, id_whiskerLeft]
    simp [x]
  refine ⟨x, injective_whiskerLeft_of_iso η (f ≫ h) (f ≫ h') ?_⟩
  rw [comp_whiskerLeft] at hx
  simpa [z] using hx

end CategoryTheory.Bicategory
