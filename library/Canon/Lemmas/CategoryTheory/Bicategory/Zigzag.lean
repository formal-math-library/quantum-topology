/-
The zigzags of a bicategory with their associators.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The zigzags of a unit and a counit

* `CategoryTheory.Bicategory.leftZigzag_eq`, `CategoryTheory.Bicategory.rightZigzag_eq`: the two
  zigzags, with the associators written out.
-/

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
  (ε : g ≫ f ⟶ 𝟙 b)

/-- The first zigzag is `f ⟶ (f ≫ g) ≫ f ⟶ f ≫ g ≫ f ⟶ f`. -/
theorem leftZigzag_eq : leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
  simp [bicategoricalComp]

/-- The second zigzag is `g ⟶ g ≫ f ≫ g ⟶ (g ≫ f) ≫ g ⟶ g`. -/
theorem rightZigzag_eq : rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
  simp [bicategoricalComp]

end CategoryTheory.Bicategory
