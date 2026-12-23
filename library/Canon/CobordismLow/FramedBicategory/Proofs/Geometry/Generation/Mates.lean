import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Values of a pseudofunctor

The 2-morphisms in the image of a pseudofunctor are closed under composition and whiskering.

## Main definitions

* `CobordismLow.Generation.IsValue F x`: a 2-morphism between images which is an image.

## Main results

* `CobordismLow.Generation.IsValue.comp`, `CobordismLow.Generation.IsValue.whiskerLeft`,
  `CobordismLow.Generation.IsValue.whiskerRight`.
-/

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CobordismLow.Generation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : Pseudofunctor B C)

/-- A 2-morphism between images of 1-morphisms which is the image of a 2-morphism. -/
def IsValue {a b : B} {f g : a ⟶ b} (x : F.map f ⟶ F.map g) : Prop :=
  ∃ y : f ⟶ g, F.map₂ y = x

variable {F}

/-- An identity is a value. -/
theorem isValue_id {a b : B} (f : a ⟶ b) : IsValue F (𝟙 (F.map f)) :=
  ⟨𝟙 f, F.map₂_id f⟩

/-- Composites of values are values. -/
theorem IsValue.comp {a b : B} {f g h : a ⟶ b} {x : F.map f ⟶ F.map g} {x' : F.map g ⟶ F.map h}
    (hx : IsValue F x) (hx' : IsValue F x') : IsValue F (x ≫ x') := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨y', rfl⟩ := hx'
  exact ⟨y ≫ y', F.map₂_comp y y'⟩

/-- Values whiskered on the left are values. -/
theorem IsValue.whiskerLeft {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} {x : F.map g ⟶ F.map g'}
    (hx : IsValue F x) :
    IsValue F ((F.mapComp f g).hom ≫ F.map f ◁ x ≫ (F.mapComp f g').inv) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨f ◁ y, F.map₂_whisker_left f y⟩

/-- Values whiskered on the right are values. -/
theorem IsValue.whiskerRight {a b c : B} {f f' : a ⟶ b} (g : b ⟶ c) {x : F.map f ⟶ F.map f'}
    (hx : IsValue F x) :
    IsValue F ((F.mapComp f g).hom ≫ x ▷ F.map g ≫ (F.mapComp f' g).inv) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y ▷ g, F.map₂_whisker_right y g⟩

end CobordismLow.Generation
