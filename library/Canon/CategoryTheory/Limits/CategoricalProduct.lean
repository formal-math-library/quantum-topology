import Mathlib.CategoryTheory.Category.Basic

/-!
# Products of two objects of a category

`CategoryTheory.CategoricalProduct A B` is a product of the objects `A` and `B` of a category: an
object with two projections, through which every pair of morphisms to `A` and to `B` factors in
exactly one way.

Mathlib states the same universal property through limit cones (`Limits.BinaryFan`,
`Limits.IsLimit`); the tests of this file compare the two, and there the factoring morphism
`⟨f, g⟩` is `CategoryTheory.CategoricalProduct.lift`.
-/

universe v u

namespace CategoryTheory

/-- A product of two objects `A` and `B` of a category: an object `pt` with two projections
`fst : pt ⟶ A` and `snd : pt ⟶ B` such that, for every object `T` and all morphisms `f : T ⟶ A`
and `g : T ⟶ B`, exactly one morphism `h : T ⟶ pt` satisfies `h ≫ fst = f` and `h ≫ snd = g`.

See more: standard textbooks -/
structure CategoricalProduct {C : Type u} [Category.{v} C] (A B : C) where
  /-- The object `A × B`. -/
  pt : C
  /-- The projection to the first factor. -/
  fst : pt ⟶ A
  /-- The projection to the second factor. -/
  snd : pt ⟶ B
  /-- Every pair of morphisms to the two factors comes from exactly one morphism to `pt`. -/
  existsUnique_lift : ∀ {T : C} (f : T ⟶ A) (g : T ⟶ B),
    ∃! h : T ⟶ pt, h ≫ fst = f ∧ h ≫ snd = g

end CategoryTheory
