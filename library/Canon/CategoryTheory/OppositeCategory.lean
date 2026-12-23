import Mathlib.CategoryTheory.Category.Basic

/-!
# The opposite category, on the same objects

For a category `C`, the opposite category is presented as a second category structure on the
objects of `C`, with the morphisms reversed. `Sanity.lean` proves that it is isomorphic to
Mathlib's `Cᵒᵖ`, which lives on a copy of the type of objects.
-/

namespace CategoryTheory

universe v u

/-- The opposite category of a category `C`, as a category structure on the same objects: a
morphism from `A` to `B` is a morphism from `B` to `A` of `C`, the identity of `A` is that of `C`,
and the composite of `f : A ⟶ B` followed by `g : B ⟶ D` is the composite in `C` of
`g : D ⟶ B` followed by `f : B ⟶ A`.
Original citation: Poonen (2017), Rational points on varieties, p.12.
See more: Stacks Project, Tag 001L, Definition 4.3.1; Perrone, Notes on Category Theory,
arXiv:1912.10642; Lurie, Higher Topos Theory, arXiv:math/0608040, 1.2.1
See more: egno-tensor-categories p.18
See more: egno-tensor-categories p.39 -/
@[reducible]
def oppositeCategory (C : Type u) [Category.{v} C] : Category.{v} C where
  Hom A B := B ⟶ A
  id A := 𝟙 A
  comp f g := g ≫ f

end CategoryTheory
