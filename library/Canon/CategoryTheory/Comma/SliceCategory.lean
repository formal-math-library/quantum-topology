import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The slice category

The slice category `C/X` of a category `C` over an object `X`, as a name for Mathlib's
`CategoryTheory.Over X`.
-/

namespace CategoryTheory

universe v u

/-- The slice category `C/X`, the category of objects of `C` over `X`. An object is a pair
`(U, φ)` of an object `U` of `C` and a morphism `φ : U ⟶ X`; a morphism from `(U, φ)` to
`(U', φ')` is a morphism `f : U ⟶ U'` of `C` with `f ≫ φ' = φ`; composition and identities are
those of `C`. This is Mathlib's `CategoryTheory.Over X`. A product of `(U₁, φ₁)` and `(U₂, φ₂)` in
this category is a fibre product `U₁ ×_X U₂`.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.38.
See more: Stacks Project, Tag 001G; Loregian, Coend calculus, arXiv:1501.02503, Definition A.2.13 -/
abbrev SliceCategory {C : Type u} [Category.{v} C] (X : C) : Type max u v :=
  Over X

end CategoryTheory
