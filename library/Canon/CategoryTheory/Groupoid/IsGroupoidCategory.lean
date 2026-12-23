import Mathlib.CategoryTheory.Category.Basic

/-!
# Groupoids as a property of categories

A category is a groupoid when each of its morphisms has a two-sided inverse. Mathlib carries the
same property as the class `CategoryTheory.IsGroupoid` (stated through `IsIso`) and as the
structure `CategoryTheory.Groupoid` (with a chosen inverse); the tests identify the three.
-/

universe v u

namespace CategoryTheory

/-- A category `C` is a groupoid when every morphism `f : A ⟶ B` is an isomorphism: some
`g : B ⟶ A` satisfies `f ≫ g = 𝟙 A` and `g ≫ f = 𝟙 B`.

See more: egno-tensor-categories p.99
See more: freed-hopkins-reflection-positivity-invertible-phases p.33 -/
def IsGroupoidCategory (C : Type u) [Category.{v} C] : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 B

end CategoryTheory
