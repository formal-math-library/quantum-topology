import Mathlib.CategoryTheory.Opposites

/-!
# Contravariant functors

A contravariant functor from `C` to `D` reverses arrows: it sends `f : A ⟶ B` to a morphism from
the image of `B` to the image of `A`. Mathlib has no separate notion; it uses functors out of the
opposite category, and `CategoryTheory.ContravariantFunctor C D` is a name for these.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

/-- A contravariant functor from `C` to `D` is a functor from the opposite category `Cᵒᵖ` to `D`.
Such an `F` sends an object `A` of `C` to `F.obj (op A)` and a morphism `f : A ⟶ B` of `C` to
`F.map f.op : F.obj (op B) ⟶ F.obj (op A)`.

See more: standard textbooks -/
abbrev ContravariantFunctor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Type (max v₁ v₂ u₁ u₂) :=
  Cᵒᵖ ⥤ D

end CategoryTheory
