import Canon.CategoryTheory.FiberedCategory.CartesianMorphism
import Mathlib.CategoryTheory.EqToHom

/-!
# Fibered categories

A category `F` over `C`, that is a functor `p : F ⥤ C`, is a fibered category when every arrow
of `C` into the image of an object of `F` is the image of a cartesian arrow into that object.
The tests prove that this is Mathlib's `Functor.IsFibered`.
-/

namespace CategoryTheory.Functor

variable {C F : Type*} [Category C] [Category F]

/-- The category `F` over `C`, with structure functor `p : F ⥤ C`, is a *fibered category* over
`C` when for every object `η` of `F` and every arrow `f : U ⟶ p(η)` of `C` there are an object
`ξ` of `F` over `U` and an arrow `φ : ξ ⟶ η` of `F` that is cartesian for `p` and has `p(φ) = f`.

The target `V` of `f` is taken to be `p(η)` itself, and `p(φ) = f` is read along the equality
`p(ξ) = U`.

See more: schommer-pries-thesis-2d-extended-tqft p.294 -/
def IsFiberedCategory (p : F ⥤ C) : Prop :=
  ∀ (η : F) ⦃U : C⦄ (f : U ⟶ p.obj η), ∃ (ξ : F) (φ : ξ ⟶ η) (hξ : p.obj ξ = U),
    p.IsCartesianMorphism φ ∧ p.map φ = eqToHom hξ ≫ f

end CategoryTheory.Functor
