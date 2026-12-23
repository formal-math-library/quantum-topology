import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Pullbacks of objects in a category over a base

For a category `F` over `C`, that is a functor `p : F ⥤ C`, an object `ξ` of `F` is a pullback of
an object `η` of `F` to an object `U` of `C` when some cartesian arrow `ξ ⟶ η` of `F` lies over
an arrow `U ⟶ p(η)` of `C`.
-/

namespace CategoryTheory.Functor

variable {C F : Type*} [Category C] [Category F]

/-- For a category `F` over `C` with structure functor `p : F ⥤ C`, the object `ξ` of `F` is a
*pullback of `η` to `U`* when there are an arrow `f : U ⟶ p(η)` of `C` and an arrow `φ : ξ ⟶ η`
of `F` that is cartesian and has image `f` under `p`; in particular `p(ξ) = U`.

Cartesian arrows are Mathlib's strongly cartesian ones: every `ψ : ζ ⟶ η` whose image is `h ≫ f`
is `θ ≫ φ` for exactly one `θ : ζ ⟶ ξ` with image `h`.

See more: schommer-pries-thesis-2d-extended-tqft p.294
See more: schommer-pries-thesis-2d-extended-tqft p.293 -/
def IsPullbackOfTo (p : F ⥤ C) (ξ η : F) (U : C) : Prop :=
  ∃ (f : U ⟶ p.obj η) (φ : ξ ⟶ η), p.IsStronglyCartesian f φ

end CategoryTheory.Functor
