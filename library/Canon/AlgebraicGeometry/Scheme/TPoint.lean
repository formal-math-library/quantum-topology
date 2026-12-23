import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The functor of points of a scheme over a base

For schemes `X` and `T` over a base scheme `S`, a `T`-point of `X` is a morphism of schemes
`T ⟶ X` that commutes with the structure morphisms to `S`. The `T`-points of `X` form the set
`X(T) = Hom_S(T, X)`, and `T ↦ X(T)` is the functor of points `h_X` of `X`: a functor from the
opposite of the category of schemes over `S` to sets.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- The functor of points `h_X` of a scheme `X` over a base scheme `S`. Its value at a scheme `T`
over `S` is the set `X(T) = Hom_S(T, X)` of `T`-points of `X`: the morphisms of schemes `T ⟶ X`
that commute with the structure morphisms `X ⟶ S` and `T ⟶ S`. A morphism `g : T' ⟶ T` of schemes
over `S` sends a `T`-point `a` to the `T'`-point `g ≫ a`.
Original citation: Poonen (2017), Rational points on varieties, p.51.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512, §2.1.1
Original citation: Poonen (2017), Rational points on varieties, p.52.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512, §2.1.1 -/
def pointsFunctor {S : Scheme.{u}} (X : Over S) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := {a : T.unop.left ⟶ X.left // a ≫ X.hom = T.unop.hom}
  map g := ↾fun a => ⟨g.unop.left ≫ a.1, by rw [Category.assoc, a.2, Over.w]⟩

end AlgebraicGeometry.Scheme
