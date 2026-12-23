/-
The functor of points of a scheme over a base scheme.
-/
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# The functor of points of a scheme over a base

For a base scheme `S`, an `S`-scheme is an object of Mathlib's category `Over S`: a scheme with a
structure morphism to `S`; its morphisms are the morphisms of schemes that commute with the
structure morphisms.

## Main definitions

* `AlgebraicGeometry.Scheme.functorOfPointsOver X`: the functor `h_X` on `S`-schemes whose value at
  `T` is the set `X(T)` of `T`-points of the `S`-scheme `X`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- The functor of points `h_X : (Sch_S)ᵒᵖ ⥤ Type` of a scheme `X` over the base scheme `S`.  Its
value at an `S`-scheme `T` is the set `X(T) = Hom_S(T, X)` of `T`-points of `X`: the morphisms of
schemes from `T` to `X` that commute with the two structure morphisms to `S`.  An `S`-morphism
`g : T' ⟶ T` acts by sending the `T`-point `a` to the `T'`-point `g ≫ a`.

Both `X` and `T` are objects of `Over S`, so that the set of points depends on the structure
morphism of `X` and not only on its underlying scheme.  For `S = Spec k` and `T = Spec L` the
elements of the value at `T` are the `L`-points of `X`.

Original citation: Poonen (2017), Rational points on varieties, p.51.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512, §2.1.1
Original citation: Poonen (2017), Rational points on varieties, p.52.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512, §2.1.1 -/
def functorOfPointsOver {S : Scheme.{u}} (X : Over S) : (Over S)ᵒᵖ ⥤ Type u :=
  yoneda.obj X

end AlgebraicGeometry.Scheme
