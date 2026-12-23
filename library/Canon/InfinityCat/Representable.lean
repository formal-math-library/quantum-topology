import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Representable presheaves of spaces

A functor from the opposite of an infinity-category to small spaces is representable when it has
a universal element: an object `x` and a point of `F x` such that evaluating the action of `F` at
the point identifies the maps into `x` with the values of `F`.

## Main definitions

* `InfinityCat.IsRepresentable F`: the presheaf `F` is representable.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- A functor `F` from the opposite of `C` to small spaces is *representable* if there are an
object `x` of `C` and an element `η` of `F x`, a morphism from the point, such that for every
object `y` of `C` the map `Map_C(y, x) ⟶ Map(point, F y)` that applies `F` and evaluates at `η`
is a homotopy equivalence.  The infinity-category of small spaces is read in the universe of `C`,
through its lift along `SSet.uliftFunctor`.

See more: lurie-htt p.318
Convention: small means w-small; C is any simplicial set of a universe max (w + 1) u (the source's notion on quasicategories); small spaces, of universe w + 1, are lifted there, changing nothing. F y is read as Map(point, F y), equivalent to it; Map_C(y, x) as the mapping space from x to y of the opposite. -/
def IsRepresentable {C : SSet.{max (w + 1) u}}
    (F : C.op ⟶ SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w}) : Prop :=
  ∃ (x : C.op _⦋0⦌) (η : SSet.Edge
      (X := SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w})
      (ULift.up SSet.kanComplexNerve.point.{w}) (F.app _ x)),
    IsUniversalArrow F η

end InfinityCat
