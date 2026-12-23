import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.DiscreteAlgebras
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Stackified left Kan extensions from ordinary algebras

A prestack on ordinary algebras, such as the functor of points of a scheme, generates a derived
stack: the étale sheafification of its left Kan extension to animated algebras.  This is the left
adjoint of the restriction of derived stacks to ordinary algebras.

## Main definitions

* `DerivedGeometry.IsStackifiedKanExtension η`: a map `η` from a prestack on ordinary algebras
  to the restriction of a derived stack exhibits the second as the one that the first generates.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Let `X` be a prestack on ordinary `k`-algebras, given by the left fibration of its points, and
`η` a map from `X` to the restriction of a derived stack `Y` to ordinary algebras.  It *exhibits `Y`
as the stackified left Kan extension* of `X` to animated algebras if it is the unit of the
adjunction with restriction: for every derived stack `Z`, the space of maps `Y ⟶ Z` is by `η` that
of maps from `X` to the restriction of `Z`.

See more: gaitsgory-rozenblyum-vol1 p.153
Convention: the source's left adjoint for `n = 0`, given by its universal property; `X` may be any prestack on ordinary algebras, and need not be a stack. -/
def IsStackifiedKanExtension {X : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    {Y : Over (animatedAlgebras k)}
    (η : X ⟶ (Over.pullback (animatedAlgebras.ofAlgebraFunctor k)).obj Y) : Prop :=
  SSet.leftFibrations X.hom ∧
    SSet.IsUniversalMapTo IsDerivedStack (((Over.mapPullbackAdj _).homEquiv X Y).symm η)

end DerivedGeometry
