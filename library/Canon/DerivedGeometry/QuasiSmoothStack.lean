import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.ArtinStack.Levels
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.QuasiSmooth.Basic

/-!
# Quasi-smooth stacks

An Artin stack is quasi-smooth when every affine smooth over it is quasi-smooth.

## Main definitions

* `DerivedGeometry.Prestack.IsQuasiSmoothStack Y`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A *quasi-smooth* stack: an Artin stack, laft (see `IsLocallyAlmostOfFiniteType`), such that all
affines smooth over it are quasi-smooth, that is, presented by semifree algebras whose
differentials are perfect of Tor amplitude `[0, 1]`. Here `k` is any commutative ring, in the source
a field of characteristic zero.

See more: arinkin-gaitsgory-singular-support p.76
Convention: laft is part of the notion, as the source assumes throughout; every algebra has a semifree presentation when k contains ℚ. -/
def IsQuasiSmoothStack (Y : Prestack k) : Prop :=
  IsHigherArtinStack Y ∧ IsLocallyAlmostOfFiniteType Y ∧
    ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, IsSmoothOver Y y.1.1 →
      DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ y))

end DerivedGeometry.Prestack
