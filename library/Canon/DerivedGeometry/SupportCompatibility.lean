import Canon.DerivedGeometry.DG.PrescribedSupport
import Canon.DerivedGeometry.SupportedCoherent

/-!
# Closed conical subsets of the singularities of a stack

## Main definitions

* `DerivedGeometry.Prestack.IsConicalSupportCondition Y N`: the support condition `N` is a closed
  conical subset of the singularities of `Y`.
-/

universe u

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k) (N : SupportCondition Y)

/-- A support condition is *closed and conical* if the subset that it cuts out on each affine smooth
over `Y` is.

See more: arinkin-gaitsgory-singular-support p.77
Convention: the singularities of Y are glued from those of the affines smooth over Y, so a subset of them is closed, and conical, when it is so on each of these affines. Y is any prestack over any commutative ring, where the source has a quasi-smooth Artin stack over a field of characteristic zero. -/
def IsConicalSupportCondition : Prop :=
  ∀ y, DG.IsConicClosed (N y)

end DerivedGeometry.Prestack
