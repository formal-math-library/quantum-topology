import Canon.DerivedGeometry.CoherentSheaves

/-!
# Covers by affine Zariski opens

A derived scheme has a cover by affine Zariski opens, besides descent and a condition on its
diagonal.  The cover may be infinite, and covering is tested on the points with values in fields.

## Main definitions

* `DerivedGeometry.Prestack.HasAffineOpenCover Y`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A prestack *has a cover by affine Zariski opens* if every point with values in a field is
pushed forward from an affine open.  This is the Zariski atlas of the definition of a derived
scheme; the descent and the condition on the diagonal of that definition are not part of it.

See more: gaitsgory-rozenblyum-vol1 p.158
Convention: covering is tested on points whose π₀ is a field, and a point lies in an affine open when an edge leads to it from the point of that open; any number of opens is allowed, so quasi-compactness is not asked. -/
def HasAffineOpenCover (Y : Prestack k) : Prop :=
  ∀ x : Y.points _⦋0⦌, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) →
    ∃ y, IsAffineOpenPoint Y y ∧ Nonempty (SSet.Edge y x)

end DerivedGeometry.Prestack
