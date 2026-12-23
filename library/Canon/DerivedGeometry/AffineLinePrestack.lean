import Canon.DerivedGeometry.ClassicalStack

/-!
# The affine line as a prestack

The affine line over a ring `k`, as a prestack in groupoids on ordinary `k`-algebras: its points
over an algebra are the elements of the algebra, and it has no automorphisms.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.affineLine k`: the affine line on ordinary algebras.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable (k : Type u) [CommRing k]

/-- The affine line on ordinary algebras: a point over an algebra is an element of it.

See more: standard textbooks -/
def affineLine : ClassicalPrestack k :=
  ofFunctor (forget (CommAlgCat.{u} k))

/-- The point of the affine line over an algebra given by an element of it. -/
def affineLine.point (R : CommAlgCat.{u} k) (x : R) : (affineLine k).obj :=
  ⟨R, x⟩

/-- The coordinate of a point of the affine line. -/
def affineLine.coord (y : (affineLine k).obj) : (affineLine k).p.obj y :=
  y.2

end DerivedGeometry.ClassicalPrestack

end
