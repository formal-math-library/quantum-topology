import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Smooth separated schemes of finite type

## Main definitions

* `DerivedGeometry.smoothSeparatedFiniteType k`: the property of a scheme over `k`.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace DerivedGeometry

/-- A scheme over `Spec k` is *smooth, separated and of finite type* if its structure map is
smooth, separated and quasi-compact.

See more: standard textbooks
Convention: smooth includes locally of finite presentation, so with quasi-compact it gives finite type. -/
def smoothSeparatedFiniteType (k : Type u) [CommRing k] :
    ObjectProperty (Over (Spec (CommRingCat.of k))) :=
  fun X => Smooth X.hom ∧ IsSeparated X.hom ∧ QuasiCompact X.hom

end DerivedGeometry
