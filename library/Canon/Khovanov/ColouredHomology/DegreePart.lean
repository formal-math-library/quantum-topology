/-
Khovanov's field theory on shifted collections of circles and dotted cobordisms, as a graded
functor.
-/
import Canon.BarNatan.DottedShifted
import Canon.BarNatan.ElementaryCobordism
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Khovanov's graded field theory on dotted cobordisms

On shifted collections of circles and dotted cobordisms of degree `0`, Khovanov's field theory
sends an object to the graded module of the morphisms out of the empty collection.

## Main definitions

* `BarNatan.ShiftedDotted.tqftPart`: this functor, given by the parts of all degrees.
-/

open CategoryTheory

namespace BarNatan

/-- **Khovanov's field theory on dotted cobordisms, degree by degree**: the tautological functor
of the empty collection as a functor to graded modules.  A shifted collection of circles `O{m}`
goes to the graded module whose part of degree `j` consists of the morphisms of degree `0` to it
from the empty collection shifted by `j`, for every integer `j`, and a cobordism to composition
with it.  The graded module has as basis the ways to dot some of the disks bounded by the circles:
a disk stands for `1`, of degree `1`, a dotted disk for `x`, of degree `-1`, and the degrees go up
by the shift `m`.

See more: bar-natan-tangles-cobordisms p.51
See more: bar-natan-tangles-cobordisms p.39
See more: bar-natan-tangles-cobordisms p.28
Convention: on dotted cobordisms modulo their local relations, with O = ∅; the group Mor(∅, O') is given as a graded module by its homogeneous parts, on which the degree-0 cobordisms between shifted objects act; any commutative ring of scalars. -/
noncomputable def ShiftedDotted.tqftPart (R : Type) [CommRing R] :
    ShiftedDotted R 0 ⥤ GradedObject ℤ (ModuleCat.{0} R) :=
  Functor.pi' fun j => (linearCoyoneda R (ShiftedDotted R 0)).obj
    (Opposite.op (ShiftedDotted.of R (Smoothing.circles 0) j))

/-- Each of its parts is additive. -/
instance ShiftedDotted.tqftPart_additive (R : Type) [CommRing R] (j : ℤ) :
    (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).Additive where
  map_add := Functor.map_add ((linearCoyoneda R (ShiftedDotted R 0)).obj
    (Opposite.op (ShiftedDotted.of R (Smoothing.circles 0) j)))

end BarNatan
