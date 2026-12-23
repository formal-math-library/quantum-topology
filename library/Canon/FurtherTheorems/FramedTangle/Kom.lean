/-
The category of complexes of crossingless tangles that are bounded above.
-/
import Canon.BarNatan.BoundedAboveOperation
import Canon.BarNatan.DottedShifted

/-!
# The category `Kom(n)`

Categorified projectors have infinitely many terms.  Cooper and Krushkal therefore work with
complexes of crossingless tangles that may go on forever in one direction, but not in the other.

## Main definitions

* `FurtherTheorems.FramedTangle.Kom`: the category of these complexes.
-/

open CategoryTheory BarNatan

namespace FurtherTheorems.FramedTangle

/-- **The category `Kom(n)`** for tangles with `k = 2 n` ends.  Its objects are the complexes over
Bar-Natan's category `Cob³•/l`: the terms are finite formal direct sums of crossingless tangles,
each with a shift of the quantum degree, and the differentials are matrices of combinations of
dotted cobordisms of degree `0`.  The terms are zero in all large degrees, but infinitely many terms
may differ from zero.  The morphisms are the chain maps.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.8
Convention: the source's degree `i` is the degree `-i` of complexes whose differentials fall, so that being zero in small degrees becomes being zero in large ones; differentials may also rise, as in Rozansky's version; any number of ends, and any commutative ring of coefficients with `α = 0`. -/
abbrev Kom (R : Type) [CommRing R] (c : ComplexShape ℤ) (k : ℕ) : Type 1 :=
  (boundedAbove : ObjectProperty (HomologicalComplex (Mat_ (ShiftedDotted R k)) c)).FullSubcategory

/-- The complex underlying an object of `Kom(n)`. -/
def Kom.complex {R : Type} [CommRing R] {c : ComplexShape ℤ} {k : ℕ} (K : Kom R c k) :
    HomologicalComplex (Mat_ (ShiftedDotted R k)) c :=
  K.obj

end FurtherTheorems.FramedTangle
