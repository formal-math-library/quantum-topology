/-
The classes of the cycles of the shifted Khovanov complex.
-/
import Canon.Khovanov.ShiftedCycles

/-!
# Classes of cycles of the Khovanov complex of an oriented diagram

The projection of the cycles of a bidegree onto the homology, so that statements can speak of the
class of a chain.

## Main definitions

* `KhovanovB.cycleClass R D o i j`: the class of such a cycle in `KhovanovB.homology R D o i j`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The class in `H^{i,j}` of a cycle of homological degree `i` and quantum degree `j` of the
Khovanov complex of an oriented diagram: the projection of the cycles modulo the boundaries.

See more: bar-natan-khovanov-2002 p.4 -/
def cycleClass (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (i j : ℤ) :
    shiftedCycles R D o i j →ₗ[R] homology R D o i j :=
  Submodule.mkQ _

end KhovanovB
