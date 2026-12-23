/-
The cycles of the shifted Khovanov complex of an oriented diagram.
-/
import Canon.Khovanov.Homology

/-!
# Cycles of the Khovanov complex of an oriented diagram

The group `KhovanovB.homology R D o i j` is a quotient of a submodule of the free module on the
enhanced states.  This file names that submodule.

## Main definitions

* `KhovanovB.shiftedCycles R D o i j`: the cycles of homological degree `i` and quantum degree
  `j`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The cycles of homological degree `i` and quantum degree `j` of the Khovanov complex of the
oriented diagram `(D, o)`: the cycles of the bracket of height `i + n₋` and degree
`j - n₊ + 2 n₋`, for `n₊` positive and `n₋` negative crossings.

See more: bar-natan-khovanov-2002 p.4
See more: bar-natan-khovanov-2002 p.9 -/
def shiftedCycles (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (i j : ℤ) :
    Submodule R (EnhancedState D → R) :=
  LinearMap.ker (differential R D) ⊓ bracketPiece R D
    (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)

end KhovanovB
