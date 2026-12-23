/-
Khovanov homology of an oriented link diagram over the integers: the bracket with its two shifts.
-/
import Canon.Khovanov.Homology

/-!
# Khovanov homology as the homology of the shifted bracket

For an oriented link diagram with `n₊` positive and `n₋` negative crossings, the Khovanov complex
is the bracket of the diagram, moved down by `n₋` in the homological grading and up by
`n₊ - 2 n₋` in the internal grading.  Its homology, a family of abelian groups with two integer
indices, is the Khovanov homology of the diagram.

## Main definitions

* `KhovanovB.khovanovHomology D o r m`: the part of degree `m` of the Khovanov homology of the
  oriented diagram `(D, o)` in homological degree `r`, an abelian group.
-/

namespace KhovanovB

open Diagram

/-- The Khovanov homology `H(L)` of an oriented link diagram `L = (D, o)`: the homology of the
Khovanov complex `C(L) = ⟦L⟧[-n₋]{n₊ - 2 n₋}`, where `⟦L⟧` is the Khovanov bracket of `D` with
integer coefficients and `n₊`, `n₋` count the crossings of sign `+1` and `-1` for `o`.  The two
indices are the homological degree `r` and the degree `m` of the internal grading, so that the
graded abelian group in homological degree `r` is the family `m ↦ khovanovHomology D o r m`.
Since `C(L)` in homological degree `r` is the bracket in degree `r + n₋`, and the part of degree
`m` of a graded group shifted by `{l}` is the part of degree `m - l` of that group, this is the
homology of the bracket in height `r + n₋` and degree `m - (n₊ - 2 n₋)`.

See more: bar-natan-khovanov-2002 p.34
See more: bar-natan-khovanov-2002 p.34
Convention: a diagram is a code `Diagram.PD` with an orientation, and the graded group of each homological degree is given by its homogeneous parts. -/
def khovanovHomology (D : PD) (o : D.Orientation) (r m : ℤ) : Type :=
  bracketHomology ℤ D (r + ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ))
    (m - (((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)))
deriving AddCommGroup, Module ℤ

end KhovanovB
