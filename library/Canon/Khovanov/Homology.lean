/-
Khovanov homology of a link diagram, as cycles modulo boundaries in each bidegree.
-/
import Canon.Khovanov.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Khovanov homology of a link diagram

The Khovanov complex of a diagram is the free module on its enhanced states.  Its differential is
the sum of the maps of the edges of the cube of smoothings, with their signs; its coefficients are
`KhovanovB.differentialCoeff`.  The homology is taken bidegree by bidegree, as cycles modulo
boundaries.

## Main definitions

* `KhovanovB.differential R D`: the differential on the free `R`-module on the enhanced states;
* `KhovanovB.bracketHomology R D i j`: homology of the unshifted complex in height `i` and
  degree `j`, that is, of the chains `KhovanovB.bracketPiece R D i j`;
* `KhovanovB.homology R D o i j`: the same for an oriented diagram, with the shifts by the
  numbers of positive and negative crossings.
-/

namespace KhovanovB

open Diagram

universe u

/-- The Khovanov differential on the free `R`-module on the enhanced states of `D` (the chains of
all heights and degrees together): the sum over the crossings `c` of the maps of the edges of the
cube that change `c` from the 0-smoothing to the 1-smoothing, each with the sign of its edge.  The
coefficient of the basis vector of `y` in the image of the basis vector of `x` is the sum over `c`
of the sign `edgeSign x.state c`, which is `-1` to the number of crossings before `c` with the
1-smoothing in `x`, times the entry `edgeIncidence mulCoeff comulCoeff D c x y` of the edge map:
along an edge that merges two circles the labels are multiplied by `m`, along an edge that splits
a circle the label goes to its coproduct under `Δ`, and the labels of the other circles are kept.
This coefficient is `differentialCoeff D y x`.  The map raises the height by one, keeps the
degree and squares to zero.

See more: bar-natan-khovanov-2002 p.7
Convention: an edge of the cube that neither merges two circles nor splits one gets zero; in a link diagram every edge merges or splits, so the case does not occur. -/
def differential (R : Type u) [CommRing R] (D : PD) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  Matrix.vecMulLinear (Matrix.of fun x y =>
    ((∑ c : D.Crossing, edgeSign x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) : R))

/-- The homology of the Khovanov bracket of the diagram `D` in height `i` and degree `j`, over
the ring `R`: the cycles of height `i` and degree `j` modulo those that are boundaries of chains of
height `i - 1` and degree `j`.  No shift is applied, and no orientation is needed.

See more: loday-vallette-algebraic-operads p.37
See more: bar-natan-khovanov-2002 p.9
See more: bar-natan-khovanov-2002 p.4
Convention: this is the cohomology of the complex `⟦D⟧` as it stands, cycles modulo boundaries in one height and degree, taken before the shifts by the numbers of positive and negative crossings. -/
def bracketHomology (R : Type u) [CommRing R] (D : PD) (i j : ℤ) : Type u :=
  ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D i j) ⧸
    ((bracketPiece R D (i - 1) j).map (differential R D)).comap
      (LinearMap.ker (differential R D) ⊓ bracketPiece R D i j).subtype
deriving AddCommGroup, Module R

/-- The Khovanov homology `H^{i,j}` of the diagram `D` with the orientation `o`, over the ring
`R`: the homology of the bracket shifted by `[-n₋]{n₊ - 2 n₋}`, where `n₊` and `n₋` are the numbers
of positive and negative crossings, that is, the homology of the bracket in height `i + n₋` and
degree `j - n₊ + 2 n₋`.

See more: bar-natan-khovanov-2002 p.9
See more: bar-natan-khovanov-2002 p.4 -/
def homology (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (i j : ℤ) : Type u :=
  bracketHomology R D (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
deriving AddCommGroup, Module R

end KhovanovB
