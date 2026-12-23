/-
The reduced Khovanov complex of a link diagram with a marked arc, height by height.
-/
import Canon.Khovanov.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The reduced Khovanov complex, height by height

The chain groups of Khovanov's cube of smoothings of a diagram `D` are indexed by the height,
the number of crossings that carry the 1-smoothing, and the differential raises the height by
one.  In the reduced complex of a diagram with a marked point the factor `V` of the marked
circle is replaced by its quotient `V / ⟨v₋⟩` at every vertex of the cube, so that the complex is
free on the enhanced states whose marked circle is labelled `v₊`.  This file gives the reduced
complex as a sequence of graded chain groups and maps of degree zero:

* `KhovanovB.reducedChains R D p i`: the chain group of height `i`, the direct sum of its parts
  `KhovanovB.reducedChainsPart R D p i j` of degree `j`;
* `KhovanovB.reducedChainDifferential R D p i`: the differential from height `i` to height
  `i + 1`.

The degree of an enhanced state is `KhovanovB.EnhancedState.qDegree`: the number of its circles
labelled `v₊`, minus the number of its circles labelled `v₋`, plus its height.  Heights are not
shifted: for an oriented diagram with `n₋` negative crossings, the chain group of homological
degree `i` of Khovanov's complex is the one of height `i + n₋`.  The chains of all heights and
degrees together, with the same differential, form the complex of `KhovanovB.reducedDifferential`
in `Canon.Khovanov.Reduced`, and for a diagram with an orientation the homology of the
complex in height `i + n₋` and degree `j + 1 - n₊ + 2 n₋` is the group
`KhovanovB.reducedHomology R D o p i j`; both facts are proved with the tests of this file.
-/

namespace KhovanovB

open Diagram

universe u

/-- The part of degree `j` of the chain group of height `i` of the reduced Khovanov complex of
the diagram `D` marked at the arc `p`: the module of the functions with values in `R` on the
enhanced states of height `i` and degree `j` in which the circle through the marked arc carries
the label `false`, which stands for `v₊`.  The function that is one at a state and zero at the
others is the basis vector of that state. -/
def reducedChainsPart (R : Type u) [CommRing R] (D : PD) (p : D.Edge) (i j : ℤ) : Type u :=
  {x : EnhancedState D //
    x.label (D.circleOf x.state p) = false ∧ x.height = i ∧ x.qDegree = j} → R
deriving AddCommGroup, Module R

/-- The chain group of height `i` of the reduced Khovanov complex of the diagram `D` with a
marked point on the arc `p`, over the commutative ring `R`, as a graded module.  In the cube of
smoothings of `D` every vertex carries one factor `V` for each circle of its smoothing, where `V`
is graded with the two basis elements `v₊` of degree `1` and `v₋` of degree `-1`, and the space
of a vertex of height `r`, in which exactly `r` crossings carry the 1-smoothing, is shifted up by
`r`; the chain group of height `i` is the sum of the spaces of the vertices of height `i`.  In
the reduced complex the factor of the circle through the marked point is replaced by
`V / ⟨v₋⟩`.  So the part of degree `j` is free on the enhanced states of height `i` and degree
`j` in which the circle through the marked arc carries the label `v₊`, the degree of an enhanced
state being the number of its circles labelled `v₊`, minus the number of those labelled `v₋`,
plus its height; this part is `KhovanovB.reducedChainsPart R D p i j`, and the chain group is
the direct sum of its parts over all integers `j`.  It is zero unless `0 ≤ i` and `i` is at most
the number of crossings.

See more: bar-natan-khovanov-2002 p.4
See more: kronheimer-mrowka-unknot-detector p.122
Convention: heights and degrees are those of the cube, as in Bar-Natan's bracket, before the shifts by the numbers of positive and negative crossings that an orientation gives, so that no orientation is needed; the class of `v₊` in `V / ⟨v₋⟩` keeps its degree `1`; `R` is any commutative ring. -/
def reducedChains (R : Type u) [CommRing R] (D : PD) (p : D.Edge) (i : ℤ) : Type u :=
  DirectSum ℤ (reducedChainsPart R D p i)
deriving AddCommGroup, Module R

/-- The differential of the reduced Khovanov complex of the diagram `D` marked at `p`, from the
chain group of height `i` to the chain group of height `i + 1`: the signed sum of the maps of the
edges of the cube that leave the vertices of height `i`, which are the multiplication of `V`
where two circles merge and the comultiplication where a circle splits, induced on the quotients
`V / ⟨v₋⟩` of the marked circle.  It has degree zero: on the part of degree `j` it sends the
basis vector of an enhanced state `x` of height `i` to the sum, over the enhanced states `y` of
height `i + 1` and degree `j` with marked circle labelled `v₊`, of the coefficient
`differentialCoeff D y x` of `y` in the Khovanov differential of `x`, times the basis vector of
`y`.

See more: bar-natan-khovanov-2002 p.7
See more: kronheimer-mrowka-unknot-detector p.122
Convention: the signs of the edges are those of `KhovanovB.differentialCoeff`; the incidence numbers between states of different degrees vanish, so that nothing is left out. -/
def reducedChainDifferential (R : Type u) [CommRing R] (D : PD) (p : D.Edge) (i : ℤ) :
    reducedChains R D p i →ₗ[R] reducedChains R D p (i + 1) :=
  DirectSum.lmap fun _ =>
    Matrix.vecMulLinear (Matrix.of fun x y => (differentialCoeff D y.1 x.1 : R))

end KhovanovB
