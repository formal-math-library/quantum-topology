/-
Reduced Khovanov homology of a link diagram with a marked arc.
-/
import Canon.Khovanov.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Reduced Khovanov homology

Let `D` be a link diagram with a marked point on one of its arcs.  In every smoothing of `D` the
marked point lies on one circle, the marked circle.  The reduced Khovanov complex of `D` is
obtained from the Khovanov complex by replacing, at every vertex of the cube of smoothings, the
factor `V = ⟨1, x⟩` of the marked circle by its quotient `V / ⟨x⟩`, and the merge and split
maps by the maps they induce.  On the basis of enhanced states this reads: the reduced complex
is free on the enhanced states whose marked circle is labelled `1`, and its incidence numbers
are those of the Khovanov complex between such states.

## Main definitions

* `KhovanovB.ReducedState D p`: the enhanced states whose marked circle is labelled `1`;
* `KhovanovB.reducedIncidence D p`, `KhovanovB.reducedDifferential R D p`: the differential of the
  reduced complex, as integers and as an endomorphism of the chains over a ring;
* `KhovanovB.reducedPiece R D p i j`: the chains of the reduced complex of height `i` and
  degree `j`;
* `KhovanovB.reducedBracketHomology R D p i j`: the homology of the reduced complex in height `i`
  and degree `j`, before the shifts;
* `KhovanovB.reducedHomology R D o p i j`: the reduced Khovanov homology of the oriented diagram
  `D` over a commutative ring, in homological degree `i` and quantum degree `j`.

The ungraded reduced Khovanov homology is the direct sum of the groups
`KhovanovB.reducedHomology R D o p i j` over all `i` and `j`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The enhanced states of the diagram `D` in which the circle through the marked arc `p` carries
the label `false`, which stands for the unit `1`.  They index the standard basis of the reduced
Khovanov complex of `D` marked at `p`. -/
def ReducedState (D : PD) (p : D.Edge) : Type :=
  {x : EnhancedState D // x.label (D.circleOf x.state p) = false}

instance instFintypeReducedState (D : PD) (p : D.Edge) : Fintype (ReducedState D p) :=
  Subtype.fintype _

instance instDecidableEqReducedState (D : PD) (p : D.Edge) : DecidableEq (ReducedState D p) :=
  Subtype.instDecidableEq

/-- The matrix of the differential of the reduced Khovanov complex on its standard basis:
`reducedIncidence D p x y` is the coefficient of `y` in the differential of `x`, the entry of
the matrix of the Khovanov differential between two enhanced states whose marked circle is
labelled `1`. -/
def reducedIncidence (D : PD) (p : D.Edge) (x y : ReducedState D p) : ℤ :=
  differentialCoeff D y.1 x.1

/-- The differential of the reduced Khovanov complex of `D` marked at `p`, on the free `R`-module
on the enhanced states whose marked circle is labelled `1`: the linear map whose matrix is
`reducedIncidence D p`. -/
def reducedDifferential (R : Type u) [CommRing R] (D : PD) (p : D.Edge) :
    (ReducedState D p → R) →ₗ[R] (ReducedState D p → R) :=
  Matrix.vecMulLinear (Matrix.of fun x y => (reducedIncidence D p x y : R))

/-- The chains of height `i` and degree `j` of the reduced Khovanov complex of `D` marked at `p`:
the functions on the enhanced states whose marked circle is labelled `1` that vanish away from the
states of height `i` whose degree in the reduced complex is `j`.  The degree of such a state in
the reduced complex is its degree `qDegree` in the Khovanov complex lowered by one: the label `1`
of the marked circle, of degree one, is no longer counted. -/
def reducedPiece (R : Type u) [CommRing R] (D : PD) (p : D.Edge) (i j : ℤ) :
    Submodule R (ReducedState D p → R) where
  carrier := {f | ∀ x, f x ≠ 0 → x.1.height = i ∧ x.1.qDegree - 1 = j}
  add_mem' := by
    intro f g hf hg x hx
    by_cases h : f x = 0
    · exact hg x (by simpa [h] using hx)
    · exact hf x h
  zero_mem' := by
    intro x hx
    exact absurd rfl hx
  smul_mem' := by
    intro r f hf x hx
    exact hf x (fun h => hx (by simp [h]))

/-- The homology of the reduced Khovanov complex of `D` marked at `p` in height `i` and degree
`j`, before the shifts that an orientation gives: the cycles of height `i` and degree `j` modulo
those that are boundaries of chains of height `i - 1` and degree `j`. -/
def reducedBracketHomology (R : Type u) [CommRing R] (D : PD) (p : D.Edge) (i j : ℤ) : Type u :=
  ↥(LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p i j) ⧸
    ((reducedPiece R D p (i - 1) j).map (reducedDifferential R D p)).comap
      (LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p i j).subtype
deriving AddCommGroup, Module R

/-- The reduced Khovanov homology `Khr^{i,j}` of the diagram `D` with the orientation `o` and a
marked point on the arc `p`, over the commutative ring `R`, in homological degree `i` and quantum
degree `j`.  The reduced complex is the Khovanov complex of `D` in which the factor `V` of the
marked circle is replaced, at every vertex of the cube, by `V / ⟨x⟩`, with the induced
differential; it is free on `ReducedState D p`, and it is bigraded by the height of a state and
by its degree, in which the marked circle is not counted.  As for `KhovanovB.homology`, the
complex is shifted by `[-n₋]{n₊ - 2 n₋}`, where `n₊` and `n₋` are the numbers of positive and
negative crossings: the group of bidegree `(i, j)` is the homology of the reduced complex in
height `i + n₋` and degree `j - n₊ + 2 n₋`, the cycles modulo the boundaries.  The differential
raises the height by one, so that in the terminology of the sources this is the reduced Khovanov
cohomology.  The round circle has its reduced homology in bidegree `(0, 0)`.

See more: kronheimer-mrowka-unknot-detector p.122
See more: ozsvath-szabo-branched-double-covers p.30
Convention: the marked point is on the arc `p`; gradings as for `KhovanovB.homology`, with the degree lowered by one, so that the graded Euler characteristic is the Jones polynomial with value 1 on the unknot; `R` is any commutative ring. -/
def reducedHomology (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge)
    (i j : ℤ) : Type u :=
  reducedBracketHomology R D p
    (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
deriving AddCommGroup, Module R

end KhovanovB
