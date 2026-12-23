/-
Lee's variant of the Khovanov complex of a link diagram, and its homology.
-/
import Canon.Khovanov.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Lee homology

Lee's complex of a link diagram has the generators of the Khovanov complex, the enhanced states
of the diagram, and its differential is built from the same cube of smoothings with another
multiplication `m′` and comultiplication `Δ′` on the space `V` spanned by `v₊` and `v₋`.

## Main definitions

* `KhovanovB.leeMulCoeff`, `KhovanovB.leeComulCoeff`: the structure constants of `m′` and `Δ′`;
* `KhovanovB.leeIncidence`: the integer matrix of Lee's differential on enhanced states;
* `KhovanovB.leeDifferential`: Lee's differential `d′` with rational coefficients;
* `KhovanovB.LeeHomology`: the homology of Lee's complex with rational coefficients, all
  homological degrees taken together;
* `KhovanovB.leeHomologyDegree`: Lee homology `Kh′` of an oriented diagram in each homological
  degree, as a subspace of the homology of the complex.
-/

namespace KhovanovB

open Diagram

/-- The structure constants of the multiplication `m′` of Lee's algebra in the basis `v₊`, `v₋`
(`false`, `true`) of `V`: `leeMulCoeff a b c` is the coefficient of `c` in `m′(a ⊗ b)`, so that
`m′(v₊ ⊗ v₊) = m′(v₋ ⊗ v₋) = v₊` and `m′(v₊ ⊗ v₋) = m′(v₋ ⊗ v₊) = v₋`. -/
def leeMulCoeff (a b c : Bool) : ℤ :=
  if (a, b, c) = (false, false, false) ∨ (a, b, c) = (true, true, false) ∨
      (a, b, c) = (false, true, true) ∨ (a, b, c) = (true, false, true) then 1 else 0

/-- The structure constants of the comultiplication `Δ′` of Lee's algebra in the basis `v₊`, `v₋`
(`false`, `true`) of `V`: `leeComulCoeff a b c` is the coefficient of `b ⊗ c` in `Δ′(a)`, so that
`Δ′(v₊) = v₊ ⊗ v₋ + v₋ ⊗ v₊` and `Δ′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊`. -/
def leeComulCoeff (a b c : Bool) : ℤ :=
  if (a, b, c) = (false, false, true) ∨ (a, b, c) = (false, true, false) ∨
      (a, b, c) = (true, true, true) ∨ (a, b, c) = (true, false, false) then 1 else 0

/-- The matrix of Lee's differential on enhanced states: `leeIncidence D x y` is the coefficient
of `y` in the differential of `x`.  Along an edge of the cube that merges two circles it is given
by the multiplication `m′`, along an edge that splits a circle by the comultiplication `Δ′`, with
the sign of the edge. -/
def leeIncidence (D : PD) (x y : EnhancedState D) : ℤ :=
  cubeIncidence leeMulCoeff leeComulCoeff D x y

/-- The differential `d′` of Lee's complex `CKh′(D)` of a link diagram, with rational
coefficients, on the vector space over `ℚ` with a basis indexed by the enhanced states of `D`
(all homological degrees together): the linear map whose matrix is `leeIncidence D`, so that the
basis vector of an enhanced state `x` is sent to the sum of `leeIncidence D x y` times the basis
vector of `y`.  This is the differential of the cube of smoothings for the maps `m′` and `Δ′` in
place of the maps `m` and `Δ` of the Khovanov complex.

See more: rasmussen-slice-genus p.4
See more: rasmussen-slice-genus p.3
Convention: the label true stands for v₋ and false for v₊; the sign of the edge changing the crossing c counts the crossings before c with the 1-smoothing; an edge of the cube that neither merges two circles nor splits one gets the zero map, a case that does not occur in a link diagram. -/
def leeDifferential (D : PD) : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) :=
  Matrix.vecMulLinear (Matrix.of fun x y => (leeIncidence D x y : ℚ))

/-- The cycles of Lee's complex `CKh′(D)`: the chains that Lee's differential `d′` sends to
zero. -/
abbrev leeCycles (D : PD) : Submodule ℚ (EnhancedState D → ℚ) :=
  LinearMap.ker (leeDifferential D)

/-- The boundaries of Lee's complex `CKh′(D)`, as a subspace of its cycles: the cycles that are
the image under Lee's differential `d′` of some chain. -/
abbrev leeBoundaries (D : PD) : Submodule ℚ (leeCycles D) :=
  (LinearMap.range (leeDifferential D)).submoduleOf (leeCycles D)

/-- The homology `Kh′(D)` of Lee's complex `CKh′(D)` of a link diagram with rational
coefficients, all homological degrees taken together: the vector space over `ℚ` of the cycles of
Lee's differential `d′` modulo its boundaries.  Its parts in the homological degrees are the
subspaces `KhovanovB.leeHomologyDegree`.

See more: rasmussen-slice-genus p.4
Convention: rational coefficients; the homology of the whole complex, without its grading by the homological degree. -/
abbrev LeeHomology (D : PD) : Type :=
  leeCycles D ⧸ leeBoundaries D

/-- The homology of Lee's complex has an addition: it is the quotient of the cycles. -/
instance LeeHomology.instAddCommMonoid (D : PD) : AddCommMonoid (LeeHomology D) :=
  Submodule.Quotient.addCommMonoid _

/-- The homology of Lee's complex is an abelian group: the quotient of the group of cycles. -/
instance LeeHomology.instAddCommGroup (D : PD) : AddCommGroup (LeeHomology D) :=
  Submodule.Quotient.addCommGroup _

/-- The homology of Lee's complex is a vector space over `ℚ`: the quotient of the space of
cycles. -/
instance LeeHomology.instModule (D : PD) : Module ℚ (LeeHomology D) :=
  Submodule.Quotient.module _

/-- Lee homology `Kh′(D)` of an oriented link diagram, with rational coefficients, in the
homological degree `i`: the subspace of `KhovanovB.LeeHomology D` of the classes that are
represented by a cycle of homological grading `i`, that is, by a cycle which is a combination of
generators `v` with `gr(v) = |v| - n₋ = i`.  Here `|v|` is the number of crossings that carry
the smoothing `1` in the state of `v`, and `n₋` is the number of negative crossings of the
diagram.  Lee's differential raises the homological grading by one, and the homology of the
complex is the direct sum of these subspaces.

See more: rasmussen-slice-genus p.4
See more: rasmussen-slice-genus p.3
Convention: Kh′(D) is given by its parts in each degree i, the subspace of the homology of the whole complex formed by the classes of the cycles of degree i. -/
def leeHomologyDegree (D : PD) (o : D.Orientation) (i : ℤ) : Submodule ℚ (LeeHomology D) :=
  ((Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) ''
      {x | x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i})).submoduleOf
    (leeCycles D)).map (Submodule.mkQ _)

end KhovanovB
