/-
The quantum grading on the Khovanov complex of an oriented link diagram.
-/
import Canon.Khovanov.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# The quantum grading on the Khovanov complex

The Khovanov complex of an oriented link diagram is free on the enhanced states of the diagram:
a vertex of the cube of resolutions together with a label `v₊` or `v₋` on each circle of its
resolution.  Every such generator has an internal grading `p`, a homological grading `gr` and a
quantum grading `q = p + gr + n₊ - n₋`, and the complex is graded by `q`.

## Main definitions

* `KhovanovB.EnhancedState.pDegree`, `KhovanovB.EnhancedState.homologicalDegree`,
  `KhovanovB.EnhancedState.quantumDegree`: the three gradings of a generator.
* `KhovanovB.quantumGrading R D o j`: the piece of degree `j` of the quantum grading on the
  complex with coefficients in `R`.
-/

namespace KhovanovB

open Diagram

namespace EnhancedState

variable {D : PD}

/-- The internal grading `p` of a generator: the sum, over the circles of its resolution, of
`p(v₊) = 1` and `p(v₋) = -1`, that is, the number of circles labelled `v₊` minus the number of
circles labelled `v₋`. -/
def pDegree (x : EnhancedState D) : ℤ :=
  ((Finset.univ.filter fun C => x.label C = false).card : ℤ) -
    ((Finset.univ.filter fun C => x.label C = true).card : ℤ)

/-- The homological grading `gr` of a generator of the complex of an oriented diagram: the number
of crossings that its vertex resolves by the 1-resolution, minus the number `n₋` of negative
crossings of the diagram. -/
def homologicalDegree (o : D.Orientation) (x : EnhancedState D) : ℤ :=
  ((Finset.univ.filter fun c => x.state c = true).card : ℤ) -
    ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)

/-- The quantum grading `q(x) = p(x) + gr(x) + n₊ - n₋` of a generator `x` of the complex of an
oriented diagram with `n₊` positive and `n₋` negative crossings. -/
def quantumDegree (o : D.Orientation) (x : EnhancedState D) : ℤ :=
  x.pDegree + x.homologicalDegree o +
    ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) -
    ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)

end EnhancedState

/-- The `q`-grading (quantum grading) on the Khovanov complex `CKh(L)` of an oriented link
diagram `L = (D, o)`, with coefficients in `R`: its piece of degree `j`, the submodule spanned by
the generators `x` with `q(x) = j`.  The complex is the free module on the enhanced states of
`D`, the labellings by `v₊` or `v₋` of the circles of the resolutions at the vertices of the
cube, and for such a generator `q(x) = p(x) + gr(x) + n₊ - n₋`: here `p(x)` adds `p(v₊) = 1` and
`p(v₋) = -1` over the circles, `gr(x)` is the number of 1-resolutions of the vertex minus `n₋`,
and `n₊`, `n₋` count the positive and the negative crossings.

See more: rasmussen-slice-genus p.4
See more: lawson-lipshitz-sarkar-burnside p.8
See more: rasmussen-slice-genus p.4
Convention: the complex is the module of the functions on the enhanced states with values in `R`, the generator of an enhanced state being its basis function; the label `true` stands for `v₋` and `false` for `v₊`; a diagram is a code `Diagram.PD` with an orientation. -/
def quantumGrading (R : Type*) [CommRing R] (D : PD) (o : D.Orientation) (j : ℤ) :
    Submodule R (EnhancedState D → R) :=
  Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.quantumDegree o = j})

end KhovanovB
