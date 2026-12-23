/-
The quantum filtration on the Lee complex of an oriented link diagram.
-/
import Canon.Khovanov.QuantumGrading

/-!
# The quantum filtration on the Lee complex

The Lee complex of a link diagram has the same underlying group as its Khovanov complex: the
chains on the enhanced states of the diagram.  The quantum grading of the Khovanov complex is
therefore a grading of that group, which Lee's differential does not preserve; but Lee's
differential never lowers it, so that the elements made of homogeneous pieces of quantum grading
at least `i` form a subcomplex.  These subcomplexes are the quantum filtration.

## Main definitions

* `KhovanovB.quantumFiltration D o i`: the level `C_i` of the quantum filtration, the span of the
  homogeneous elements of quantum grading at least `i`.
-/

namespace KhovanovB

open Diagram

/-- The quantum filtration on the Lee complex `CKh′(L)` of an oriented link diagram `L = (D, o)`:
its level `C_i`, the span of the homogeneous elements of `q`-grading at least `i`.  The Lee
complex has the same underlying group as the Khovanov complex, here the rational vector space of
the chains on the enhanced states of the diagram, and the `q`-grading of the Khovanov complex is
a grading of that group: an element is homogeneous of `q`-grading `j` when it lies in the piece
`KhovanovB.quantumGrading ℚ D o j`.  The levels decrease, `C_i ⊇ C_{i+1}`, and Lee's differential
`d′` maps every level into itself, although it does not preserve the `q`-grading.

See more: rasmussen-slice-genus p.6
See more: rasmussen-slice-genus p.8
See more: rasmussen-slice-genus p.15
See more: rasmussen-slice-genus p.6
Convention: the coefficients are rational, as for Lee's complex; the underlying group is the space of the functions on the enhanced states with rational values; the filtration is decreasing; a diagram is a code `Diagram.PD` with an orientation. -/
def quantumFiltration (D : PD) (o : D.Orientation) (i : ℤ) : Submodule ℚ (EnhancedState D → ℚ) :=
  Submodule.span ℚ {v | ∃ j : ℤ, i ≤ j ∧ v ∈ quantumGrading ℚ D o j}

end KhovanovB
