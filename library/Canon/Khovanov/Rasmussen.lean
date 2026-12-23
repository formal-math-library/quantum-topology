/-
The filtration of Lee homology by the quantum grading and Rasmussen's invariant of a diagram.
-/
import Canon.Khovanov.Basic
import Canon.Khovanov.Lee
import Canon.Homology.Filtration
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# The `q`-filtration of Lee homology and Rasmussen's invariant

The generators of Lee's complex of an oriented link diagram carry the `q`-grading of Khovanov's
complex.  Lee's differential does not preserve it, but never lowers it, so the generators of
`q`-grading at least `n` span a decreasing filtration of the complex.  The filtration induced on
Lee homology gives every nonzero class a grading, and Rasmussen's invariant is read off the
least and the greatest of these gradings.

## Main definitions

* `KhovanovB.qFiltration D o`: the filtration of Lee's complex by the `q`-grading.
* `KhovanovB.leeFiltration D o`: the induced filtration of Lee homology.
* `KhovanovB.sMin D o`, `KhovanovB.sMax D o`: the least and the greatest grading of a nonzero
  class of Lee homology.
* `KhovanovB.rasmussenS D o`: Rasmussen's invariant `s = s_max - 1` of the oriented diagram.
-/

namespace KhovanovB

/-- The filtration of Lee's complex `CKh′(D)` of an oriented link diagram by the `q`-grading:
the `n`-th term is spanned by the generators `v` with `q(v) ≥ n`.  Here
`q(v) = p(v) + gr(v) + n₊ - n₋`, where `p(v)` is the number of circles of `v` labelled `v₊` minus
the number of circles labelled `v₋`, the homological grading `gr(v)` is the number of crossings
with the smoothing `1` minus `n₋`, and `n₊`, `n₋` are the numbers of positive and of negative
crossings of the diagram; so `q(v)` is the degree `KhovanovB.EnhancedState.qDegree` of `v` plus
`n₊ - 2 n₋`.

See more: rasmussen-slice-genus p.4
Convention: the filtration is decreasing, the term of index n being spanned by the generators of q-grading at least n; the orientation enters only through the numbers of positive and negative crossings. -/
def qFiltration (D : Diagram.PD) (o : D.Orientation) (n : ℤ) :
    Submodule ℚ (EnhancedState D → ℚ) :=
  Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) ''
    {x | n ≤ x.qDegree
      + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)})

/-- The filtration of the Lee homology `Kh′(D)` of an oriented link diagram induced by the
`q`-filtration of Lee's complex: a homology class lies in the `n`-th term when it is represented
by a cycle in the `n`-th term of the `q`-filtration, that is, by a cycle which is a combination
of generators of `q`-grading at least `n`.  The grading that this filtration gives to a class is
the grading `s` on `Kh′`.

See more: rasmussen-slice-genus p.6
Convention: the filtration is decreasing: the term of index n + 1 lies in the term of index n. -/
noncomputable def leeFiltration (D : Diagram.PD) (o : D.Orientation) (n : ℤ) :
    Submodule ℚ (LinearMap.ker (leeDifferential D) ⧸
      (LinearMap.range (leeDifferential D)).submoduleOf (LinearMap.ker (leeDifferential D))) :=
  FilteredComplex.inducedFiltration (leeDifferential D) (qFiltration D o) n

/-- The number `s_min` of an oriented diagram: the least of the gradings `s(x)` of the nonzero
classes `x` of its Lee homology, for the grading given by the filtration induced by the
`q`-grading.

See more: rasmussen-slice-genus p.6
Convention: the grading s(x) of a class x is the index i with x in the term i of the filtration and not in the term i + 1; defined for every oriented diagram code, of a knot or not; the value is 0 if no nonzero class has a grading, which happens only when the Lee homology is zero. -/
noncomputable def sMin (D : Diagram.PD) (o : D.Orientation) : ℤ :=
  sInf {i | ∃ x : LeeHomology D,
    x ≠ 0 ∧ x ∈ leeFiltration D o i ∧ x ∉ leeFiltration D o (i + 1)}

/-- The number `s_max` of an oriented diagram: the greatest of the gradings `s(x)` of the nonzero
classes `x` of its Lee homology, for the grading given by the filtration induced by the
`q`-grading.

See more: rasmussen-slice-genus p.6
Convention: the grading s(x) of a class x is the index i with x in the term i of the filtration and not in the term i + 1; defined for every oriented diagram code, of a knot or not; the value is 0 if no nonzero class has a grading, which happens only when the Lee homology is zero. -/
noncomputable def sMax (D : Diagram.PD) (o : D.Orientation) : ℤ :=
  sSup {i | ∃ x : LeeHomology D,
    x ≠ 0 ∧ x ∈ leeFiltration D o i ∧ x ∉ leeFiltration D o (i + 1)}

/-- Rasmussen's invariant `s` of an oriented diagram: `s = s_max - 1`.  For a diagram of a knot
this is also `s_min + 1`.

See more: rasmussen-slice-genus p.6
Convention: defined for every oriented diagram code as s_max − 1; the source defines it for diagrams of knots, where s_max − 1 = s_min + 1; for a code whose Lee homology is zero, where s_max has its default value 0, the value is −1. -/
noncomputable def rasmussenS (D : Diagram.PD) (o : D.Orientation) : ℤ :=
  sMax D o - 1

end KhovanovB
