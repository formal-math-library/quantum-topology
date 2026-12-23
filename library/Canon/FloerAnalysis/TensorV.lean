/-
Powers of the complex `V` of an extra pair of basepoints, shifts, and the homology groups of a
filtered complex over the field with two elements.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.GridConcordance.Algebra.GradedPieceHomology
import Canon.Lemmas.GridConcordance.Mirror.WPower
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The complexes `V^{⊗ k}` and the bigraded homology of a filtered complex

Every pair of basepoints beyond the first multiplies the filtered hat complex of a knot by a
two-dimensional complex `V` without differential.  Such statements hold up to an overall shift of
the two gradings, and have consequences for the homology of the complex and for that of its
associated graded complex.

## Main definitions

* `FloerAnalysis.vPower k`: the tensor product of `k` copies of `V`, a filtered complex.
* `FloerAnalysis.shift C m a`: the complex `C` with the Maslov grading raised by `m` and the
  filtration level by `a`.
* `FloerAnalysis.degreeHomology C e`: the homology of `C` in Maslov degree `e`.
* `FloerAnalysis.associatedGradedHomology C e s`: the homology in bidegree `(e, s)` of the
  associated graded complex of `C`.
-/

namespace FloerAnalysis

open GridConcordance

/-- The filtered complex `V^{⊗ k}`.  Here `V` has the zero differential and two generators, one of
bidegree `(0, 0)` and one of bidegree `(-1, -1)`, the first entry being the Maslov grading and the
second the Alexander level.  A generator of the power chooses one generator of `V` in each of the
`k` factors; both its gradings are minus the number of factors in which it chooses the lower one,
and the differential is zero.

See more: manolescu-ozsvath-sarkar-combinatorial p.9 ; manolescu-ozsvath-sarkar-combinatorial p.14
Convention: the bigraded vector space is taken as a filtered complex on its basis of products, with zero differential, so that filtered complexes can be tensored with it. -/
noncomputable def vPower (k : ℕ) : FilteredComplex :=
  wPower k

/-- The filtered complex `C` after an overall shift of its gradings: the same generators and the
same differential, every Maslov grading raised by `m` and every filtration level raised by `a`.

See more: standard ; manolescu-ozsvath-sarkar-combinatorial p.21
Convention: shifts go upwards, as the bracket notation of that page does, and here they are applied to the pair of Maslov grading and Alexander level, so that positive `m` and `a` raise them and the shift has in bidegree `(e + m, s + a)` what `C` has in `(e, s)`. -/
def shift (C : FilteredComplex) (m a : ℤ) : FilteredComplex :=
  shiftComplex C m a

/-- The homology `H_e(C)` of the filtered complex `C` in Maslov degree `e`, the filtration
forgotten: the cycles of that degree modulo the boundaries of the chains of degree `e + 1`.

See more: standard textbooks -/
noncomputable def degreeHomology (C : FilteredComplex) (e : ℤ) : ModuleCat (ZMod 2) :=
  ModuleCat.of (ZMod 2)
    (Submodule.subquotient (C.grading e ⊓ LinearMap.ker C.d) ((C.grading (e + 1)).map C.d))

/-- The homology in bidegree `(e, s)` of the associated graded complex of the filtered complex
`C`, in which a generator keeps its two gradings and the differential keeps the terms of the same
level only: the chains of degree `e` and level at most `s` whose boundary has level at most
`s - 1`, modulo the boundaries of the chains of degree `e + 1` and level at most `s` and the
chains of degree `e` and level at most `s - 1`.  When the differential keeps the levels this is
the homology in that bidegree.

See more: manolescu-ozsvath-sarkar-combinatorial p.8 ; manolescu-ozsvath-sarkar-combinatorial p.9
Convention: the associated graded is taken of the increasing filtration by levels, as the subquotients of consecutive levels in each Maslov degree. -/
noncomputable def associatedGradedHomology (C : FilteredComplex) (e s : ℤ) :
    ModuleCat (ZMod 2) :=
  ModuleCat.of (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d e s)

end FloerAnalysis
