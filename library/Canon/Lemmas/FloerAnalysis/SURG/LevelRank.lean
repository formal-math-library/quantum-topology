/-
The total rank of the homology of one level of a filtered complex.
-/
import Canon.Lemmas.Algebra.FinrankAdditive
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry
import Canon.Lemmas.FloerAnalysis.SURG.GridLevelPieces

/-!
# The total rank of one level

The ranks of the associated graded homology of a finitely generated filtered complex at one level,
summed over the Maslov gradings, are the dimension of the homology of the part of the complex on
the generators of that level.

## Main results

* `FloerAnalysis.Surgery.levelRank_eq_finrank`
-/

open scoped DirectSum
open HeegaardFloer Module GridConcordance Grid

namespace FloerAnalysis.Surgery

/-- **The total rank of one level** is the dimension of the homology of its generators. -/
theorem levelRank_eq_finrank (C : GridConcordance.FilteredComplex) (a : ℤ) :
    Grid.levelRank C a =
      finrank (ZMod 2) (differentialHomology (levelComponent C.level C.level {a} C.d)) := by
  have := C.finite_generator
  obtain ⟨e⟩ := nonempty_directSum_cyclesModBoundaries_equiv
    (levelComponent C.level C.level {a} C.d) (degreePart C a) (isInternal_degreePart C a)
    fun m v hv => levelComponent_mem_degreePart C a m hv
  have key : ∀ m, finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d m a) =
      finrank (ZMod 2) (cyclesModBoundaries (levelComponent C.level C.level {a} C.d)
        (degreePart C a m) (degreePart C a (m + 1))) := fun m =>
    (nonempty_gradedPieceHomology_equiv_levelPiece C m a).some.finrank_eq
  have hfin := Grid.finite_support_finrank_gradedPieceHomology C a
  rw [← e.finrank_eq, Module.finrank_directSum_of_subsingleton _ hfin.toFinset fun m hm => ?_,
    Grid.levelRank, finsum_eq_sum _ hfin]
  · exact Finset.sum_congr rfl fun m _ => key m
  · refine Module.finrank_zero_iff.1 ((key m).symm.trans ?_)
    simpa using hm

end FloerAnalysis.Surgery
