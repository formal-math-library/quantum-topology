import Canon.Lemmas.Checks.FunctorSpace.AllDirections
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.Directions
import Canon.TangleGeneral.Assembly.Proofs.Targets
import Canon.TangleGeneral.Free.Proofs.Completion.Inner

/-!
# Completeness of the targets of tangles

A target of the tangle hypothesis is complete in its last directions, at every multi-index.

## Main results

* `FurtherTheorems.TangleHypothesis.isCompleteSegalSpace_direction_of_isTangleTarget`
-/

open CategoryTheory Simplicial Opposite

namespace FurtherTheorems.TangleHypothesis

open Canon TangleGeneral HigherCat
open Canon.MultiSimplicialSpace

variable {m k : ℕ}

/-- Fixing the first indices of a target of tangles leaves a complete Segal space. -/
theorem isCompleteNFoldSegalSpace_innerPart {X : NUpleSimplicialSpace.{0} (m + k)}
    (hX : IsTangleTarget m X) (a : MultiSimplex m) :
    (innerPart X a).IsCompleteNFoldSegalSpace := by
  refine ⟨Free.isNFoldSegalSpace_innerPart
    (Bridge.canon_isNFoldSegalSpace hX.isNFoldSegal fun l => hX.kanComplex l.unop) a,
    fun i l hl => ?_⟩
  rw [innerPart_direction]
  have h := Bridge.canon_isCompleteSegalSpace (hX.satisfiesCSS (Fin.natAdd m i)
    (Nat.le_add_right m i) ((MultiSimplex.innerIncl a).obj l))
  have e : zeroAfter (Fin.natAdd m i) ((MultiSimplex.innerIncl a).obj l) =
      (MultiSimplex.innerIncl a).obj l := funext fun j => by
    rw [zeroAfter]
    split_ifs with hj
    · induction j using Fin.addCases with
      | left j => exact absurd hj (by simp [Fin.lt_def]; omega)
      | right j =>
        rw [innerIncl_obj_natAdd]
        exact (hl j ((Fin.natAdd_lt_natAdd_iff m).1 hj)).symm
    · rfl
  rw [e] at h
  exact h

/-- A target of tangles is complete in its last directions at every index. -/
theorem isCompleteSegalSpace_direction_of_isTangleTarget {X : NUpleSimplicialSpace.{0} (m + k)}
    (hX : IsTangleTarget m X) (i : Fin k) (l : MultiSimplex (m + k)) :
    (MultiSimplicialSpace.direction X (Fin.natAdd m i) l).IsCompleteSegalSpace := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, l = (MultiSimplex.innerIncl a).obj b :=
    ⟨fun i => l (Fin.castAdd k i), fun i => l (Fin.natAdd m i), funext fun j => by
      induction j using Fin.addCases with
      | left j => rw [innerIncl_obj_castAdd]
      | right j => rw [innerIncl_obj_natAdd]⟩
  rw [← innerPart_direction]
  exact Bridge.canon_isCompleteSegalSpace (Checks.FunctorSpace.isCompleteSegalSpace_slice
    (Bridge.isCompleteNFoldSegal_of_canon (isCompleteNFoldSegalSpace_innerPart hX a)) i b)

end FurtherTheorems.TangleHypothesis
