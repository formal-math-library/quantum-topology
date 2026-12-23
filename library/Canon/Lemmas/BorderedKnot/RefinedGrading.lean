/-
The operations of a positive crossing respect the refined grading.
-/
import Canon.Lemmas.BorderedKnot.CrossingGradings

/-!
# The refined grading of a positive crossing

The source grades the generators of the bimodule of a positive crossing by their corners, and the
algebras on its two sides by weights.  Each operation respects this grading, once the weights of
the inputs are moved along the two strands.

## Main results

* `BorderedKnot.refinedGrading_add_inputWeight`: the grading of a generator and the moved weights
  of the inputs add up to the weight of the output and the grading of the last generator.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations

variable {m k i : ℕ} {S : Finset ℕ}

/-- **The operations of a positive crossing respect the refined grading.**  If the operation from
`X` to `Y` with inputs `as` has the term `b`, then the refined grading of `X` and the weights of
the inputs, with the positions `i` and `i + 1` exchanged, add up to the weight of `b` and the
refined grading of `Y`.  All gradings are multiplied by four. -/
theorem refinedGrading_add_inputWeight {X Y : CrossingState m k i} {as : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (h : coeff ((positiveCrossing m k S i).op X as Y) b ≠ 0) (t : ℕ) :
    (Pi.single i X.corner.grading.1 + Pi.single (i + 1) X.corner.grading.2 : ℕ → ℤ) t +
        2 * inputWeight as (Equiv.swap i (i + 1) t) =
      2 * b.totalWeight t +
        (Pi.single i Y.corner.grading.1 + Pi.single (i + 1) Y.corner.grading.2 : ℕ → ℤ) t := by
  obtain ⟨-, -, -, hw, -⟩ := positiveCrossing_coeff_cases h
  rw [hw t]
  have h₁ : i ≠ i + 1 := by omega
  by_cases ht : t = i
  · subst ht
    cases X.corner <;> cases Y.corner <;> simp [crossingShift, Corner.grading] <;> ring
  by_cases ht' : t = i + 1
  · subst ht'
    cases X.corner <;> cases Y.corner <;> simp [crossingShift, Corner.grading] <;> ring
  · simp [crossingShift, ht, ht']

end BorderedKnot
