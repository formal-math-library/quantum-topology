/-
Subfactors whose minimal index is smaller than their Jones index.
-/
import Canon.Lemmas.Checks.Subfactor.MinimalIndex
import Canon.Lemmas.Checks.Witnesses.NotExtremal

/-!
# The minimal index can be smaller than the Jones index

Above `4` every number is the Jones index of a subfactor of type II₁ whose minimal index is
smaller, because the subfactor is not extremal.

## Main results

* `Checks.MinimalIndex.exists_minimalIndex_lt`
-/

open PartialTranslation VonNeumannAlgebra

namespace Checks.MinimalIndex

/-- In every Jones index `r > 4` there is an inclusion of factors of type II₁ whose minimal index
is smaller than `r`. -/
theorem exists_minimalIndex_lt {r : ℝ} (hr : 4 < r) :
    ∃ N M : VonNeumannAlgebra intervalData.{0}.Space, N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
      jonesIndex N M = ENNReal.ofReal r ∧ minimalIndex N M < ENNReal.ofReal r := by
  obtain ⟨N, M, hN, hM, hNM, h, hext⟩ := exists_not_isExtremal hr
  obtain ⟨τ, hτ⟩ := hM.2.2
  refine ⟨N, M, hN, hM, hNM, h, ?_⟩
  rw [← h]
  exact (minimalIndex_le_jonesIndex hN.1 hM.1 hNM hτ).lt_of_ne fun heq => hext
    ((minimalIndex_eq_jonesIndex_iff hN hM hNM (by rw [h]; exact ENNReal.ofReal_ne_top)).1 heq)

end Checks.MinimalIndex
