/-
The batch of moves at a run of twins in Lackenby's bound for the unknot.
-/
import Canon.Diagram.MoveBound.Proofs.GridCommutation
import Canon.Diagram.MoveBound.Proofs.MovesTransfer
import Canon.Diagram.MoveBound.Proofs.Assembly
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.TwinBatch

/-!
# Batches

A batch of moves at a run of twins replaces the grid diagram and the rim and lowers the weight of
the sheet by the length of the run.  The picture is carried along by the transfer of the moves, and
the new sheet is made tight to be a state again.

## Main results

* `LowDimensionalTopology.exists_batch`: the batch hypothesis of the rounds.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open Matching GridPicture GridMoves

/-- The cost of a batch fits. -/
theorem batch_cost_le {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) * (2 * n ^ 2) + 8 * n ^ 3 * 4 + 21 * n ^ 2 * 0 ≤ 40 * n ^ 3 := by
  have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  calc (n + 1) * (2 * n ^ 2) + 8 * n ^ 3 * 4 + 21 * n ^ 2 * 0
      = 34 * n ^ 3 + 2 * n ^ 2 := by ring
    _ ≤ 40 * n ^ 3 := by omega

/-- **A batch.**  At a run of twins of low valence on a tight state there is a state lighter by
the length of the run within `40 n ^ 3` steps. -/
theorem exists_batch {c n : ℕ} [NeZero n] (hn : n ≤ 8 * c) (s : GridState IsPictured n)
    (hs : s.sheet.IsTight)
    (hcyc : ∀ {k : ℕ} {H H' : Grid.Diagram k}, k ≤ n → H.IsCyclicPermutation H' →
      Transfers (8 * n ^ 3) (pictureBound (8 * c)) H H')
    (hstab : ∀ {k : ℕ} {H : Grid.Diagram k} {H' : Grid.Diagram (k + 1)}, k + 1 ≤ n →
      H.IsStabilization H' → Transfers (21 * n ^ 2) (pictureBound (8 * c)) H H' ∧
        Transfers (21 * n ^ 2) (pictureBound (8 * c)) H' H)
    (m : ℕ) (a : ℕ → Fin n × ℤ) (hm : 2 ≤ m)
    (ha : ∀ i < m, a i ∈ s.sheet.pts ∧ s.sheet.valence (a i) < 4 ∧
      ∀ k, s.sheet.IsBigon k (.inl (a i)) ↔ s.sheet.IsBigon k (.inl (a 0)))
    (hrun : ∀ i, i + 1 < m → s.sheet.IsTwin (a i) (a (i + 1))) :
    ∃ s' : GridState IsPictured n,
      SimplifiesWithin (40 * n ^ 3) (pictureBound (8 * c)) s.picture s'.picture ∧
      s'.sheet.weight ≤ s.sheet.weight ∧ m ≤ s.sheet.weight - s'.sheet.weight := by
  obtain ⟨R', G', S', hR', hS', hw, hmoves⟩ :=
    hs.exists_twinBatch s.isRimOf m a hm (fun i hi => ⟨(ha i hi).1, (ha i hi).2.1⟩) hrun
  have hB : pictureBound n ≤ pictureBound (8 * c) := pictureBound_mono hn
  have hT := transfers_of_movesWithin hB (C₁ := n + 1)
    (fun {k} _ _ hk h => (transfers_of_isCommutation ((pictureBound_mono hk).trans hB) h).mono
      (by omega)) hcyc hstab hmoves
  obtain ⟨D', hD', hsimp⟩ := hT s.picture s.pictured
  obtain ⟨i, hper, -⟩ := id hD'
  obtain ⟨S'', hS'', hle⟩ := Sheet.exists_isTight (hR'.isKnot hper) hS'
  refine ⟨⟨G', D', R', S'', hD', hR', hS''.isMinimal.1, hS''.isConnected⟩,
    hsimp.mono (batch_cost_le (NeZero.pos n)) le_rfl, ?_, ?_⟩ <;> dsimp only <;> omega

end LowDimensionalTopology
