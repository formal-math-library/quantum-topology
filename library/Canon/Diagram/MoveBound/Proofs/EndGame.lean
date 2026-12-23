/-
The end game of Lackenby's bound for the unknot.
-/
import Canon.Diagram.MoveBound.Proofs.CyclicTransfer
import Canon.Diagram.MoveBound.Proofs.GridCommutation
import Canon.Diagram.MoveBound.Proofs.MovesTransfer
import Canon.Diagram.MoveBound.Proofs.UnknotBound
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.OfSheet
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Step

/-!
# The end game

A state of small weight, read as a movie, leads to a trivial diagram by one bounded number of grid
moves for each point of the movie.

## Main results

* `LowDimensionalTopology.exists_isTrivial_of_endThreshold`: the end game from the transfers along unit
  turns and along stabilisations.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open GridPicture GridMoves Matching

/-- The cost of a step of the end game fits in that of three batches. -/
theorem endStep_cost_le {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) * (n * n + 4 * n) + 8 * n ^ 3 * 6 + 21 * n ^ 2 * 2 ≤ 120 * n ^ 3 := by
  have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have h1 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  calc (n + 1) * (n * n + 4 * n) + 8 * n ^ 3 * 6 + 21 * n ^ 2 * 2
      = 49 * n ^ 3 + 47 * n ^ 2 + 4 * n := by ring
    _ ≤ 120 * n ^ 3 := by omega

/-- **The end game.**  A state gives a disc movie with a point for each interior point and vertex,
and from such a movie of grid number above two some bounded grid moves lead to one with fewer
points.  So a state of weight at most the threshold reaches a trivial diagram in the moves allowed,
given the transfers along unit turns and along stabilisations. -/
theorem exists_isTrivial_of_endThreshold {c n : ℕ} (hn : n ≤ 8 * c) (s : GridState IsPictured n)
    (hturn : ∀ {k : ℕ} {i : Fin k} {H H' : Grid.Diagram k}, k ≤ n → (i : ℕ) = 1 →
      H'.O = H.O * finCycle i → H'.X = H.X * finCycle i →
      Transfers (8 * n ^ 2) (pictureBound (8 * c)) H H')
    (hstab : ∀ {k : ℕ} {H : Grid.Diagram k} {H' : Grid.Diagram (k + 1)}, k + 1 ≤ n →
      H.IsStabilization H' → Transfers (21 * n ^ 2) (pictureBound (8 * c)) H H' ∧
        Transfers (21 * n ^ 2) (pictureBound (8 * c)) H' H)
    (hT : s.sheet.weight ≤ endThreshold n) :
    ∃ D' : PlaneDiagram 1,
      SimplifiesWithin (40 * n ^ 3 * (3 * (endThreshold n + n))) (pictureBound (8 * c))
        s.picture D' ∧ D'.IsTrivial := by
  have hB : pictureBound n ≤ pictureBound (8 * c) := pictureBound_mono hn
  obtain ⟨i, -, -⟩ := s.pictured
  have hpos : 1 ≤ n := by have := i.isLt; omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨D', hD', htriv⟩ := exists_isTrivial_of_descent (N := n) hB
    (fun M {k} (G : Grid.Diagram k) =>
      ∃ T : ℕ, ∃ _ : NeZero T, ∃ m : Movie M T, m.IsDisc ∧ Movie.IsGridOf G m)
    (C := 120 * n ^ 3) (fun {M k G} ⟨T, hT', m, hm, hG⟩ hk hkn => by
      obtain ⟨M', hM', T', hT'', k', m', G', hm', hG', hmoves⟩ := hm.exists_step hG hk
      refine ⟨M', hM', k', hmoves.le.2, G', ⟨T', hT'', m', hm', hG'⟩,
        ((transfers_of_movesWithin (C₁ := n + 1) (C₂ := 8 * n ^ 3)
          ((pictureBound_mono hkn).trans hB)
          (fun h h' =>
            (transfers_of_isCommutation ((pictureBound_mono (h.trans hkn)).trans hB) h').mono
              (Nat.succ_le_succ (h.trans hkn)))
          (fun h h' =>
            (transfers_of_isCyclicPermutation ((pictureBound_mono (h.trans hkn)).trans hB)
              (fun e e₁ e₂ => hturn (h.trans hkn) e e₁ e₂) h').mono
              ((Nat.mul_le_mul_right (8 * n ^ 2) (h.trans hkn)).trans_eq (by ring)))
          (fun h => hstab (h.trans hkn)) hmoves).mono ?_)⟩
      refine le_trans ?_ (endStep_cost_le hpos)
      have := Nat.mul_le_mul hkn hkn
      gcongr)
    (s.sheet.exists_movie s.isRimOf s.isSpherical s.isConnected) le_rfl s.pictured
  refine ⟨D', hD'.mono ?_ le_rfl, htriv⟩
  calc 120 * n ^ 3 * (s.sheet.weight + n) ≤ 120 * n ^ 3 * (endThreshold n + n) := by gcongr
    _ = 40 * n ^ 3 * (3 * (endThreshold n + n)) := by ring

end LowDimensionalTopology
