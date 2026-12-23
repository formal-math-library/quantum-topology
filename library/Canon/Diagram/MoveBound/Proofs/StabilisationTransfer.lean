/-
The cost of a stabilisation at any place.
-/
import Canon.Diagram.MoveBound.Proofs.Transfers
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.KnotClause
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.StabilisationWalk

/-!
# Transfers along any stabilisation

A stabilisation at any place is one next to the `X` of the split row, at most `n` commutations and
at most one turn of the columns.  So it transfers within the costs of these, in both directions.

## Main results

* `LowDimensionalTopology.transfers_of_isStabilization`: a stabilisation.
* `LowDimensionalTopology.transfers_of_isStabilization_symm`: a destabilisation.
-/

open Diagram Grid Grid.Diagram

namespace LowDimensionalTopology

open GridPicture GridMoves

variable {n B C : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram (n + 1)}

/-- **A stabilisation at any place transfers.** -/
theorem transfers_of_isStabilization (hB : pictureBound (n + 1) ≤ B)
    (hcomm : ∀ {H H' : Grid.Diagram (n + 1)}, H.IsCommutation H' → Transfers (n + 2) B H H')
    (hturn : ∀ {t : Fin (n + 1)} {H H' : Grid.Diagram (n + 1)}, (t = 1 ∨ t = Fin.last n) →
      H'.O = H.O * finCycle t → H'.X = H.X * finCycle t → Transfers (8 * (n + 1) ^ 2) B H H')
    (hsplit : ∀ {j x : Fin n} {rO rX q : Fin (n + 1)} {D : Grid.Diagram (n + 1)},
      ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) → G.X x = j →
      (q = x.castSucc ∨ q = x.succ) → G.IsSplitAt j rO rX q D → Transfers C B G D)
    (h : G.IsStabilization G') : Transfers (20 * n ^ 2 + C) B G G' := by
  obtain ⟨j, rO, rX, q, x, D, hr, hx, hq, hD, hwalk⟩ := exists_adjacent_split_walk h
  have hn : 2 ≤ n := by
    by_contra hn
    have hx' := x.is_lt
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X x (Subsingleton.elim _ _)
  have hle : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have hmul : (n + 2) * n = n ^ 2 + 2 * n := by ring
  have hsq : 8 * (n + 1) ^ 2 = 8 * n ^ 2 + 16 * n + 8 := by ring
  have h4 : 4 ≤ n ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hn 2)
  have h2n : 2 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
  refine (Transfers.trans (hsplit hr hx hq hD) ?_).mono (m := C + (20 * n ^ 2)) (by omega)
  obtain hwalk | ⟨a, b, t, H, H', hab, ht, h₁, hHH', h₂⟩ := hwalk
  · exact (transfers_of_commutesWithin hB hcomm hwalk).mono (by omega)
  · have hsum : (n + 2) * a + (n + 2) * b ≤ (n + 2) * n := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ hab
    exact (((transfers_of_commutesWithin hB hcomm h₁).trans (hturn ht hHH'.1 hHH'.2)).trans
      (transfers_of_commutesWithin hB hcomm h₂)).mono (by omega)

/-- **A destabilisation from any place transfers.** -/
theorem transfers_of_isStabilization_symm (hB : pictureBound (n + 1) ≤ B)
    (hcomm : ∀ {H H' : Grid.Diagram (n + 1)}, H.IsCommutation H' → Transfers (n + 2) B H H')
    (hturn : ∀ {t : Fin (n + 1)} {H H' : Grid.Diagram (n + 1)}, (t = 1 ∨ t = Fin.last n) →
      H'.O = H.O * finCycle t → H'.X = H.X * finCycle t → Transfers (8 * (n + 1) ^ 2) B H H')
    (hsplit : ∀ {j x : Fin n} {rO rX q : Fin (n + 1)} {D : Grid.Diagram (n + 1)},
      ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) → G.X x = j →
      (q = x.castSucc ∨ q = x.succ) → G.IsSplitAt j rO rX q D → Transfers C B G D)
    (h : G.IsStabilization G') : Transfers (20 * n ^ 2 + C) B G' G := fun D' hD' => by
  obtain ⟨j, -, -, -, -⟩ := id h
  obtain ⟨i, hper, -⟩ := id hD'
  exact ((transfers_of_isStabilization hB hcomm hturn hsplit h).symm hB
    (minimalPeriod_of_isStabilization_symm h hper j)) D' hD'

end LowDimensionalTopology
