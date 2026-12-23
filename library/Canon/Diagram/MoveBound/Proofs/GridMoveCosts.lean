/-
The costs of turns, cyclic permutations and stabilisations of pictured grid diagrams.
-/
import Canon.Diagram.MoveBound.Proofs.CyclicTransfer
import Canon.Diagram.MoveBound.Proofs.GridCommutation
import Canon.Diagram.MoveBound.Proofs.SplitTransfer
import Canon.Diagram.MoveBound.Proofs.StabilisationTransfer
import Canon.Diagram.MoveBound.Proofs.UnitTurn

/-!
# The costs of grid moves

Within a bound on the crossings that serves for pictures of grid number `n` and of grid number
three, a grid move between grid numbers at most `n` costs a fixed polynomial in `n`.

## Main results

* `LowDimensionalTopology.transfers_unitTurn_le`: a unit turn costs at most `8 n ^ 2` steps.
* `LowDimensionalTopology.transfers_cyclicPermutation_le`: a cyclic permutation at most `8 n ^ 3`.
* `LowDimensionalTopology.transfers_stabilization_le`: a stabilisation, read either way, at most `21 n ^ 2`.
-/

namespace LowDimensionalTopology

open GridPicture GridMoves

variable {n k B : ℕ}

/-- A bound for a smaller grid number serves for a larger. -/
theorem mul_sq_le_mul_sq {a : ℕ} (h : k ≤ n) : a * k ^ 2 ≤ a * n ^ 2 :=
  Nat.mul_le_mul_left a (Nat.pow_le_pow_left h 2)

/-- A unit turn of the columns at grid number `k` costs at most `8 k ^ 2` steps. -/
theorem transfers_unitTurn_le (hB₃ : pictureBound 3 ≤ B) (hB : pictureBound k ≤ B) {i : Fin k}
    {H H' : Grid.Diagram k} (hi : (i : ℕ) = 1) (hO : H'.O = H.O * finCycle i)
    (hX : H'.X = H.X * finCycle i) : Transfers (8 * k ^ 2) B H H' := by
  refine transfers_unitTurn (C := 1) hB (fun _ => hB₃) (by norm_num) ?_ hi hO hX
  intro _ G j x rO rX q E hr hx hq hE
  have hfor := transfers_of_isSplitAt hB₃ hr hx hq hE
  refine ⟨hfor, fun D hD => ?_⟩
  obtain ⟨i', hper, -⟩ := id hD
  exact (hfor.symm hB₃ (minimalPeriod_of_isStabilization_symm
    ⟨j, q, rO, rX, hr, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2⟩ hper j)) D hD

/-- A cyclic permutation at grid number at most `n` costs at most `8 n ^ 3` steps. -/
theorem transfers_cyclicPermutation_le (hB₃ : pictureBound 3 ≤ B) (hB : pictureBound n ≤ B)
    {H H' : Grid.Diagram k} (hk : k ≤ n) (h : H.IsCyclicPermutation H') :
    Transfers (8 * n ^ 3) B H H' :=
  have hBk := (pictureBound_mono hk).trans hB
  (transfers_of_isCyclicPermutation (U := 8 * k ^ 2) hBk
    (fun hi hO hX => transfers_unitTurn_le hB₃ hBk hi hO hX) h).mono (by
      calc k * (8 * k ^ 2) = 8 * k ^ 3 := by ring
        _ ≤ 8 * n ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 3))

/-- A stabilisation within grid number `n`, read either way, costs at most `21 n ^ 2` steps. -/
theorem transfers_stabilization_le (hB₃ : pictureBound 3 ≤ B) (hB : pictureBound n ≤ B)
    {H : Grid.Diagram k} {H' : Grid.Diagram (k + 1)} (hk : k + 1 ≤ n)
    (h : H.IsStabilization H') :
    Transfers (21 * n ^ 2) B H H' ∧ Transfers (21 * n ^ 2) B H' H := by
  have hBk := (pictureBound_mono hk).trans hB
  have hlast : ∀ {t : Fin (k + 1)} {E E' : Grid.Diagram (k + 1)}, (t = 1 ∨ t = Fin.last k) →
      E'.O = E.O * finCycle t → E'.X = E.X * finCycle t →
      Transfers (8 * (k + 1) ^ 2) B E E' := fun {t E E'} ht hO hX => by
    refine (transfers_columnShift (U := 8 * (k + 1) ^ 2) hBk
      (fun hi hO hX => transfers_unitTurn_le hB₃ hBk hi hO hX) hO hX).mono ?_
    refine (Nat.mul_le_mul_right _ (show min (t : ℕ) (k + 1 - t) ≤ 1 from ?_)).trans (one_mul _).le
    rcases ht with rfl | rfl
    · refine (min_le_left _ _).trans ?_
      rw [Fin.val_one']; exact Nat.mod_le _ _
    · exact (min_le_right _ _).trans (by simp)
  have hsplit : ∀ {j x : Fin k} {rO rX q : Fin (k + 1)} {E : Grid.Diagram (k + 1)},
      ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) → H.X x = j →
      (q = x.castSucc ∨ q = x.succ) → H.IsSplitAt j rO rX q E → Transfers 1 B H E :=
    fun hr hx hq hE => transfers_of_isSplitAt hBk hr hx hq hE
  have hC : 20 * k ^ 2 + 1 ≤ 21 * n ^ 2 := by
    have := mul_sq_le_mul_sq (a := 20) (show k ≤ n by omega)
    have := Nat.one_le_pow 2 n (by omega)
    omega
  exact ⟨(transfers_of_isStabilization (C := 1) hBk (fun h => transfers_of_isCommutation hBk h)
      hlast hsplit h).mono hC,
    (transfers_of_isStabilization_symm (C := 1) hBk (fun h => transfers_of_isCommutation hBk h)
      hlast hsplit h).mono hC⟩

end LowDimensionalTopology
