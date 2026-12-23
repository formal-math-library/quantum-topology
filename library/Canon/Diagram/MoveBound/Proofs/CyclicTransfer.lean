/-
The cost of a cyclic permutation of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.GridCommutation
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.KnotClause

/-!
# Transfers along cyclic permutations

Columns shifted by `b` places are reached by `b` turns by one place, or backwards by `n - b`, so by
at most half the grid number.  Rows follow by the half turn, and a cyclic permutation costs at most
`n` turns.

## Main results

* `LowDimensionalTopology.transfers_columnShift`: a shift of the columns.
* `LowDimensionalTopology.transfers_of_isCyclicPermutation`: any cyclic permutation.
-/

open Diagram Grid Grid.Diagram

namespace LowDimensionalTopology

open GridPicture GridMoves

variable {n U B : ℕ} {G G' : Grid.Diagram n}

/-- The columns shifted by `b` places. -/
private def columnShift (G : Grid.Diagram n) (b : Fin n) : Grid.Diagram n where
  O := G.O * finCycle b
  X := G.X * finCycle b
  O_ne_X i := G.O_ne_X (finCycle b i)

/-- The shifted diagram is the one with these columns. -/
private theorem columnShift_of_eq {b : Fin n} (hO : G'.O = G.O * finCycle b)
    (hX : G'.X = G.X * finCycle b) : columnShift G b = G' :=
  Grid.Diagram.ext hO.symm hX.symm

/-- Two shifts of the columns add up. -/
private theorem finCycle_mul_finCycle [NeZero n] (a b : Fin n) :
    finCycle a * finCycle b = finCycle (a + b) :=
  Equiv.ext fun i => by simp only [Equiv.Perm.mul_apply, finCycle_apply]; abel

/-- **A shift of the columns** costs the shorter way round. -/
theorem transfers_columnShift (hB : pictureBound n ≤ B)
    (hturn : ∀ {c : Fin n} {H H' : Grid.Diagram n}, (c : ℕ) = 1 → H'.O = H.O * finCycle c →
      H'.X = H.X * finCycle c → Transfers U B H H')
    {b : Fin n} (hO : G'.O = G.O * finCycle b) (hX : G'.X = G.X * finCycle b) :
    Transfers (min (b : ℕ) (n - b) * U) B G G' := by
  have : NeZero n := ⟨fun h => by subst h; exact b.elim0⟩
  have key : ∀ (k : ℕ) {b : Fin n}, (b : ℕ) = k → ∀ H, Transfers (k * U) B H (columnShift H b) := by
    intro k
    induction k with
    | zero =>
      intro b hb H
      obtain rfl : b = 0 := Fin.ext hb
      rw [show columnShift H 0 = H from Grid.Diagram.ext (Equiv.ext fun i => by simp [columnShift])
        (Equiv.ext fun i => by simp [columnShift])]
      exact Transfers.refl hB
    | succ k ih =>
      intro b hb H
      have hk : k + 1 < n := hb ▸ b.isLt
      have h₁ := hturn (c := ⟨1, by omega⟩) rfl (H := H)
        (H' := columnShift H ⟨1, by omega⟩) rfl rfl
      have h₂ := ih (b := ⟨k, by omega⟩) rfl (columnShift H ⟨1, by omega⟩)
      have hsum : (⟨1, by omega⟩ : Fin n) + ⟨k, by omega⟩ = b :=
        Fin.ext <| by
          rw [Fin.val_add, Nat.mod_eq_of_lt (show 1 + k < n by omega), hb, add_comm]
      rw [show columnShift (columnShift H ⟨1, by omega⟩) ⟨k, by omega⟩ = columnShift H b from
        Grid.Diagram.ext (by simp only [columnShift, mul_assoc, finCycle_mul_finCycle, hsum])
          (by simp only [columnShift, mul_assoc, finCycle_mul_finCycle, hsum])] at h₂
      exact (h₁.trans h₂).mono (le_of_eq (by ring))
  rcases le_total (b : ℕ) (n - b) with h | h
  · rw [min_eq_left h, ← columnShift_of_eq hO hX]
    exact key _ rfl G
  · intro D hD
    obtain ⟨i, hper, -⟩ := id hD
    have hper' := minimalPeriod_of_isCyclicPermutation (G' := G') ⟨0, b, by
      rw [hO]; simp [Equiv.ext_iff], by rw [hX]; simp [Equiv.ext_iff]⟩ hper i
    have hback : columnShift G' (-b) = G := Grid.Diagram.ext
      (by simp only [columnShift, hO, mul_assoc, finCycle_mul_finCycle, add_neg_cancel]
          exact Equiv.ext fun i => by simp)
      (by simp only [columnShift, hX, mul_assoc, finCycle_mul_finCycle, add_neg_cancel]
          exact Equiv.ext fun i => by simp)
    have hval : ((-b : Fin n) : ℕ) ≤ n - b := by
      rw [Fin.val_neg']; exact Nat.mod_le _ _
    have h' := key _ rfl G' (b := -b)
    rw [hback] at h'
    rw [min_eq_right h]
    exact ((h'.mono (Nat.mul_le_mul_right U hval)).symm hB hper') D hD

/-- A shift of the rows costs the shorter way round. -/
theorem transfers_rowShift (hB : pictureBound n ≤ B)
    (hturn : ∀ {c : Fin n} {H H' : Grid.Diagram n}, (c : ℕ) = 1 → H'.O = H.O * finCycle c →
      H'.X = H.X * finCycle c → Transfers U B H H')
    {a : Fin n} (hO : G'.O = finCycle a * G.O) (hX : G'.X = finCycle a * G.X) :
    Transfers (min (a : ℕ) (n - a) * U) B G G' := by
  have : NeZero n := ⟨fun h => by subst h; exact a.elim0⟩
  have hinv : (finCycle a)⁻¹ = finCycle (-a) := inv_eq_of_mul_eq_one_right <| by
    rw [finCycle_mul_finCycle, add_neg_cancel]
    exact Equiv.ext fun i => by simp
  refine Transfers.of_halfTurn ((transfers_columnShift hB hturn (b := -a)
    (G := G.halfTurn) (G' := G'.halfTurn) ?_ ?_).mono (Nat.mul_le_mul_right U ?_)) hB
  · simp only [halfTurn, hX, mul_inv_rev, hinv]
  · simp only [halfTurn, hO, mul_inv_rev, hinv]
  · rcases eq_or_ne (a : ℕ) 0 with h | h
    · simp [Fin.val_neg', h]
    · rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
      have := a.isLt
      omega

/-- **Any cyclic permutation** costs at most `n` turns of the columns by one place. -/
theorem transfers_of_isCyclicPermutation (hB : pictureBound n ≤ B)
    (hturn : ∀ {c : Fin n} {H H' : Grid.Diagram n}, (c : ℕ) = 1 → H'.O = H.O * finCycle c →
      H'.X = H.X * finCycle c → Transfers U B H H')
    (h : G.IsCyclicPermutation G') : Transfers (n * U) B G G' := by
  obtain ⟨a, b, hO, hX⟩ := h
  let H : Grid.Diagram n :=
    { O := finCycle a * G.O, X := finCycle a * G.X
      O_ne_X := fun i h => G.O_ne_X i ((finCycle a).injective h) }
  refine ((transfers_rowShift hB hturn (G' := H) rfl rfl).trans
    (transfers_columnShift hB hturn hO hX)).mono ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right U (by omega)

end LowDimensionalTopology
