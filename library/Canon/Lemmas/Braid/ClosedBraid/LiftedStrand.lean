/-
The strands of a word read on one more strand.
-/
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Lemmas.Braid.LiftLetter

/-!
# The strands of a word on one more strand

Read on one more strand, a word moves the old strands as before and leaves the new one at its place.

## Main results

* `Braid.strandPos_map_liftLetter_castSucc`, `Braid.strandPos_map_liftLetter_last`: the strands.
* `Braid.sameCycle_map_liftLetter_castSucc`, `Braid.sameCycle_map_liftLetter_last`: the cycles.
-/

namespace Braid

open ClosedBraid

variable {n : ℕ}

/-- A letter read on one more strand exchanges the same slots. -/
theorem adjSwap_liftLetter_castSucc (a : Fin (n - 1) × Bool) (k : Fin n) :
    BraidGroup.adjSwap (n + 1) (liftLetter a).1 k.castSucc =
      (BraidGroup.adjSwap n a.1 k).castSucc := by
  refine Fin.ext ?_
  by_cases h : k.val = a.1.val
  · rw [adjSwap_val_left (liftLetter a).1 (k := k.castSucc) h, Fin.val_castSucc,
      adjSwap_val_left _ h]
    rfl
  by_cases h' : k.val = a.1.val + 1
  · rw [adjSwap_val_right (liftLetter a).1 (k := k.castSucc) h', Fin.val_castSucc,
      adjSwap_val_right _ h']
    rfl
  simpa [adjSwap_val_other _ h h'] using
    adjSwap_val_other (liftLetter a).1 (k := k.castSucc) h h'

/-- A letter read on one more strand leaves the last slot. -/
theorem adjSwap_liftLetter_last (a : Fin (n - 1) × Bool) :
    BraidGroup.adjSwap (n + 1) (liftLetter a).1 (Fin.last n) = Fin.last n := by
  have := a.1.isLt
  refine Fin.ext (adjSwap_val_other _ ?_ ?_) <;> simp [liftLetter] <;> omega

/-- The permutation of a word read on one more strand, on the old slots. -/
theorem strandPerm_map_liftLetter_castSucc (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    strandPerm (w.map liftLetter) k.castSucc = (strandPerm w k).castSucc := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, strandPerm_cons, Equiv.Perm.mul_apply, adjSwap_liftLetter_castSucc,
      ih]

/-- The permutation of a word read on one more strand fixes the new slot. -/
theorem strandPerm_map_liftLetter_last (w : List (Fin (n - 1) × Bool)) :
    strandPerm (w.map liftLetter) (Fin.last n) = Fin.last n := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, strandPerm_cons, Equiv.Perm.mul_apply, adjSwap_liftLetter_last, ih]

/-- Powers of the permutation of a word read on one more strand, on the old slots. -/
theorem zpow_strandPerm_map_liftLetter_castSucc (w : List (Fin (n - 1) × Bool)) (i : ℤ) :
    ∀ k : Fin n, (strandPerm (w.map liftLetter) ^ i) k.castSucc =
      ((strandPerm w ^ i) k).castSucc := by
  have hsymm : ∀ k, (strandPerm (w.map liftLetter))⁻¹ k.castSucc =
      ((strandPerm w)⁻¹ k).castSucc := fun k => by
    rw [Equiv.Perm.inv_eq_iff_eq, strandPerm_map_liftLetter_castSucc]
    simp
  induction i using Int.induction_on with
  | zero => intro k; rfl
  | succ m ih =>
    intro k
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      strandPerm_map_liftLetter_castSucc, ih]
  | pred m ih =>
    intro k
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsymm, ih]

/-- Powers of the permutation of a word read on one more strand fix the new slot. -/
theorem zpow_strandPerm_map_liftLetter_last (w : List (Fin (n - 1) × Bool)) (i : ℤ) :
    (strandPerm (w.map liftLetter) ^ i) (Fin.last n) = Fin.last n :=
  Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (strandPerm_map_liftLetter_last w) i

/-- The strands of a word read on one more strand, at the old slots. -/
theorem strand_map_liftLetter_castSucc (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    strand (w.map liftLetter) k.castSucc t = strand w k t := by
  induction w generalizing k t with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, strand_cons, adjSwap_liftLetter_castSucc, ih]
    rfl

/-- The new strand stays in its slot. -/
theorem strand_map_liftLetter_last (w : List (Fin (n - 1) × Bool)) (t : ℝ) :
    strand (w.map liftLetter) (Fin.last n) t = (n : ℂ) := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    have := a.1.isLt
    rw [List.map_cons, strand_cons, adjSwap_liftLetter_last, ih]
    split_ifs
    · rw [halfTurn_other] <;> simp [liftLetter] <;> omega
    · rfl

/-- The old strands move away from the axis by one. -/
theorem strandPos_map_liftLetter_castSucc (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    strandPos (w.map liftLetter) k.castSucc θ =
      ((strandPos w k θ).1 + 1, (strandPos w k θ).2) := by
  simp only [strandPos, List.length_map, zpow_strandPerm_map_liftLetter_castSucc,
    strand_map_liftLetter_castSucc, pagePos, Nat.cast_add, Nat.cast_one]
  exact Prod.ext (by ring) rfl

/-- The new strand is the circle of radius one about the axis. -/
theorem strandPos_map_liftLetter_last (w : List (Fin (n - 1) × Bool)) (θ : ℝ) :
    strandPos (w.map liftLetter) (Fin.last n) θ = (1, 0) := by
  rw [strandPos, zpow_strandPerm_map_liftLetter_last, strand_map_liftLetter_last, pagePos_natCast,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

/-- Cycles of the old slots. -/
theorem sameCycle_map_liftLetter_castSucc (w : List (Fin (n - 1) × Bool)) (k l : Fin n) :
    (strandPerm (w.map liftLetter)).SameCycle k.castSucc l.castSucc ↔
      (strandPerm w).SameCycle k l :=
  exists_congr fun i => by rw [zpow_strandPerm_map_liftLetter_castSucc, Fin.castSucc_inj]

/-- The new slot is a cycle on its own. -/
theorem sameCycle_map_liftLetter_last (w : List (Fin (n - 1) × Bool)) {l : Fin (n + 1)} :
    (strandPerm (w.map liftLetter)).SameCycle (Fin.last n) l ↔ Fin.last n = l :=
  ⟨fun ⟨i, h⟩ => (zpow_strandPerm_map_liftLetter_last w i).symm.trans h,
    fun h => h ▸ Equiv.Perm.SameCycle.refl _ _⟩

/-- The lengths of the cycles of the old slots are kept. -/
theorem minimalPeriod_map_liftLetter_castSucc (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    Function.minimalPeriod (strandPerm (w.map liftLetter)) k.castSucc =
      Function.minimalPeriod (strandPerm w) k := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun i => ?_
  rw [Function.IsPeriodicPt, Function.IsPeriodicPt, Function.IsFixedPt, Function.IsFixedPt,
    Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow, ← zpow_natCast, ← zpow_natCast,
    zpow_strandPerm_map_liftLetter_castSucc, Fin.castSucc_inj]

end Braid
