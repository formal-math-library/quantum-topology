/-
Where a strand of a braid word returns to its slot, the map of the word is the identity near it.
-/
import Canon.Lemmas.Braid.StrandRigid

/-!
# The map of a word near a returning strand

A letter turns a strand that it moves by a half turn and moves it to a neighbouring slot, so the
number of half turns of a strand has the parity of the difference of its last and first slots.
Hence an iterate of the map of a word that brings a strand back is the identity near its slot.

## Main results

* `Braid.exp_turnSum_length`: the rotation of a strand over the whole word.
* `Braid.Straighten.iterate_wordMap_natCast_add`: the iterate near a slot of a returning strand.
-/

namespace Braid

variable {n : ℕ}

/-- The rotation of the strand from `k` over the whole word is `(-1)` to the power of the two
slots at its ends. -/
theorem exp_turnSum_length (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    Complex.exp ((turnSum w k w.length : ℂ) * Complex.I) =
      (-1) ^ (k.val + (strandPerm w k).val) := by
  induction w generalizing k with
  | nil => simp [← two_mul, pow_mul]
  | cons a w ih =>
    have h1 : (1 : ℝ) ≤ ((a :: w).length : ℕ) := by simp
    have h2 : (((a :: w).length : ℕ) : ℝ) - 1 = (w.length : ℕ) := by simp
    rw [turnSum_cons, h2, Complex.ofReal_add, add_mul, Complex.exp_add, ih, strandPerm_cons,
      Equiv.Perm.mul_apply]
    obtain ⟨i, b⟩ := a
    let p : Fin n := ⟨i.val, by omega⟩
    let q : Fin n := ⟨i.val + 1, by omega⟩
    have hsw : BraidGroup.adjSwap n i k = Equiv.swap p q k := rfl
    set v := (strandPerm w (BraidGroup.adjSwap n i k)).val
    by_cases hk : k.val = i.val ∨ k.val = i.val + 1
    · have hπ : Complex.exp ((turnAngle b ((((i, b) :: w).length : ℕ) : ℝ) : ℂ) * Complex.I) =
          -1 := by
        cases b
        · rw [turnAngle_false_of_one_le h1, Complex.exp_pi_mul_I]
        · rw [turnAngle_true_of_one_le h1, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
            Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [if_pos hk, hπ, hsw]
      rcases hk with hk | hk
      · obtain rfl : k = p := Fin.ext hk
        rw [Equiv.swap_apply_left]
        change -1 * (-1 : ℂ) ^ (i.val + 1 + v) = (-1) ^ (i.val + v)
        rw [add_right_comm, pow_succ]
        ring
      · obtain rfl : k = q := Fin.ext hk
        rw [Equiv.swap_apply_right]
        change -1 * (-1 : ℂ) ^ (i.val + v) = (-1) ^ (i.val + 1 + v)
        rw [add_right_comm, pow_succ]
        ring
    · have hp : k ≠ p := fun h => hk (Or.inl (congrArg Fin.val h))
      have hq : k ≠ q := fun h => hk (Or.inr (congrArg Fin.val h))
      rw [if_neg hk, hsw, Equiv.swap_apply_of_ne_of_ne hp hq]
      simp

namespace Straighten

/-- The map of the whole word near a slot, in coordinates turned by the parity of the slot. -/
theorem wordMap_length_natCast_add (w : List (Fin (n - 1) × Bool)) (k : Fin n) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 8) :
    wordMap w w.length ((k.val : ℂ) + (-1) ^ k.val * z) =
      ((strandPerm w k).val : ℂ) + (-1) ^ (strandPerm w k).val * z := by
  have hn : ‖(-1 : ℂ) ^ k.val * z‖ ≤ 1 / 8 := by simpa using hz
  rw [wordMap_natCast_add w k _ hn, strand_length, exp_turnSum_length, pow_add, ← mul_assoc,
    mul_comm ((-1 : ℂ) ^ k.val), mul_assoc ((-1 : ℂ) ^ (strandPerm w k).val), ← mul_pow]
  simp

/-- The iterates of the map of the whole word near a slot. -/
theorem iterate_wordMap_length_natCast_add (w : List (Fin (n - 1) × Bool)) (N : ℕ) (k : Fin n)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    (wordMap w w.length)^[N] ((k.val : ℂ) + (-1) ^ k.val * z) =
      ((((strandPerm w)^[N] k).val : ℕ) : ℂ) + (-1) ^ ((strandPerm w)^[N] k).val * z := by
  induction N generalizing k with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply, wordMap_length_natCast_add w k hz, ih,
      ← Function.iterate_succ_apply]

/-- **A returning strand.**  If the strand from `k` is back in the slot `k` after `N` runs through
the word, the `N`-th iterate of the map of the word is the identity near `k`. -/
theorem iterate_wordMap_natCast_add (w : List (Fin (n - 1) × Bool)) {k : Fin n} {N : ℕ}
    (hN : (strandPerm w)^[N] k = k) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    (wordMap w w.length)^[N] ((k.val : ℂ) + z) = (k.val : ℂ) + z := by
  have h := iterate_wordMap_length_natCast_add w N k (z := (-1 : ℂ) ^ k.val * z) (by simpa using hz)
  rwa [hN, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h

end Straighten

end Braid
