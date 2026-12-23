/-
The cycle word: one strand across all the others.
-/
import Canon.Lemmas.Braid.StrandLayer
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The cycle word

The *cycle word* on `k + 1` strands consists of the letters `k - 1, …, 1, 0`, in this order and
all with the same exponent: the last strand passes across all the others.  The strand that
starts at the point `j < k` ends at the point `j + 1` and the strand that starts at the point `k`
ends at the point `0`, so the permutation of the strands is the rotation of the `k + 1` points,
and the permutation of the braid of the word is one cycle.

## Main definitions and statements

* `Braid.cycleWord b k`: the cycle word, with the exponent given by the flag `b`.
* `Braid.strandPerm_cycleWord`: the permutation of its strands is the rotation.
* `Braid.sameCycle_strandPerm_cycleWord`, `Braid.sameCycle_toPerm_mk_cycleWord`: the permutation
  of its strands, and of its braid, is one cycle.
-/

namespace Braid

/-- The *cycle word* on `k + 1` strands: the letters `k - 1, …, 1, 0`, in this order, all with
the exponent given by the flag. -/
def cycleWord (b : Bool) (k : ℕ) : List (Fin (k + 1 - 1) × Bool) :=
  List.ofFn fun i : Fin k => ((⟨k - 1 - i.val, by have := i.isLt; omega⟩ : Fin (k + 1 - 1)), b)

/-- The cycle word on `k + 1` strands has `k` letters. -/
@[simp]
theorem length_cycleWord (b : Bool) (k : ℕ) : (cycleWord b k).length = k :=
  List.length_ofFn

/-- The permutation of the strands of the word of the letters `j - 1, …, 1, 0` on `n` strands:
the strands that start at the points below `j` end one point higher, and the strand that starts
at the point `j` ends at the point `0`. -/
theorem strandPerm_ofFn_descending {n : ℕ} (b : Bool) {j : ℕ} (hj : j ≤ n - 1) (x : Fin n) :
    (strandPerm (List.ofFn fun i : Fin j =>
      ((⟨j - 1 - i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), b)) x).val =
      if x.val < j then x.val + 1 else if x.val = j then 0 else x.val := by
  induction j generalizing x with
  | zero =>
    rw [List.ofFn_zero, strandPerm_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ j ih =>
    have hl : (List.ofFn fun i : Fin (j + 1) =>
        ((⟨j + 1 - 1 - i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), b)) =
        ((⟨j, by omega⟩ : Fin (n - 1)), b) :: List.ofFn fun i : Fin j =>
          ((⟨j - 1 - i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), b) := by
      rw [List.ofFn_succ]
      refine congrArg₂ List.cons (Prod.ext (Fin.ext ?_) rfl) (congrArg List.ofFn (funext fun i =>
        Prod.ext (Fin.ext ?_) rfl))
      · simp only [Fin.val_zero]
        omega
      · simp only [Fin.val_succ]
        omega
    have hv := adjSwap_val (⟨j, by omega⟩ : Fin (n - 1)) x
    simp only at hv
    rw [hl, strandPerm_cons, Equiv.Perm.mul_apply, ih (by omega)]
    by_cases h1 : x.val = j
    · rw [hv, if_pos h1, if_neg (by omega), if_neg (by omega), if_pos (by omega), h1]
    · by_cases h2 : x.val = j + 1
      · rw [hv, if_neg h1, if_pos h2, if_neg (lt_irrefl j), if_pos rfl, if_neg (by omega),
          if_pos h2]
      · rw [hv, if_neg h1, if_neg h2]
        split_ifs <;> omega

/-- The permutation of the strands of the cycle word, on the numbers of the points. -/
theorem strandPerm_cycleWord_val (b : Bool) (k : ℕ) (x : Fin (k + 1)) :
    (strandPerm (cycleWord b k) x).val = if x.val < k then x.val + 1 else 0 := by
  have h := strandPerm_ofFn_descending (n := k + 1) b (j := k) le_rfl x
  have hx := x.isLt
  rw [cycleWord, h]
  split_ifs <;> omega

/-- **The permutation of the strands of the cycle word is the rotation** of the `k + 1`
points. -/
theorem strandPerm_cycleWord (b : Bool) (k : ℕ) :
    strandPerm (cycleWord b k) = finRotate (k + 1) := by
  ext x
  rw [strandPerm_cycleWord_val, coe_finRotate]
  have hx := x.isLt
  by_cases h : x = Fin.last k
  · rw [if_pos h, if_neg]
    rw [h, Fin.val_last]
    exact lt_irrefl k
  · rw [if_neg h, if_pos]
    exact lt_of_le_of_ne (Nat.lt_succ_iff.1 hx) fun e => h (Fin.ext e)

/-- The permutation of the strands of the cycle word is one cycle. -/
theorem sameCycle_strandPerm_cycleWord (b : Bool) (k : ℕ) (i j : Fin (k + 1)) :
    (strandPerm (cycleWord b k)).SameCycle i j := by
  have key : ∀ m : ℕ, ∀ x : Fin (k + 1), x.val = m →
      (strandPerm (cycleWord b k)).SameCycle 0 x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      rw [show x = 0 from Fin.ext hx]
    | succ m ih =>
      intro x hx
      have hm : m < k + 1 := by have := x.isLt; omega
      have hy : strandPerm (cycleWord b k) ⟨m, hm⟩ = x := by
        refine Fin.ext ?_
        rw [strandPerm_cycleWord_val, if_pos (by have := x.isLt; simp only; omega), hx]
      rw [← hy, Equiv.Perm.sameCycle_apply_right]
      exact ih ⟨m, hm⟩ rfl
  exact (key i.val i rfl).symm.trans (key j.val j rfl)

/-- **The permutation of the braid of the cycle word is one cycle.** -/
theorem sameCycle_toPerm_mk_cycleWord (b : Bool) (k : ℕ) (i j : Fin (k + 1)) :
    (BraidGroup.toPerm (k + 1)
      (BraidGroup.mk (k + 1) (FreeGroup.mk (cycleWord b k)))).SameCycle i j := by
  have h := sameCycle_strandPerm_cycleWord b k i j
  rwa [strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv] at h

end Braid
