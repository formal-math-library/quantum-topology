import Canon.Braid.Plat

/-!
# Cancelling a letter and its inverse in a plat closure: the loops

The plat closure of a braid word on `2n` strands has one loop for each pair of positions `2k`,
`2k + 1` that no letter of the word crosses: the cap and the cup of the pair then make a closed
curve without crossings. Inserting a letter and its inverse into a word destroys the loops of the
pairs that the letter crosses. This file counts them.

## Main definitions

* `Braid.platFreedPairs w i`: the number of pairs of positions that the letter `i` crosses and
  that no letter of the word `w` crosses.

## Main results

* `Braid.platClosure_loops_cancel`: the plat closure of `u ++ v` has as many loops as the plat
  closure of `u ++ (i, b) :: (i, !b) :: v` and the pairs counted by `platFreedPairs (u ++ v) i`
  together.
-/

namespace Braid

/-- The number of indices below `n` at which a Boolean predicate holds is the sum of its
indicator. -/
theorem length_filter_range_eq_sum (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ∑ k ∈ Finset.range n, if p k then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases h : p n <;> simp [h]

/-- The number of pairs of positions `2k`, `2k + 1` that a letter `i` crosses and that no letter
of the word `w` crosses: the pair of `i` and `i + 1` if `i` is even, and the two pairs of `i - 1`,
`i` and of `i + 1`, `i + 2` if `i` is odd. -/
def platFreedPairs {n : ℕ} (w : List (Fin (2 * n - 1) × Bool)) (i : Fin (2 * n - 1)) : ℕ :=
  if i.val % 2 = 0 then
    (if w.all (fun x => x.1.val + 1 != i.val && x.1.val != i.val && x.1.val != i.val + 1)
      then 1 else 0)
  else
    (if w.all (fun x => x.1.val + 1 != i.val - 1 && x.1.val != i.val - 1 && x.1.val != i.val)
      then 1 else 0) +
    (if w.all (fun x => x.1.val + 1 != i.val + 1 && x.1.val != i.val + 1 && x.1.val != i.val + 2)
      then 1 else 0)

/-- Inserting a letter and its inverse into a braid word removes from its plat closure exactly
the loops of the pairs of positions that the letter crosses: the plat closure of `u ++ v` has the
loops of the plat closure of `u ++ (i, b) :: (i, !b) :: v` and one more for each pair counted by
`platFreedPairs (u ++ v) i`. -/
theorem platClosure_loops_cancel {n : ℕ} (u v : List (Fin (2 * n - 1) × Bool))
    (i : Fin (2 * n - 1)) (b : Bool) :
    (platClosure n (u ++ v)).loops =
      (platClosure n (u ++ (i, b) :: (i, !b) :: v)).loops + platFreedPairs (u ++ v) i := by
  have hi : i.val < 2 * n - 1 := i.isLt
  -- the predicate of the pair `k` on a word, and on the letter `i`
  set A : ℕ → Bool := fun k =>
    (u ++ v).all fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1
    with hA
  set c : ℕ → Bool := fun k => i.val + 1 != 2 * k && i.val != 2 * k && i.val != 2 * k + 1
    with hc
  have hW : ∀ k, ((u ++ (i, b) :: (i, !b) :: v).all fun x =>
      x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1) = (A k && c k) := by
    intro k
    simp only [hA, hc, List.all_append, List.all_cons]
    cases u.all (fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1) <;>
      cases v.all (fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1) <;>
      cases (i.val + 1 != 2 * k && i.val != 2 * k && i.val != 2 * k + 1) <;> rfl
  have hc_false : ∀ k, c k = false ↔ i.val + 1 = 2 * k ∨ i.val = 2 * k ∨ i.val = 2 * k + 1 := by
    intro k
    simp only [hc, Bool.and_eq_false_iff, bne_eq_false_iff_eq, or_assoc]
  show ((List.range n).filter A).length =
    ((List.range n).filter fun k => (u ++ (i, b) :: (i, !b) :: v).all fun x =>
      x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1).length +
      platFreedPairs (u ++ v) i
  rw [length_filter_range_eq_sum, length_filter_range_eq_sum]
  have key : ∀ k, (if A k then 1 else 0 : ℕ) =
      (if ((u ++ (i, b) :: (i, !b) :: v).all fun x =>
        x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1) then 1 else 0) +
      (if (A k && !c k) then 1 else 0) := by
    intro k
    rw [hW k]
    cases A k <;> cases c k <;> rfl
  rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_add_distrib]
  congr 1
  unfold platFreedPairs
  by_cases hpar : i.val % 2 = 0
  · -- an even letter crosses the pair of `i` and `i + 1`
    have h2 : 2 * (i.val / 2) = i.val := by omega
    have hc0 : c (i.val / 2) = false := (hc_false _).2 (Or.inr (Or.inl h2.symm))
    have e0 : A (i.val / 2) = (u ++ v).all fun x =>
        x.1.val + 1 != i.val && x.1.val != i.val && x.1.val != i.val + 1 := by
      simp only [hA]
      rw [h2]
    rw [if_pos hpar, Finset.sum_eq_single (i.val / 2)]
    · rw [hc0, e0, Bool.not_false, Bool.and_true]
    · intro k _ hk
      have hck : c k = true := by
        rw [← Bool.not_eq_false, hc_false]
        omega
      rw [hck, Bool.not_true, Bool.and_false]
      rfl
    · intro hn
      exact absurd (Finset.mem_range.2 (by omega)) hn
  · -- an odd letter crosses the pair of `i - 1`, `i` and the pair of `i + 1`, `i + 2`
    have h2 : 2 * (i.val / 2) = i.val - 1 := by omega
    have h2' : 2 * (i.val / 2) + 1 = i.val := by omega
    have h3 : 2 * (i.val / 2 + 1) = i.val + 1 := by omega
    have h3' : 2 * (i.val / 2 + 1) + 1 = i.val + 2 := by omega
    have hc0 : c (i.val / 2) = false := (hc_false _).2 (Or.inr (Or.inr h2'.symm))
    have hc1 : c (i.val / 2 + 1) = false := (hc_false _).2 (Or.inl h3.symm)
    have e0 : A (i.val / 2) = (u ++ v).all fun x =>
        x.1.val + 1 != i.val - 1 && x.1.val != i.val - 1 && x.1.val != i.val := by
      simp only [hA]
      rw [h2', h2]
    have e1 : A (i.val / 2 + 1) = (u ++ v).all fun x =>
        x.1.val + 1 != i.val + 1 && x.1.val != i.val + 1 && x.1.val != i.val + 2 := by
      simp only [hA]
      rw [h3', h3]
    rw [if_neg hpar, Finset.sum_eq_add (i.val / 2) (i.val / 2 + 1) (by omega)]
    · rw [hc0, hc1, e0, e1, Bool.not_false, Bool.and_true, Bool.and_true]
    · intro k _ hk
      have hck : c k = true := by
        rw [← Bool.not_eq_false, hc_false]
        omega
      rw [hck, Bool.not_true, Bool.and_false]
      rfl
    · intro hn
      exact absurd (Finset.mem_range.2 (by omega)) hn
    · intro hn
      exact absurd (Finset.mem_range.2 (by omega)) hn

end Braid
