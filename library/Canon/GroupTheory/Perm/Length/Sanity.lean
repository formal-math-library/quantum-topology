/-
Tests for the wordLength function of the symmetric group and its longest element.
-/
import Canon.GroupTheory.Perm.Length
import Canon.Lemmas.Garside.Inversion
import Canon.Topology.Knot.Braid.Permutation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Interval.Finset.Fin

/-!
# Tests for the wordLength of a permutation

The wordLength is the number of inversions; a word of least wordLength exists; the identity is the only
permutation of length `0` and the elementary transpositions have length `1`; multiplying by an
elementary transposition changes the wordLength by exactly one; the sign is `(-1) ^ ℓ(w)`; the values
on the six permutations of three points; the longest element is the order-reversing permutation,
of length `(n + 1) * n / 2`, and no other permutation is longest.
-/

namespace Equiv.Perm.LengthSanity

open Garside.Perm

variable {n : ℕ}

/-- The elementary transposition `s_i` sends `i` to `i + 1`. -/
theorem elementaryTransposition_castSucc (i : Fin n) :
    elementaryTransposition i i.castSucc = i.succ := by
  simp [elementaryTransposition]

/-- The elementary transposition `s_i` sends `i + 1` to `i`. -/
theorem elementaryTransposition_succ (i : Fin n) :
    elementaryTransposition i i.succ = i.castSucc := by
  simp [elementaryTransposition]

/-- The elementary transposition `s_i` fixes the points other than `i` and `i + 1`. -/
theorem elementaryTransposition_of_ne (i : Fin n) (a : Fin (n + 1)) (h1 : a ≠ i.castSucc)
    (h2 : a ≠ i.succ) : elementaryTransposition i a = a := by
  simp [elementaryTransposition, swap_apply_of_ne_of_ne h1 h2]

/-- The product of the elementary transpositions of a word is the permutation of the word. -/
theorem prod_map_elementaryTransposition (l : List (Fin n)) :
    (l.map elementaryTransposition).prod = wordPerm l := rfl

/-- A product of `m` elementary transpositions has wordLength at most `m`. -/
theorem wordLength_prod_le (l : List (Fin n)) :
    wordLength (l.map elementaryTransposition).prod ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, rfl⟩

/-- The wordLength of a permutation is its number of inversions. -/
theorem wordLength_eq_invCount (w : Perm (Fin (n + 1))) : wordLength w = invCount w := by
  obtain ⟨l, hl, hr⟩ := exists_isReduced w
  refine le_antisymm ?_ ?_
  · have h := wordLength_prod_le l
    rw [prod_map_elementaryTransposition, hl] at h
    exact h.trans (by rw [← hl]; exact hr.ge)
  · refine le_csInf ⟨l.length, l, rfl, hl⟩ ?_
    rintro m ⟨l', rfl, hl'⟩
    rw [← hl']
    exact invCount_wordPerm_le l'

/-- The wordLength of `w` is the number of pairs `a < b` of points with `w b < w a`. -/
theorem wordLength_eq_card (w : Perm (Fin (n + 1))) :
    wordLength w = (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
      p.1 < p.2 ∧ w p.2 < w p.1).card :=
  wordLength_eq_invCount w

/-- The length of a permutation as a product of elementary transpositions is the number
`Equiv.Perm.length` of its inversions, the length used for the permutation braids. -/
theorem wordLength_eq_length (w : Perm (Fin (n + 1))) : wordLength w = Equiv.Perm.length w :=
  wordLength_eq_invCount w

/-- Every permutation has a reduced word presentation: it is a product of exactly `ℓ(w)`
elementary transpositions. -/
theorem exists_prod_eq (w : Perm (Fin (n + 1))) :
    ∃ l : List (Fin n), l.length = wordLength w ∧ (l.map elementaryTransposition).prod = w := by
  obtain ⟨l, hl, hr⟩ := exists_isReduced w
  exact ⟨l, by rw [wordLength_eq_invCount, ← hl]; exact hr.symm, hl⟩

/-- The identity has length `0`. -/
theorem wordLength_one : wordLength (1 : Perm (Fin (n + 1))) = 0 := by
  rw [wordLength_eq_invCount, invCount_one]

/-- Only the identity has length `0`. -/
theorem wordLength_eq_zero_iff (w : Perm (Fin (n + 1))) : wordLength w = 0 ↔ w = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ wordLength_one⟩
  obtain ⟨l, hl, rfl⟩ := exists_prod_eq w
  rw [h, List.length_eq_zero_iff] at hl
  simp [hl]

/-- An elementary transposition has length `1`. -/
theorem wordLength_elementaryTransposition (i : Fin n) : wordLength (elementaryTransposition i) = 1 := by
  have h := invCount_mul_adjSwap_of_lt (v := 1) (i := i) (by simp)
  rw [wordLength_eq_invCount]
  simpa [elementaryTransposition, adjSwap] using h

/-- Multiplying by an elementary transposition on the right changes the wordLength by one: it grows
if `w i < w (i + 1)` and drops otherwise. -/
theorem wordLength_mul_elementaryTransposition (w : Perm (Fin (n + 1))) (i : Fin n) :
    (w i.castSucc < w i.succ ∧ wordLength (w * elementaryTransposition i) = wordLength w + 1) ∨
      (w i.succ < w i.castSucc ∧ wordLength (w * elementaryTransposition i) + 1 = wordLength w) := by
  rw [wordLength_eq_invCount, wordLength_eq_invCount]
  rcases lt_trichotomy (w i.castSucc) (w i.succ) with h | h | h
  · exact Or.inl ⟨h, invCount_mul_adjSwap_of_lt h⟩
  · simp [Fin.ext_iff] at h
  · exact Or.inr ⟨h, invCount_mul_adjSwap_of_gt h⟩

/-- A permutation and its inverse have the same length. -/
theorem wordLength_inv (w : Perm (Fin (n + 1))) : wordLength w⁻¹ = wordLength w := by
  rw [wordLength_eq_invCount, wordLength_eq_invCount, invCount_inv]

/-- The wordLength is subadditive. -/
theorem wordLength_mul_le (v w : Perm (Fin (n + 1))) : wordLength (v * w) ≤ wordLength v + wordLength w := by
  simp only [wordLength_eq_invCount]
  exact invCount_mul_le v w

/-- The sign of a permutation is `(-1) ^ ℓ(w)`. -/
theorem sign_eq_neg_one_pow_wordLength (w : Perm (Fin (n + 1))) : sign w = (-1) ^ wordLength w := by
  obtain ⟨l, hl, rfl⟩ := exists_prod_eq w
  rw [← hl]
  clear hl
  induction l with
  | nil => simp
  | cons i l ih =>
    have hne : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
    simp [pow_succ', ih, elementaryTransposition, sign_swap hne]

/-- In the symmetric group on three points, the transposition of the two outer points is
`s_0 s_1 s_0`. -/
theorem swap_zero_two_eq :
    (swap 0 2 : Perm (Fin 3)) = elementaryTransposition 0 * elementaryTransposition 1 *
      elementaryTransposition 0 := by
  decide

/-- In the symmetric group on three points, the transposition of the two outer points has
length `3`. -/
theorem wordLength_swap_zero_two : wordLength (swap 0 2 : Perm (Fin 3)) = 3 := by
  rw [wordLength_eq_invCount]
  decide

/-- In the symmetric group on three points, the product `s_0 s_1` has length `2`. -/
theorem wordLength_mul_three :
    wordLength (elementaryTransposition 0 * elementaryTransposition 1 : Perm (Fin 3)) = 2 := by
  rw [wordLength_eq_invCount]
  decide

/-- In the symmetric group on three points, the product `s_1 s_0` has length `2`. -/
theorem wordLength_mul_three' :
    wordLength (elementaryTransposition 1 * elementaryTransposition 0 : Perm (Fin 3)) = 2 := by
  rw [wordLength_eq_invCount]
  decide

/-- The product `s_0 s_0` is the identity and has length `0`, not `2`. -/
theorem wordLength_mul_self (i : Fin n) :
    wordLength (elementaryTransposition i * elementaryTransposition i) = 0 := by
  rw [wordLength_eq_zero_iff]
  simp [elementaryTransposition]

/-- The number of pairs `a < b` of the points `0, …, n`. -/
theorem card_filter_lt :
    (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card =
      (n + 1) * n / 2 := by
  have h1 : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card =
      ∑ b : Fin (n + 1), (b : ℕ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.card_filter, ← Fin.card_Iio b]
    congr 1
    ext a
    simp
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => i) (n + 1), Finset.sum_range_id]
  simp

/-- No permutation of the points `0, …, n` is longer than `(n + 1) * n / 2`. -/
theorem wordLength_le (w : Perm (Fin (n + 1))) : wordLength w ≤ (n + 1) * n / 2 := by
  rw [wordLength_eq_card, ← card_filter_lt]
  exact Finset.card_le_card fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1

/-- The order-reversing permutation has length `(n + 1) * n / 2`. -/
theorem wordLength_revPerm : wordLength (Fin.revPerm : Perm (Fin (n + 1))) = (n + 1) * n / 2 := by
  rw [wordLength_eq_card, ← card_filter_lt]
  congr 1
  ext p
  simp

/-- A permutation of length `(n + 1) * n / 2` reverses the order. -/
theorem eq_revPerm_of_wordLength_eq (w : Perm (Fin (n + 1))) (h : wordLength w = (n + 1) * n / 2) :
    w = Fin.revPerm := by
  rw [wordLength_eq_card, ← card_filter_lt] at h
  have hsub : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ w p.2 < w p.1) ⊆
      Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 := fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1
  have heq := Finset.eq_of_subset_of_card_le hsub h.ge
  have hanti : ∀ a b : Fin (n + 1), a < b → w b < w a := fun a b hab => by
    have hmem : (a, b) ∈ Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 := by
      simpa using hab
    rw [← heq] at hmem
    simpa using (Finset.mem_filter.1 hmem).2.2
  have hmono : StrictMono fun a => w (Fin.rev a) := fun a b hab =>
    hanti _ _ (Fin.rev_lt_rev.2 hab)
  ext a
  have := congrFun hmono.eq_id (Fin.rev a)
  simp only [Fin.rev_rev, id_eq] at this
  rw [this]
  rfl

/-- The order-reversing permutation is the longest element. -/
theorem isLongestElement_revPerm : IsLongestElement (Fin.revPerm : Perm (Fin (n + 1))) :=
  fun v => (wordLength_le v).trans wordLength_revPerm.ge

/-- The longest element is the order-reversing permutation, and no other. -/
theorem isLongestElement_iff (w : Perm (Fin (n + 1))) : IsLongestElement w ↔ w = Fin.revPerm := by
  refine ⟨fun h => eq_revPerm_of_wordLength_eq w ?_, fun h => h ▸ isLongestElement_revPerm⟩
  exact le_antisymm (wordLength_le w) (wordLength_revPerm.symm.trans_le (h Fin.revPerm))

/-- Exactly one permutation is the longest element. -/
theorem existsUnique_isLongestElement : ∃! w : Perm (Fin (n + 1)), IsLongestElement w :=
  ⟨Fin.revPerm, isLongestElement_revPerm, fun w hw => (isLongestElement_iff w).1 hw⟩

/-- The longest element has length `(n + 1) * n / 2`, the number of pairs of points. -/
theorem wordLength_eq_of_isLongestElement {w : Perm (Fin (n + 1))} (h : IsLongestElement w) :
    wordLength w = (n + 1) * n / 2 := by
  rw [(isLongestElement_iff w).1 h, wordLength_revPerm]

/-- On three points the transposition of the two outer points, `s_0 s_1 s_0`, is the longest
element. -/
theorem isLongestElement_swap_zero_two : IsLongestElement (swap 0 2 : Perm (Fin 3)) := by
  rw [isLongestElement_iff]
  decide

/-- On three points the elementary transposition `s_0` is not the longest element. -/
theorem not_isLongestElement_elementaryTransposition :
    ¬ IsLongestElement (elementaryTransposition 0 : Perm (Fin 3)) := by
  rw [isLongestElement_iff]
  decide

/-- On two points the identity is not the longest element. -/
theorem not_isLongestElement_one : ¬ IsLongestElement (1 : Perm (Fin 2)) := by
  rw [isLongestElement_iff]
  decide

/-- On one point the identity is the longest element. -/
theorem isLongestElement_one : IsLongestElement (1 : Perm (Fin 1)) := by
  rw [isLongestElement_iff]
  decide

/-- On two or more points the identity is not the longest element. -/
theorem not_isLongestElement_one_of_pos (hn : 0 < n) :
    ¬ IsLongestElement (1 : Perm (Fin (n + 1))) := by
  intro h
  have h1 := wordLength_eq_of_isLongestElement h
  rw [wordLength_one] at h1
  have h2 : 1 * 2 ≤ (n + 1) * n := by
    have := Nat.mul_le_mul (by omega : 2 ≤ n + 1) hn
    omega
  have h3 : 1 ≤ (n + 1) * n / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 h2
  omega

end Equiv.Perm.LengthSanity
