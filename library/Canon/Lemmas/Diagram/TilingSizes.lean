/-
Sizes of the parts of a tiling that are asked for one after the other.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Canon.Lemmas.Diagram.TilingTests

/-!
# Sizes of the parts of a tiling

The tests for the cases of a search through tilings ask for the sizes of parts.  If a test succeeds,
then it does so for the sizes that the parts of a given tiling have.

## Main definition

* `RefinedNotions.TilingSearch.IsSizes`: what is known of the sizes.

## Main results

* `RefinedNotions.TilingSearch.IsSizes.of_ask`: a size that is asked for.
* `RefinedNotions.TilingSearch.IsSizes.of_exactly`, `RefinedNotions.TilingSearch.IsSizes.of_exceeds`,
  `RefinedNotions.TilingSearch.IsSizes.tooMany_eq_false`: conditions on several sizes.
-/

namespace RefinedNotions.TilingSearch

variable {k R c E x r M : ℕ} {s : ℕ → ℕ} {f g : ℕ → ℕ → Bool} {C : Prop}

theorem digit_or (E i v : ℕ) {a : ℕ} (ha : a ≤ 15) :
    digit (Nat.lor E (Nat.shiftLeft a (Nat.mul 4 v))) i = digit E i ||| if i = v then a else 0 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  have h15 : Nat.testBit 15 j = decide (j < 4) := Nat.testBit_two_pow_sub_one 4 j
  have ha' : ∀ m, 4 ≤ m → a.testBit m = false := fun m hm =>
    Nat.testBit_lt_two_pow (by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) hm
      omega)
  change (((E ||| (a <<< (4 * v))) >>> (4 * i)) &&& 15).testBit j =
    (((E >>> (4 * i)) &&& 15) ||| if i = v then a else 0).testBit j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, h15]
  split_ifs with h
  · subst h
    by_cases hj : j < 4
    · simp [hj]
    · simp [hj, ha' j (by omega)]
  · rcases lt_or_gt_of_ne h with h1 | h1
    · by_cases hj : j < 4
      · simp [hj, show ¬ (4 * v ≤ 4 * i + j) by omega]
      · simp [hj]
    · simp [ha' (4 * i + j - 4 * v) (by omega)]

/-- Digits of `E` are the sizes of some of the first `k` parts.  All the other parts have `x`
crossings more than there are parts, `R` of them in parts that are not among the first ones. -/
structure IsSizes (k R : ℕ) (s : ℕ → ℕ) (E x : ℕ) : Prop where
  /-- A digit is a size. -/
  digit_eq (v : ℕ) : v < k → digit E v = 0 ∨ digit E v = s v
  /-- The number of crossings in the parts whose sizes are not known. -/
  sum_eq : ∑ v ∈ Finset.range k with digit E v = 0, (s v - 1) + R = x

/-- **One of the sizes that are gone through is the right one.** -/
theorem IsSizes.of_ask {f : ℕ → ℕ → ℕ → Bool} {v : ℕ} (h : IsSizes k R s E x) (hv : v < k)
    (hs : 0 < s v) (hsc : s v ≤ c + 1) (hc : c < 15) (hf : ask c v E x f = true) :
    ∃ E' x', IsSizes k R s E' x' ∧ f (s v) E' x' = true := by
  unfold ask at hf
  cases hd : digit E v with
  | succ a =>
    rw [hd] at hf
    have h1 := (h.digit_eq v hv).resolve_left (by rw [hd]; exact Nat.succ_ne_zero a)
    refine ⟨E, x, h, ?_⟩
    rw [← h1, hd]
    exact hf
  | zero =>
    rw [hd] at hf
    have key : ∀ m : ℕ, (m.rec true fun i h => (f (Nat.succ i) (Nat.lor E
        (Nat.shiftLeft (Nat.succ i) (Nat.mul 4 v))) (Nat.sub x i)).rec false h : Bool) = true →
          ∀ i < m, f (i + 1) (Nat.lor E (Nat.shiftLeft (i + 1) (Nat.mul 4 v))) (x - i) = true := by
      intro m
      induction m with
      | zero => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
      | succ m ih =>
        intro h1 i hi
        change (f (m + 1) (Nat.lor E (Nat.shiftLeft (m + 1) (Nat.mul 4 v))) (x - m)).rec false _ =
          true at h1
        cases h2 : f (m + 1) (Nat.lor E (Nat.shiftLeft (m + 1) (Nat.mul 4 v))) (x - m) <;>
          rw [h2] at h1
        · exact absurd h1 Bool.false_ne_true
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact ih h1 i hi
          · exact h2
    have hmem : v ∈ (Finset.range k).filter fun v => digit E v = 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, hd⟩
    have hx := h.sum_eq
    rw [← Finset.add_sum_erase _ _ hmem] at hx
    have hm : s v - 1 < Nat.succ ((Nat.ble x c).rec c x) := by
      cases h1 : Nat.ble x c
      · exact Nat.lt_succ_of_le (by change s v - 1 ≤ c; omega)
      · exact Nat.lt_succ_of_le (by change s v - 1 ≤ x; omega)
    have h1 := key _ hf _ hm
    rw [Nat.sub_add_cancel hs] at h1
    have h15 : s v ≤ 15 := by omega
    have hdig : ∀ i, digit (Nat.lor E (Nat.shiftLeft (s v) (Nat.mul 4 v))) i =
        if i = v then s v else digit E i := fun i => by
      rw [digit_or E i v h15]
      split_ifs with h2
      · rw [h2, hd, Nat.zero_or]
      · exact Nat.or_zero _
    refine ⟨_, _, ⟨fun i hi => ?_, ?_⟩, h1⟩
    · rw [hdig]
      split_ifs with h2
      · exact Or.inr (h2 ▸ rfl)
      · exact h.digit_eq i hi
    · have h2 : (Finset.range k).filter (fun i => digit (Nat.lor E (Nat.shiftLeft (s v)
          (Nat.mul 4 v))) i = 0) = ((Finset.range k).filter fun v => digit E v = 0).erase v := by
        ext i
        rw [Finset.mem_filter, hdig, Finset.mem_erase, Finset.mem_filter]
        split_ifs with h2
        · exact ⟨fun h3 => absurd h3.2 hs.ne', fun h3 => absurd h2 h3.1⟩
        · exact ⟨fun h3 => ⟨h2, h3⟩, fun h3 => h3.2⟩
      rw [h2]
      omega

/-- Some parts have given sizes, or `g` decides. -/
theorem IsSizes.of_exactly (h : IsSizes k R s E x) (hc : c < 15)
    (hs : ∀ v < k, 0 < s v ∧ s v ≤ c + 1) (hg : ∀ E x, IsSizes k R s E x → g E x = true → C)
    {l : List (ℕ × ℕ)} (hl : ∀ a ∈ l, a.1 < k)
    (hf : (∀ a ∈ l, s a.1 = a.2) → ∀ E x, IsSizes k R s E x → f E x = true → C)
    (h' : exactly c g f l E x = true) : C := by
  induction l generalizing E x with
  | nil => exact hf (by simp) E x h h'
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have h0 : ask c a.1 E x (fun s E x => (Nat.beq s a.2).rec (g E x) (exactly c g f l E x)) =
      true := h'
    obtain ⟨E', x', h1, h2⟩ := h.of_ask ha (hs _ ha).1 (hs _ ha).2 hc h0
    cases h3 : Nat.beq (s a.1) a.2 <;> simp only [h3] at h2
    · exact hg E' x' h1 h2
    · refine ih h1 (fun b hb => hl b (List.mem_cons_of_mem a hb)) (fun h4 => hf fun b hb => ?_) h2
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.eq_of_beq_eq_true h3
      · exact h4 b hb

/-- Some parts have many crossings together, or `g` decides. -/
theorem IsSizes.of_exceeds (h : IsSizes k R s E x) (hc : c < 15)
    (hs : ∀ v < k, 0 < s v ∧ s v ≤ c + 1) (hg : ∀ E x, IsSizes k R s E x → g E x = true → C)
    {l : List ℕ} (hl : ∀ v ∈ l, v < k) (hr : r < (l.map s).sum → C)
    (h' : exceeds c g l r E x = true) : C := by
  induction l generalizing E x r with
  | nil => exact hg E x h h'
  | cons v l ih =>
    have hv := hl v List.mem_cons_self
    have h0 : ask c v E x (fun s E x => (Nat.ble s r).rec true (exceeds c g l (Nat.sub r s) E x)) =
      true := h'
    obtain ⟨E', x', h1, h2⟩ := h.of_ask hv (hs _ hv).1 (hs _ hv).2 hc h0
    rw [List.map_cons, List.sum_cons] at hr
    cases h3 : Nat.ble (s v) r <;> simp only [h3] at h2
    · refine hr (lt_of_lt_of_le (not_le.1 fun h4 => ?_) (Nat.le_add_right _ _))
      rw [Nat.ble_eq_true_of_le h4] at h3
      cases h3
    · have h4 := Nat.le_of_ble_eq_true h3
      exact ih h1 (fun b hb => hl b (List.mem_cons_of_mem v hb)) (fun h5 => hr (by
        change r - s v < _ at h5
        omega)) h2

/-- There are never more crossings left than the parts can have. -/
theorem IsSizes.tooMany_eq_false (hE : IsSizes k R s E x) (hs : ∀ v < k, s v ≤ c + 1) (hkM : k ≤ M)
    (hR : R ≤ c * (M - k)) : tooMany M c k E x = false := by
  have h1 : ∀ k ≤ M, k.rec M (fun i h => (digit E i).rec h fun _ _ => Nat.pred h) +
      ((Finset.range k).filter fun v => digit E v ≠ 0).card = M := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h2 := ih (by omega)
      have h3 := Finset.card_filter_le (Finset.range k) fun v => digit E v ≠ 0
      rw [Finset.card_range] at h3
      rw [Finset.range_add_one, Finset.filter_insert]
      change (digit E k).rec (k.rec M fun i h => (digit E i).rec h fun _ _ => Nat.pred h)
        (fun _ _ => Nat.pred _) + _ = M
      cases h4 : digit E k with
      | zero => simpa using h2
      | succ a =>
        rw [if_pos (Nat.succ_ne_zero a), Finset.card_insert_of_notMem (by simp)]
        change Nat.pred _ + _ = M
        rw [Nat.pred_eq_sub_one]
        omega
  have h2 := h1 k hkM
  simp only [ne_eq] at h2
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.range k) fun v => digit E v = 0
  rw [Finset.card_range] at h3
  have h4 : ∑ v ∈ Finset.range k with digit E v = 0, (s v - 1) ≤
      ((Finset.range k).filter fun v => digit E v = 0).card * c :=
    Finset.sum_le_card_nsmul _ _ _ fun v hv => by
      have := hs v (Finset.mem_range.1 (Finset.mem_filter.1 hv).1)
      omega
  have h5 := hE.sum_eq
  unfold tooMany
  rw [Nat.ble_eq_true_of_le]
  refine le_trans (le_of_eq h5.symm) ((Nat.add_le_add h4 hR).trans ?_)
  rw [Nat.mul_comm _ c, ← Nat.mul_add]
  refine Nat.mul_le_mul_left c ?_
  omega

end RefinedNotions.TilingSearch
