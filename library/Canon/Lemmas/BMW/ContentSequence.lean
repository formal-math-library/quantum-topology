/-
Sequences of contents of the Jucys–Murphy elements of a module of a Hecke algebra.
-/
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# Content sequences

The exponents of the joint eigenvalues of the Jucys–Murphy elements of a module of a Hecke algebra
on `m` strands are closed under exchanges of neighbours which differ by at least two and satisfy
three further rules. It follows that along such a sequence each content is addable to the shape of
the contents before it, that a removable content can be moved to the end of the shape, and that a
content `-j` which occurs can be moved to a chain `0, -1, …, -j` at the beginning. If every
sequence ends with `-j < 0`, then either `-j - 1` occurs as well or there are `j + 1` contents.

## Main results

* `BMW.ContentSystem.addable`: every content is addable.
* `BMW.ContentSystem.exists_chain`: the chain at the beginning.
* `BMW.ContentSystem.exists_chain_of_last`: the dichotomy.
-/

namespace BMW

/-- The number of occurrences of a value among the first `k` terms. -/
def tally (c : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | k + 1, z => tally c k z + if c k = z then 1 else 0

/-- The content `z` is addable to a shape with `n` boxes on each diagonal. -/
def IsAddable (n : ℤ → ℤ) (z : ℤ) : Prop :=
  n (z - 1) = n z + (if 0 < z then 1 else 0) ∧ n (z + 1) = n z + (if z < 0 then 1 else 0)

/-- The content `z` is removable from a shape with `n` boxes on each diagonal. -/
def IsRemovable (n : ℤ → ℤ) (z : ℤ) : Prop :=
  0 < n z ∧ n (z - 1) + 1 = n z + (if 0 < z then 1 else 0) ∧
    n (z + 1) + 1 = n z + (if z < 0 then 1 else 0)

/-- The rules of the content sequences of a module of a Hecke algebra on `m` strands. -/
structure ContentSystem (m : ℕ) (P : (ℕ → ℤ) → Prop) : Prop where
  first : ∀ {c}, P c → 0 < m → c 0 = 0
  second : ∀ {c}, P c → 1 < m → c 1 ≠ c 0
  exchange : ∀ {c i}, P c → i + 1 < m → 2 ≤ |c i - c (i + 1)| → P (c ∘ Equiv.swap i (i + 1))
  double : ∀ {c i}, P c → i + 2 < m → c (i + 1) = c (i + 2) → |c i - c (i + 1)| = 1 →
    P (c ∘ Equiv.swap i (i + 1))
  braid : ∀ {c i}, P c → i + 2 < m → c i = c (i + 2) → |c i - c (i + 1)| = 1 →
    P (c ∘ Equiv.swap i (i + 1)) ∨ P (c ∘ Equiv.swap (i + 1) (i + 2))

/-- A tally is not negative. -/
theorem tally_nonneg (c : ℕ → ℤ) : ∀ k z, 0 ≤ tally c k z
  | 0, _ => le_rfl
  | k + 1, z => by
    have := tally_nonneg c k z
    simp only [tally]
    split_ifs <;> omega

/-- A tally depends only on the terms counted. -/
theorem tally_congr {c c' : ℕ → ℤ} : ∀ {k}, (∀ i < k, c i = c' i) → tally c k = tally c' k
  | 0, _ => rfl
  | k + 1, h => by
    funext z
    simp only [tally, tally_congr (c := c) (c' := c') (k := k) fun i hi => h i (by omega),
      h k (by omega)]

/-- A term is counted by the tallies after it. -/
theorem tally_pos (c : ℕ → ℤ) {i : ℕ} : ∀ {k}, i < k → 0 < tally c k (c i)
  | k + 1, h => by
    have := tally_nonneg c k (c i)
    simp only [tally]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with rfl | h
    · simp only [if_true]; omega
    · have := tally_pos c h
      split_ifs <;> omega

/-- An exchange does not change the tallies before it. -/
theorem tally_swap_eq {c : ℕ → ℤ} {i k : ℕ} (hk : k ≤ i) :
    tally (c ∘ Equiv.swap i (i + 1)) k = tally c k :=
  tally_congr fun l hl => by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

section Shape

variable {n : ℤ → ℤ} {a b : ℤ}

/-- Two addable contents do not differ by one. -/
theorem IsAddable.not_adjacent (ha : IsAddable n a) (hb : IsAddable n b) : |a - b| ≠ 1 := by
  intro h
  unfold IsAddable at ha hb
  rcases (abs_eq one_pos.le).1 h with h | h
  · obtain rfl : a = b + 1 := by omega
    simp only [add_sub_cancel_right] at ha
    split_ifs at * <;> omega
  · obtain rfl : b = a + 1 := by omega
    simp only [add_sub_cancel_right] at hb
    split_ifs at * <;> omega

/-- A content is not addable again right after it has been added. -/
theorem IsAddable.not_again (ha : IsAddable n a)
    (ha' : IsAddable (fun z => n z + if a = z then 1 else 0) a) : False := by
  unfold IsAddable at ha ha'
  simp only [if_true, show ¬ a = a - 1 by omega, show ¬ a = a + 1 by omega, if_false] at ha'
  omega

/-- A box far away does not change whether a content is addable. -/
theorem IsAddable.of_far (hfar : 2 ≤ |a - b|) :
    IsAddable (fun z => n z + if a = z then 1 else 0) b ↔ IsAddable n b := by
  have h : a ≠ b ∧ a ≠ b - 1 ∧ a ≠ b + 1 := by
    rw [le_abs] at hfar
    omega
  simp [IsAddable, h.1, h.2.1, h.2.2]

/-- A content which can be added last and one which can be removed are far apart. -/
theorem IsAddable.far_of_removable (ha : IsAddable n a) (hab : a ≠ b)
    (hb : IsRemovable (fun z => n z + if a = z then 1 else 0) b) :
    2 ≤ |a - b| ∧ IsRemovable n b := by
  unfold IsAddable at ha
  unfold IsRemovable at hb ⊢
  simp only at hb
  have h : a ≠ b - 1 ∧ a ≠ b + 1 := by
    constructor <;> rintro rfl <;>
      simp only [sub_add_cancel, add_sub_cancel_right] at ha <;> split_ifs at * <;> omega
  refine ⟨?_, by simpa [hab, h.1, h.2] using hb⟩
  rcases le_total a b with h' | h'
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

end Shape

/-- The inequalities between neighbouring diagonals of a shape built by addable contents. -/
theorem tally_shape {c : ℕ → ℤ} : ∀ {k}, (∀ i < k, IsAddable (tally c i) (c i)) → ∀ z,
    (0 ≤ z → tally c k (z + 1) ≤ tally c k z ∧ tally c k z ≤ tally c k (z + 1) + 1) ∧
    (z ≤ 0 → tally c k (z - 1) ≤ tally c k z ∧ tally c k z ≤ tally c k (z - 1) + 1)
  | 0, _, z => by simp [tally]
  | k + 1, h, z => by
    have ih := tally_shape (c := c) (k := k) (fun i hi => h i (by omega)) z
    have hk := h k (by omega)
    obtain ⟨e, he⟩ : ∃ e, c k = e := ⟨_, rfl⟩
    simp only [IsAddable, tally, he] at hk ⊢
    by_cases h0 : e = z
    · subst h0
      split_ifs at * <;> omega
    by_cases h1 : e = z + 1
    · subst h1
      simp only [add_sub_cancel_right] at hk
      split_ifs at * <;> omega
    by_cases h2 : e = z - 1
    · subst h2
      simp only [sub_add_cancel] at hk
      split_ifs at * <;> omega
    split_ifs at * <;> omega

/-- A shape built by addable contents has nothing far from the main diagonal. -/
theorem tally_eq_zero {c : ℕ → ℤ} : ∀ {k}, (∀ i < k, IsAddable (tally c i) (c i)) →
    ∀ z : ℤ, (k : ℤ) ≤ |z| → tally c k z = 0
  | 0, _, _, _ => rfl
  | k + 1, h, z, hz => by
    have ih := tally_eq_zero (c := c) (k := k) (fun i hi => h i (by omega))
    have hk := h k (by omega)
    push_cast at hz
    have h0 := ih z (by omega)
    simp only [tally, h0, zero_add, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro rfl
    unfold IsAddable at hk
    have hn := tally_nonneg c k
    rcases le_total (c k) 0 with hc | hc
    · rw [abs_of_nonpos hc] at hz
      have h1 := ih (c k + 1) (by rcases le_total (c k + 1) 0 with h | h <;>
        [rw [abs_of_nonpos h]; rw [abs_of_nonneg h]] <;> omega)
      split_ifs at hk <;> omega
    · rw [abs_of_nonneg hc] at hz
      have h1 := ih (c k - 1) (by rw [abs_of_nonneg (by omega)]; omega)
      split_ifs at hk <;> omega

namespace ContentSystem

variable {m : ℕ} {P : (ℕ → ℤ) → Prop}

/-- A removable content moves to the end of the shape, given that contents are addable. -/
theorem exists_move (hP : ContentSystem m P) : ∀ l ≤ m,
    (∀ i < l, ∀ c, P c → IsAddable (tally c i) (c i)) →
    ∀ c, P c → ∀ b, IsRemovable (tally c l) b →
      ∃ c', P c' ∧ (∀ i, l ≤ i → c' i = c i) ∧ c' (l - 1) = b
  | 0, _, _, c, _, b, hb => by simp [IsRemovable, tally] at hb
  | l + 1, hl, hadd, c, hc, b, hb => by
    by_cases he : c l = b
    · exact ⟨c, hc, fun _ _ => rfl, by simpa using he⟩
    obtain ⟨hfar, hb'⟩ := (hadd l (by omega) c hc).far_of_removable he hb
    obtain ⟨c', hc', htail, hlast⟩ :=
      exists_move hP l (by omega) (fun i hi => hadd i (by omega)) c hc b hb'
    rcases l with - | l
    · simp [IsRemovable, tally] at hb'
    simp only [Nat.add_sub_cancel] at hlast
    refine ⟨_, hP.exchange hc' (i := l) (by omega) ?_, fun i hi => ?_, ?_⟩
    · rw [hlast, htail (l + 1) le_rfl, abs_sub_comm]
      exact hfar
    · simp [Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ l) (by omega : i ≠ l + 1),
        htail i (by omega)]
    · simp [hlast]

/-- Every content of a sequence is addable to the shape of the ones before it. -/
theorem addable (hP : ContentSystem m P) :
    ∀ k, k < m → ∀ c, P c → IsAddable (tally c k) (c k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk c hc
  rcases k with - | k
  · simp [IsAddable, tally, hP.first hc hk]
  -- neighbours that differ by one cannot be exchanged
  have hno : ∀ j ≤ k, ∀ c', P c' → |c' j - c' (j + 1)| = 1 →
      ¬ P (c' ∘ Equiv.swap j (j + 1)) := by
    intro j hj c' hc' habs hsw
    have h2 := ih j (by omega) (by omega) _ hsw
    rw [tally_swap_eq le_rfl, Function.comp_apply, Equiv.swap_apply_left] at h2
    exact (ih j (by omega) (by omega) c' hc').not_adjacent h2 habs
  -- equal contents do not follow each other
  have hagain : ∀ j < k, ∀ c', P c' → c' j ≠ c' (j + 1) := by
    intro j hj c' hc' h
    have h2 := ih (j + 1) (by omega) (by omega) c' hc'
    rw [← h] at h2
    exact (ih j (by omega) (by omega) c' hc').not_again h2
  have ha := ih k (by omega) (by omega) c hc
  rcases lt_trichotomy |c k - c (k + 1)| 1 with hlt | habs | hgt
  · have heq : c k = c (k + 1) := by have := abs_lt.1 hlt; omega
    rcases k with - | j
    · exact absurd heq.symm (hP.second hc hk)
    rcases lt_trichotomy |c j - c (j + 1)| 1 with hlt | habs | hgt
    · exact absurd (by have := abs_lt.1 hlt; omega) (hagain j (by omega) c hc)
    · exact absurd (hP.double hc (by omega) heq habs) (hno j (by omega) c hc habs)
    · have hs := hP.exchange hc (by omega) hgt
      have hgt' : 2 ≤ |c j - c (j + 1)| := hgt
      have hs' := hP.exchange hs (i := j + 1) (by omega) (by
        simpa [Equiv.swap_apply_of_ne_of_ne (by omega : j + 2 ≠ j) (by omega : j + 2 ≠ j + 1),
          ← heq] using hgt')
      refine absurd ?_ (hagain j (by omega) _ hs')
      simp [Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ j + 1) (by omega : j ≠ j + 2),
        Equiv.swap_apply_of_ne_of_ne (by omega : j + 2 ≠ j) (by omega : j + 2 ≠ j + 1), ← heq]
  · by_contra hbad
    have hshape := tally_shape (c := c) (k := k) fun i hi => ih i (by omega) (by omega) c hc
    have hrem : IsRemovable (tally c k) (c (k + 1)) := by
      obtain ⟨a, hca⟩ : ∃ a, c k = a := ⟨_, rfl⟩
      obtain ⟨b, hcb⟩ : ∃ b, c (k + 1) = b := ⟨_, rfl⟩
      have hb := hshape b
      have hb' := hshape (b - 1)
      have hb'' := hshape (b + 1)
      have := tally_nonneg c k (b - 1)
      have := tally_nonneg c k (b + 1)
      have := tally_nonneg c k b
      simp only [IsAddable, IsRemovable, tally, hca, hcb] at hbad ha habs ⊢
      rcases (abs_eq one_pos.le).1 habs with h | h
      · obtain rfl : a = b + 1 := by omega
        simp only [add_sub_cancel_right, sub_add_cancel] at *
        split_ifs at * <;> omega
      · obtain rfl : a = b - 1 := by omega
        simp only [sub_add_cancel, add_sub_cancel_right] at *
        split_ifs at * <;> omega
    obtain ⟨c', hc', htail, hlast⟩ := hP.exists_move k (by omega)
      (fun i hi => ih i (by omega) (by omega)) c hc _ hrem
    rcases k with - | j
    · simp [IsRemovable, tally] at hrem
    simp only [Nat.add_sub_cancel] at hlast
    have e1 : c' (j + 1) = c (j + 1) := htail _ le_rfl
    have e2 : c' (j + 2) = c (j + 2) := htail _ (by omega)
    have habs' : |c' j - c' (j + 1)| = 1 := by rw [hlast, e1, abs_sub_comm]; exact habs
    rcases hP.braid hc' (i := j) (by omega) (by rw [hlast, e2]) habs' with h | h
    · exact hno j (by omega) c' hc' habs' h
    · refine hagain j (by omega) _ h ?_
      simp [Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ j + 1) (by omega : j ≠ j + 2), hlast,
        e2]
  · have hs := ih k (by omega) (by omega) _ (hP.exchange hc hk hgt)
    rw [tally_swap_eq le_rfl, Function.comp_apply, Equiv.swap_apply_left] at hs
    exact (IsAddable.of_far hgt).2 hs

/-- A content `-j` that occurs gives a sequence that begins with `0, -1, …, -j`. -/
theorem exists_chain (hP : ContentSystem m P) : ∀ k ≤ m, ∀ c, P c → ∀ j : ℕ,
    0 < tally c k (-j) → ∃ c', P c' ∧ (∀ i, k ≤ i → c' i = c i) ∧ j < k ∧
      ∀ i ≤ j, c' i = -(i : ℤ) := by
  intro k
  induction k with
  | zero => intro _ c _ j h; simp [tally] at h
  | succ k ih =>
    intro hk c hc j hj
    by_cases hpre : 0 < tally c k (-j)
    · obtain ⟨c', hc', ht, hjk, hch⟩ := ih (by omega) c hc j hpre
      exact ⟨c', hc', fun i hi => ht i (by omega), by omega, hch⟩
    have hn := tally_nonneg c k (-j)
    have hck : c k = -j := by simp only [tally] at hj; split_ifs at hj with h <;> [exact h; omega]
    rcases j with - | j
    · rcases k with - | k
      · exact ⟨c, hc, fun _ _ => rfl, by omega, fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa using hP.first hc hk⟩
      · exact absurd (hP.first hc (by omega) ▸ tally_pos c k.succ_pos) (by simpa using hpre)
    have ha := hP.addable k (by omega) c hc
    simp only [IsAddable, hck, Nat.cast_succ] at ha hn hpre
    have hprev : 0 < tally c k (-(j : ℤ)) := by
      rw [show -((j : ℤ) + 1) + 1 = -(j : ℤ) by ring] at ha
      split_ifs at ha <;> omega
    obtain ⟨c', hc', ht, hjk, hch⟩ := ih (by omega) c hc j hprev
    have hck' : c' k = -((j : ℤ) + 1) := by rw [ht k le_rfl, hck]; push_cast; rfl
    rcases Nat.eq_or_lt_of_le hjk with heq | hlt
    · subst heq
      refine ⟨c', hc', fun i hi => ht i (by omega), by omega, fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [hck']; push_cast; rfl
      · exact hch i (by omega)
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk' := hP.addable k (by omega) c' hc'
    have hk1 := hP.addable (k + 1) (by omega) c' hc'
    have hjk' : 0 < tally c' k (-(j : ℤ)) := hch j le_rfl ▸ tally_pos c' (by omega)
    by_cases hpre' : 0 < tally c' (k + 1) (-((j + 1 : ℕ) : ℤ))
    · obtain ⟨c'', hc'', ht', hjk'', hch'⟩ := ih (by omega) c' hc' (j + 1) hpre'
      exact ⟨c'', hc'', fun i hi => (ht' i (by omega)).trans (ht i (by omega)), by omega, hch'⟩
    simp only [tally, Nat.cast_succ] at hpre'
    have hfar : 2 ≤ |c' k - c' (k + 1)| := by
      by_contra hh
      have := abs_lt.1 (not_le.1 hh)
      obtain ⟨e, he⟩ : ∃ e, c' k = e := ⟨_, rfl⟩
      simp only [IsAddable, tally, hck', he, show -((j : ℤ) + 1) + 1 = -(j : ℤ) by ring] at hk1
      simp only [IsAddable, he] at hk'
      rw [he] at hpre'
      rw [he, hck'] at this
      have := tally_nonneg c' k (-((j : ℤ) + 1))
      have := tally_nonneg c' k (-((j : ℤ) + 1) - 1)
      obtain rfl | rfl | rfl :
          e = -((j : ℤ) + 1) ∨ e = -((j : ℤ) + 1) - 1 ∨ e = -(j : ℤ) := by omega
      all_goals
        simp only [sub_add_cancel, show -((j : ℤ) + 1) + 1 = -(j : ℤ) by ring,
          show -(j : ℤ) - 1 = -((j : ℤ) + 1) by ring] at hk'
        split_ifs at * <;> omega
    obtain ⟨c'', hc'', ht', hjk'', hch'⟩ := ih (by omega) _ (hP.exchange hc' (by omega) hfar)
      (j + 1) (by
        have e : (c' ∘ Equiv.swap k (k + 1)) k = -((j + 1 : ℕ) : ℤ) := by simp [hck']
        exact e ▸ tally_pos _ k.lt_succ_self)
    refine ⟨c'', hc'', fun i hi => ?_, by omega, hch'⟩
    rw [ht' i (by omega), Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      ht i (by omega)]

/-- If every sequence ends with `-j < 0` there is a sequence that begins with the chain
`0, -1, …, -j`, and one with the longer chain unless there are `j + 1` contents. -/
theorem exists_chain_of_last (hP : ContentSystem m P) {j : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hlast : ∀ c, P c → c (m - 1) = -(j : ℤ)) {c : ℕ → ℤ} (hc : P c) :
    (∃ c', P c' ∧ j < m ∧ ∀ i ≤ j, c' i = -(i : ℤ)) ∧
      (m = j + 1 ∨ ∃ c', P c' ∧ j + 1 < m ∧ ∀ i ≤ j + 1, c' i = -(i : ℤ)) := by
  have hshape : ∀ c, P c → ∀ z,
      (z ≠ -(j : ℤ) → ¬ IsRemovable (tally c m) z) ∧
      (0 ≤ z → tally c m (z + 1) ≤ tally c m z ∧ tally c m z ≤ tally c m (z + 1) + 1) ∧
      (z ≤ 0 → tally c m (z - 1) ≤ tally c m z ∧ tally c m z ≤ tally c m (z - 1) + 1) := by
    intro c hc z
    refine ⟨fun hz hr => ?_, tally_shape (fun i hi => hP.addable i hi c hc) z⟩
    obtain ⟨c', hc', -, h⟩ :=
      hP.exists_move m le_rfl (fun i hi => hP.addable i hi) c hc z hr
    exact hz (h.symm.trans (hlast c' hc'))
  -- above the main diagonal the shape descends strictly, between `0` and `-j` it is constant
  have hup : ∀ c, P c → ∀ z, 0 ≤ z → 0 < tally c m z →
      tally c m (z + 1) = tally c m z - 1 := by
    intro c hc z hz hpos
    by_contra hne
    have h : ∀ l : ℕ, tally c m (z + l + 1) = tally c m z ∧ tally c m (z + l) = tally c m z := by
      intro l
      induction l with
      | zero => have := (hshape c hc z).2.1 hz; simp; omega
      | succ l ih =>
        have hr := (hshape c hc (z + l + 1)).1 (by omega)
        have := (hshape c hc (z + l + 1)).2.1 (by omega)
        simp only [IsRemovable, add_sub_cancel_right] at hr
        push_cast
        rw [← add_assoc]
        refine ⟨?_, ih.1⟩
        split_ifs at hr <;> omega
    have h0 := tally_eq_zero (c := c) (k := m) (fun i hi => hP.addable i hi c hc) (z + m)
      (by rw [abs_of_nonneg (by omega)]; omega)
    have := (h m).2
    omega
  have hflat : ∀ c, P c → ∀ i : ℕ, i ≤ j → tally c m (-(i : ℤ)) = tally c m 0 := by
    intro c hc i
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one =>
      intro _
      have h0 : 0 < tally c m 0 := hP.first hc hm ▸ tally_pos c hm
      have hr := (hshape c hc 0).1 (by omega)
      have h1 := (hshape c hc 0).2.2 le_rfl
      have h2 := hup c hc 0 le_rfl h0
      simp only [IsRemovable, lt_irrefl, if_false, zero_sub, zero_add] at hr h1 h2 ⊢
      push_cast
      omega
    | more i ih ih' =>
      intro hi
      have hr := (hshape c hc (-((i : ℤ) + 1))).1 (by omega)
      have := (hshape c hc (-((i : ℤ) + 1))).2.2 (by omega)
      have h0 : 0 < tally c m 0 := hP.first hc hm ▸ tally_pos c hm
      have h1 := ih (by omega)
      have h2 := ih' (by omega)
      simp only [IsRemovable, show -((i : ℤ) + 1) - 1 = -((i + 2 : ℕ) : ℤ) by push_cast; ring,
        show -((i : ℤ) + 1) + 1 = -(i : ℤ) by ring,
        show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; rfl] at hr this h2
      split_ifs at hr <;> omega
  have hpos : ∀ c, P c → 0 < tally c m 0 := fun c hc => hP.first hc hm ▸ tally_pos c hm
  obtain ⟨c', hc', -, hjm, hch⟩ := hP.exists_chain m le_rfl c hc j
    (by rw [hflat c hc j le_rfl]; exact hpos c hc)
  refine ⟨⟨c', hc', hjm, hch⟩, ?_⟩
  by_cases hlow : ∃ c, P c ∧ 0 < tally c m (-((j + 1 : ℕ) : ℤ))
  · obtain ⟨c₀, hc₀, h₀⟩ := hlow
    obtain ⟨c'', hc'', -, h, h'⟩ := hP.exists_chain m le_rfl c₀ hc₀ (j + 1) h₀
    exact Or.inr ⟨c'', hc'', h, h'⟩
  left
  by_contra hne
  have hle : tally c' m 0 ≤ 1 := by
    have := (hshape c' hc' (-(j : ℤ))).2.2 (by omega)
    have := hflat c' hc' j le_rfl
    have : ¬ 0 < tally c' m (-((j + 1 : ℕ) : ℤ)) := fun h => hlow ⟨c', hc', h⟩
    rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring] at *
    omega
  have ha := hP.addable (j + 1) (by omega) c' hc'
  have hocc := tally_pos c' (show j + 1 < m by omega)
  have hmem : ∀ i ≤ j, 0 < tally c' (j + 1) (-(i : ℤ)) := fun i hi =>
    hch i hi ▸ tally_pos c' (by omega)
  have hmono : ∀ z, tally c' (j + 1) z + (if c' (j + 1) = z then 1 else 0) ≤ tally c' m z := by
    intro z
    have : ∀ k, j + 1 < k → tally c' (j + 2) z ≤ tally c' k z := fun k hk => by
      induction k with
      | zero => omega
      | succ k ihk =>
        simp only [tally] at ihk ⊢
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | h
        · rfl
        · have := ihk h
          split_ifs at * <;> omega
    exact this m (by omega)
  obtain ⟨e, he⟩ : ∃ e, c' (j + 1) = e := ⟨_, rfl⟩
  rw [he] at ha hocc
  simp only [IsAddable] at ha
  rcases lt_trichotomy e 0 with hneg | rfl | hpos'
  · rcases le_or_gt (-(j : ℤ)) e with hge | hlt
    · obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ j ∧ -(i : ℤ) = e := ⟨(-e).toNat, by omega, by omega⟩
      have := hmono (-(i : ℤ))
      rw [he, if_pos rfl] at this
      have := hflat c' hc' i hi
      have := hmem i hi
      omega
    · have hnot : ¬ 0 < tally c' m (-((j + 1 : ℕ) : ℤ)) := fun h => hlow ⟨c', hc', h⟩
      have h1 : tally c' (j + 1) (e + 1) ≤ tally c' m (e + 1) := by
        have := hmono (e + 1)
        split_ifs at this <;> omega
      have := tally_nonneg c' (j + 1) e
      rcases eq_or_ne e (-((j + 1 : ℕ) : ℤ)) with rfl | hne'
      · exact hnot hocc
      have hz : tally c' m (e + 1) = 0 := by
        suffices ∀ l : ℕ, tally c' m (-((j + 1 + l : ℕ) : ℤ)) = 0 by
          obtain ⟨l, hl⟩ : ∃ l : ℕ, e + 1 = -((j + 1 + l : ℕ) : ℤ) :=
            ⟨(-(e + 1) - (j + 1)).toNat, by push_cast at hne' ⊢; omega⟩
          rw [hl]; exact this l
        intro l
        induction l with
        | zero =>
          have := tally_nonneg c' m (-((j + 1 : ℕ) : ℤ))
          simp only [Nat.add_zero]
          omega
        | succ l ihl =>
          have := (hshape c' hc' (-((j + 1 + l : ℕ) : ℤ))).2.2 (by omega)
          have := tally_nonneg c' m (-((j + 1 + (l + 1) : ℕ) : ℤ))
          rw [show -((j + 1 + l : ℕ) : ℤ) - 1 = -((j + 1 + (l + 1) : ℕ) : ℤ) by push_cast; ring]
            at *
          omega
      split_ifs at ha <;> omega
  · have := hmono 0
    rw [he, if_pos rfl] at this
    have := hmem 0 (by omega)
    simp only [Nat.cast_zero, neg_zero] at this
    omega
  · have h1 : 0 < tally c' m 1 := by
      suffices ∀ l : ℕ, 0 < tally c' m ((l : ℤ) + 1) → 0 < tally c' m 1 by
        refine this (e - 1).toNat ?_
        rwa [show ((e - 1).toNat : ℤ) + 1 = e by omega]
      intro l
      induction l with
      | zero => simp
      | succ l ihl =>
        intro h
        have := (hshape c' hc' ((l : ℤ) + 1)).2.1 (by omega)
        exact ihl (by push_cast at *; omega)
    have := hup c' hc' 0 le_rfl (hpos c' hc')
    simp only [zero_add] at this
    omega

end ContentSystem

end BMW
