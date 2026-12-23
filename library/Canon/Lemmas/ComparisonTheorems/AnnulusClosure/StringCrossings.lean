/-
How often two strings of a positive braid word cross.
-/
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.Skein.SmoothTransitionHalf

/-!
# The crossings of two strings in a positive braid word

Two strings of the geometric braid of a word cross at the depths at which they have the same first
coordinate.  A positive word is reduced exactly when no two of its strings cross twice.

## Main results

* `ComparisonTheorems.AnnulusClosure.isReduced_iff_crossingTimes`: the criterion.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Braid Garside.Perm

variable {n m : ℕ}

/-- The depths at which two strings of the geometric braid of a word cross. -/
def crossingTimes (w : List (Fin (n - 1) × Bool)) (k l : Fin n) : Set ℝ :=
  {t | (strand w k t).re = (strand w l t).re}

/-- The two strings cross where their first coordinates agree. -/
theorem mem_crossingTimes {w : List (Fin (n - 1) × Bool)} {k l : Fin n} {t : ℝ} :
    t ∈ crossingTimes w k l ↔ (strand w k t).re = (strand w l t).re :=
  Iff.rfl

/-- The order of the two strings plays no role. -/
theorem crossingTimes_comm (w : List (Fin (n - 1) × Bool)) (k l : Fin n) :
    crossingTimes w k l = crossingTimes w l k :=
  Set.ext fun _ => eq_comm

/-- Different strings do not cross above the braid. -/
theorem pos_of_mem_crossingTimes {w : List (Fin (n - 1) × Bool)} {k l : Fin n} (h : k ≠ l) {t : ℝ}
    (ht : t ∈ crossingTimes w k l) : 0 < t := by
  by_contra hc
  rw [mem_crossingTimes, strand_of_nonpos w k (not_lt.1 hc),
    strand_of_nonpos w l (not_lt.1 hc)] at ht
  exact h (Fin.ext (by exact_mod_cast ht))

/-- The two points that a letter exchanges have the same first coordinate in the middle of the
half turn and at no other time. -/
theorem halfTurn_re_eq_iff (a : Fin (n - 1) × Bool) {k l : Fin n} (hk : k.val = a.1.val)
    (hl : l.val = a.1.val + 1) (s : ℝ) : (halfTurn a k s).re = (halfTurn a l s).re ↔ s = 1 / 2 := by
  constructor
  · intro h
    refine Skein.eq_half_of_smoothTransition ?_
    rcases lt_trichotomy (Real.smoothTransition s) (1 / 2) with hs | hs | hs
    · exact absurd h (halfTurn_re_lt_of_smoothTransition_lt a hk hl hs).ne
    · exact hs
    · exact absurd h (halfTurn_re_lt_of_lt_smoothTransition a hk hl hs).ne'
  · rintro rfl
    rw [halfTurn_left_re_eq a hk, halfTurn_right_re_eq a hl, Skein.smoothTransition_half,
      show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring

/-- The crossings of two strings that the first letter exchanges: one in the middle of this letter
and those of the rest of the word. -/
theorem mem_crossingTimes_cons_of_eq (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    {k l : Fin n} (hk : k.val = a.1.val) (hl : l.val = a.1.val + 1) {t : ℝ} :
    t ∈ crossingTimes (a :: w) k l ↔ t = 1 / 2 ∨ t - 1 ∈ crossingTimes w l k := by
  have e1 : BraidGroup.adjSwap n a.1 k = l :=
    Fin.ext ((adjSwap_val_left a.1 hk).trans hl.symm)
  have e2 : BraidGroup.adjSwap n a.1 l = k :=
    Fin.ext ((adjSwap_val_right a.1 hl).trans hk.symm)
  have hne : l ≠ k := fun h => by
    have := congrArg Fin.val h
    omega
  rcases le_or_gt t 1 with ht | ht
  · have h1 : t - 1 ∉ crossingTimes w l k := fun h => by
      have := pos_of_mem_crossingTimes hne h
      linarith
    rw [or_iff_left h1, ← halfTurn_re_eq_iff a hk hl t, mem_crossingTimes,
      strand_cons_of_le a w k ht, strand_cons_of_le a w l ht]
  · have h1 : t ≠ 1 / 2 := by linarith
    rw [or_iff_right h1, mem_crossingTimes, mem_crossingTimes,
      strand_cons_of_one_le a w k ht.le, strand_cons_of_one_le a w l ht.le, e1, e2]

/-- The crossings of two strings that the first letter does not exchange are those of the rest of
the word. -/
theorem mem_crossingTimes_cons_of_ne (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    {k l : Fin n} (hkl : k < l) (h : ¬(k.val = a.1.val ∧ l.val = a.1.val + 1)) {t : ℝ} :
    t ∈ crossingTimes (a :: w) k l ↔
      t - 1 ∈ crossingTimes w (BraidGroup.adjSwap n a.1 k) (BraidGroup.adjSwap n a.1 l) := by
  rcases le_or_gt t 1 with ht | ht
  · refine iff_of_false (fun h' => ?_) fun h' => ?_
    · rw [mem_crossingTimes, strand_cons_of_le a w k ht, strand_cons_of_le a w l ht] at h'
      exact (halfTurn_re_lt_of_lt a hkl h t).ne h'
    · have := pos_of_mem_crossingTimes
        (fun e => hkl.ne ((BraidGroup.adjSwap n a.1).injective e)) h'
      linarith
  · rw [mem_crossingTimes, mem_crossingTimes,
      strand_cons_of_one_le a w k ht.le, strand_cons_of_one_le a w l ht.le]

/-- The word of positive letters with given indices. -/
def positiveWord (w : List (Fin m)) : List (Fin (m + 1 - 1) × Bool) :=
  w.map fun i => (i, true)

/-- The strings of a positive word end in the places of the inverse of its permutation. -/
theorem strandPerm_positiveWord (w : List (Fin m)) :
    strandPerm (positiveWord w) = (wordPerm w)⁻¹ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [positiveWord, List.map_cons, strandPerm_cons, wordPerm_cons, mul_inv_rev, adjSwap_inv]
    exact congrArg₂ (· * ·) ih rfl

/-- A word with one more letter in front is reduced when the rest is reduced and keeps the order of
the two strings that this letter exchanges. -/
theorem isReduced_cons_iff (i : Fin m) (w : List (Fin m)) :
    Garside.Perm.IsReduced (i :: w) ↔
      Garside.Perm.IsReduced w ∧ (wordPerm w)⁻¹ i.castSucc < (wordPerm w)⁻¹ i.succ := by
  constructor
  · intro h
    refine ⟨h.of_cons, ?_⟩
    have := h.descent_of_cons
    rw [wordPerm_cons, mul_inv_rev, adjSwap_inv] at this
    simpa using this
  · rintro ⟨h, hi⟩
    rw [Garside.Perm.IsReduced, wordPerm_cons, invCount_adjSwap_mul_of_lt hi, h, List.length_cons]

/-- In a reduced word two strings cross once if their order is reversed, and never otherwise. -/
theorem crossingTimes_of_isReduced {w : List (Fin m)} (h : Garside.Perm.IsReduced w)
    {k l : Fin (m + 1)} (hkl : k < l) :
    ((wordPerm w)⁻¹ k < (wordPerm w)⁻¹ l ∧ crossingTimes (positiveWord w) k l = ∅) ∨
      ((wordPerm w)⁻¹ l < (wordPerm w)⁻¹ k ∧ ∃ t, crossingTimes (positiveWord w) k l = {t}) := by
  induction w generalizing k l with
  | nil =>
    refine Or.inl ⟨by simpa using hkl, Set.eq_empty_of_forall_notMem fun t ht => ?_⟩
    exact hkl.ne (Fin.ext (by exact_mod_cast (show ((k : ℕ) : ℝ) = (l : ℕ) from ht)))
  | cons i w ih =>
    obtain ⟨hw, hi⟩ := (isReduced_cons_iff i w).1 h
    have hperm : ∀ j, (wordPerm (i :: w))⁻¹ j = (wordPerm w)⁻¹ (adjSwap i j) := fun j => by
      rw [wordPerm_cons, mul_inv_rev, adjSwap_inv]
      rfl
    rw [hperm, hperm]
    by_cases hc : k.val = i.val ∧ l.val = i.val + 1
    · obtain ⟨hk, hl⟩ := hc
      obtain rfl : k = i.castSucc := Fin.ext hk
      obtain rfl : l = i.succ := Fin.ext hl
      rw [adjSwap_castSucc, adjSwap_succ]
      refine Or.inr ⟨hi, 1 / 2, Set.ext fun t => ?_⟩
      have h0 : crossingTimes (positiveWord w) i.castSucc i.succ = ∅ := by
        rcases ih hw (Fin.castSucc_lt_succ (i := i)) with h' | h'
        · exact h'.2
        · exact absurd h'.1 hi.not_gt
      rw [positiveWord, List.map_cons, mem_crossingTimes_cons_of_eq _ _ hk hl,
        crossingTimes_comm, ← positiveWord, h0]
      simp
    · have hlt : adjSwap i k < adjSwap i l := adjSwap_lt_adjSwap hkl fun h' =>
        hc ⟨congrArg Fin.val h'.1, congrArg Fin.val h'.2⟩
      have hmem : ∀ t, t ∈ crossingTimes (positiveWord (i :: w)) k l ↔
          t - 1 ∈ crossingTimes (positiveWord w) (adjSwap i k) (adjSwap i l) := fun t =>
        mem_crossingTimes_cons_of_ne (n := m + 1) (i, true) (positiveWord w) hkl hc
      rcases ih hw hlt with ⟨h1, h2⟩ | ⟨h1, t, h2⟩
      · refine Or.inl ⟨h1, Set.eq_empty_of_forall_notMem fun t ht => ?_⟩
        rw [hmem, h2] at ht
        exact ht
      · refine Or.inr ⟨h1, t + 1, Set.ext fun s => ?_⟩
        rw [hmem, h2, Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_iff_eq_add]

/-- **A positive word is reduced exactly when no two of its strings cross twice.** -/
theorem isReduced_iff_crossingTimes (w : List (Fin m)) :
    Garside.Perm.IsReduced w ↔ ∀ k l : Fin (m + 1), k ≠ l →
      (crossingTimes (positiveWord w) k l).Subsingleton := by
  constructor
  · intro h k l hkl
    wlog hlt : k < l generalizing k l
    · rw [crossingTimes_comm]
      exact this l k hkl.symm (lt_of_le_of_ne (not_lt.1 hlt) hkl.symm)
    rcases crossingTimes_of_isReduced h hlt with ⟨-, h'⟩ | ⟨-, t, h'⟩ <;> rw [h'] <;> simp
  · induction w with
    | nil => exact fun _ => isReduced_nil
    | cons i w ih =>
      intro h
      have hmem : ∀ (k l : Fin (m + 1)) (t : ℝ), k ≠ l → t ∈ crossingTimes (positiveWord w) k l →
          t + 1 ∈ crossingTimes (positiveWord (i :: w)) (adjSwap i k) (adjSwap i l) := by
        intro k l t hkl ht
        have hpos := pos_of_mem_crossingTimes hkl ht
        have e : ∀ j, (strand (positiveWord (i :: w)) (adjSwap i j) (t + 1)) =
            strand (positiveWord w) j t := fun j =>
          (strand_cons_of_one_le (n := m + 1) (i, true) (positiveWord w) (adjSwap i j)
            (by linarith)).trans (by
              rw [add_sub_cancel_right]
              exact congrArg (fun j => strand (positiveWord w) j t) (adjSwap_adjSwap i j))
        show (strand _ _ _).re = (strand _ _ _).re
        rw [e, e]
        exact ht
      have hw : Garside.Perm.IsReduced w := ih fun k l hkl t ht t' ht' => by
        have := h _ _ (fun e => hkl ((adjSwap i).injective e)) (hmem k l t hkl ht)
          (hmem k l t' hkl ht')
        linarith
      refine (isReduced_cons_iff i w).2 ⟨hw, ?_⟩
      rcases crossingTimes_of_isReduced hw (Fin.castSucc_lt_succ (i := i)) with h' | ⟨-, t, h'⟩
      · exact h'.1
      · have ht : t ∈ crossingTimes (positiveWord w) i.castSucc i.succ := h' ▸ rfl
        have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
        have hpos := pos_of_mem_crossingTimes hne ht
        have h1 := (mem_crossingTimes_cons_of_eq (n := m + 1) (i, true) (positiveWord w)
          (k := i.castSucc) (l := i.succ) rfl rfl (t := 1 / 2)).2 (Or.inl rfl)
        have h2 := (mem_crossingTimes_cons_of_eq (n := m + 1) (i, true) (positiveWord w)
          (k := i.castSucc) (l := i.succ) rfl rfl (t := t + 1)).2
            (Or.inr (by rw [add_sub_cancel_right, crossingTimes_comm]; exact ht))
        have := h _ _ hne h1 h2
        linarith

end ComparisonTheorems.AnnulusClosure
