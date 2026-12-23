/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Drop
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.DrawnArc

/-!
# The kept strands in time with those of their word

The times of a word and of the word of its kept strands are changed so that each kept letter is
run through at the same time in both, the dropped ones while the second word waits.  Then the
segments between the positions of a kept strand in both words keep a distance of one from each
other.

## Main definitions

* `ShortProofs.SurgeryHQFT.letterTime L`: the time that runs through each letter smoothly.
* `ShortProofs.SurgeryHQFT.keptTime w K`: the time that waits during the dropped letters.

## Main results

* `ShortProofs.SurgeryHQFT.one_le_norm_kept_lerp`: the segments keep apart.
-/

open Braid
open scoped ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n n' : ℕ}

/-- The time that runs through each of the first `L` letters smoothly, from rest to rest. -/
def letterTime : ℕ → ℝ → ℝ
  | 0, _ => 0
  | L + 1, t => Real.smoothTransition t + letterTime L (t - 1)

/-- The time that runs through each kept letter as `letterTime` does and waits meanwhile. -/
def keptTime : List (Fin (n - 1) × Bool) → (Fin n → Bool) → ℝ → ℝ
  | [], _, _ => 0
  | a :: w, K, t =>
    (if K ⟨a.1, by omega⟩ ∧ K ⟨a.1 + 1, by omega⟩ then Real.smoothTransition t else 0) +
      keptTime w (K ∘ BraidGroup.adjSwap n a.1) (t - 1)

/-- The time of the letters is smooth. -/
theorem contDiff_letterTime : ∀ L, ContDiff ℝ ∞ (letterTime L)
  | 0 => contDiff_const
  | L + 1 => Real.smoothTransition.contDiff.add
      ((contDiff_letterTime L).comp (contDiff_id.sub contDiff_const))

/-- The time of the kept letters is smooth. -/
theorem contDiff_keptTime : ∀ (w : List (Fin (n - 1) × Bool)) K, ContDiff ℝ ∞ (keptTime w K)
  | [], _ => contDiff_const
  | a :: w, K => by
    refine ContDiff.add ?_ ((contDiff_keptTime w _).comp (contDiff_id.sub contDiff_const))
    split
    · exact Real.smoothTransition.contDiff
    · exact contDiff_const

/-- Before the word the time of the letters is zero. -/
theorem letterTime_of_nonpos : ∀ L {t : ℝ}, t ≤ 0 → letterTime L t = 0
  | 0, _, _ => rfl
  | L + 1, t, h => by
    rw [letterTime, Real.smoothTransition.zero_of_nonpos h,
      letterTime_of_nonpos L (by linarith), add_zero]

/-- After the word the time of the letters is its length. -/
theorem letterTime_of_ge : ∀ (L : ℕ) {t : ℝ}, (L : ℝ) ≤ t → letterTime L t = L
  | 0, _, _ => by simp [letterTime]
  | L + 1, t, h => by
    push_cast at h ⊢
    have := (L.cast_nonneg : (0 : ℝ) ≤ L)
    rw [letterTime, Real.smoothTransition.one_of_one_le (by linarith),
      letterTime_of_ge L (by linarith), add_comm]

/-- The time of the letters is not negative. -/
theorem letterTime_nonneg : ∀ L t, 0 ≤ letterTime L t
  | 0, _ => le_rfl
  | L + 1, t => add_nonneg (Real.smoothTransition.nonneg t) (letterTime_nonneg L _)

/-- Before the word the time of the kept letters is zero. -/
theorem keptTime_of_nonpos : ∀ (w : List (Fin (n - 1) × Bool)) K {t : ℝ}, t ≤ 0 →
    keptTime w K t = 0
  | [], _, _, _ => rfl
  | a :: w, K, t, h => by
    rw [keptTime, Real.smoothTransition.zero_of_nonpos h,
      keptTime_of_nonpos w _ (by linarith), ite_self, add_zero]

/-- The time of the kept letters is not negative. -/
theorem keptTime_nonneg : ∀ (w : List (Fin (n - 1) × Bool)) K t, 0 ≤ keptTime w K t
  | [], _, _ => le_rfl
  | a :: w, K, t => by
    refine add_nonneg ?_ (keptTime_nonneg w _ _)
    split
    · exact Real.smoothTransition.nonneg t
    · exact le_rfl

/-- After the word the time of the kept letters is the length of their word. -/
theorem keptTime_of_ge : ∀ (w : List (Fin (n - 1) × Bool)) K, slotRank K n = n' → ∀ {t : ℝ},
    (w.length : ℝ) ≤ t → keptTime w K t = (dropWord n' w K).length
  | [], _, _, _, _ => by simp [keptTime, dropWord]
  | (p, b) :: w, K, hn, t, h => by
    simp only [List.length_cons, Nat.cast_succ] at h
    have := (w.length.cast_nonneg : (0 : ℝ) ≤ w.length)
    rw [keptTime, keptTime_of_ge w _ ((slotRank_comp_adjSwap_top K p).trans hn) (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    by_cases hk : K ⟨p, by omega⟩ ∧ K ⟨p + 1, by omega⟩
    · rw [dropWord_cons_of_kept b w hn hk.1 hk.2, if_pos hk, List.length_cons]
      push_cast
      ring
    · rw [dropWord_cons_of_dropped b w hk, if_neg hk, zero_add]

/-- During a half turn two points that are not the turning pair keep their order. -/
theorem halfTurn_re_add_one_le (a : Fin (n - 1) × Bool) {k k' : Fin n} (h : k < k')
    (hne : ¬(k.val = a.1.val ∧ k'.val = a.1.val + 1)) (s : ℝ) :
    (halfTurn a k s).re + 1 ≤ (halfTurn a k' s).re := by
  have h' : k.val < k'.val := h
  have hb : ∀ m : Fin n,
      (m.val = a.1.val ∨ m.val = a.1.val + 1 →
        (a.1.val : ℝ) ≤ (halfTurn a m s).re ∧ (halfTurn a m s).re ≤ a.1.val + 1) ∧
      (¬(m.val = a.1.val ∨ m.val = a.1.val + 1) → (halfTurn a m s).re = m.val) := fun m =>
    ⟨fun hm => hm.elim (fun e => halfTurn_left_re a e s) (fun e => halfTurn_right_re a e s),
      fun hm => by
        push Not at hm
        rw [halfTurn_other a hm.1 hm.2, Complex.natCast_re]⟩
  by_cases hk : k.val = a.1.val ∨ k.val = a.1.val + 1
  · have h1 := ((hb k).1 hk).2
    rw [(hb k').2 (by omega)]
    have : (a.1.val : ℝ) + 2 ≤ k'.val := by exact_mod_cast (show a.1.val + 2 ≤ k'.val by omega)
    linarith
  · rw [(hb k).2 hk]
    by_cases hl : k'.val = a.1.val ∨ k'.val = a.1.val + 1
    · have h1 := ((hb k').1 hl).1
      have : (k.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast (show k.val + 1 ≤ a.1.val by omega)
      linarith
    · rw [(hb k').2 hl]
      exact_mod_cast h'

/-- Two differences of points that are equal and long, or point the same way across the page. -/
def IsAligned (D D' : ℂ) : Prop :=
  (D = D' ∧ 1 ≤ ‖D‖) ∨ (1 ≤ D.re ∧ 1 ≤ D'.re) ∨ (D.re ≤ -1 ∧ D'.re ≤ -1)

/-- Aligned differences stay long along the segment between them. -/
theorem IsAligned.one_le_norm {D D' : ℂ} (h : IsAligned D D') {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    1 ≤ ‖(1 - u) • D + u • D'‖ := by
  rcases h with ⟨rfl, h⟩ | h | h
  · rwa [← add_smul, sub_add_cancel, one_smul]
  all_goals
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  · exact le_trans (by nlinarith [hu.1, hu.2]) (le_abs_self _)
  · exact le_trans (by nlinarith [hu.1, hu.2]) (neg_le_abs _)

/-- Aligned differences are aligned read backwards. -/
theorem IsAligned.neg {D D' : ℂ} (h : IsAligned D D') : IsAligned (-D) (-D') := by
  rcases h with ⟨rfl, h⟩ | h | h
  · exact Or.inl ⟨rfl, (norm_neg D).symm ▸ h⟩
  · exact Or.inr (Or.inr ⟨by simp; linarith [h.1], by simp; linarith [h.2]⟩)
  · exact Or.inr (Or.inl ⟨by simp; linarith [h.1], by simp; linarith [h.2]⟩)

/-- **The kept strands in time with each other are aligned.** -/
theorem isAligned_kept : ∀ (w : List (Fin (n - 1) × Bool)) (K : Fin n → Bool)
    (_ : slotRank K n = n') {k k' : Fin n} (_ : K k) (_ : K k') (_ : k ≠ k') {i i' : Fin n'}
    (_ : i.val = slotRank K k) (_ : i'.val = slotRank K k') (t : ℝ),
    IsAligned (strand w k (letterTime w.length t) - strand w k' (letterTime w.length t))
      (strand (dropWord n' w K) i (keptTime w K t) -
        strand (dropWord n' w K) i' (keptTime w K t)) := by
  intro w
  induction w with
  | nil =>
    intro K _ k k' hk hk' hne i i' hi hi' t
    have key : ∀ {k k' : Fin n} {i i' : Fin n'}, K k → k < k' → i.val = slotRank K k →
        i'.val = slotRank K k' →
        IsAligned ((k.val : ℂ) - k'.val) ((i.val : ℂ) - i'.val) := by
      intro k k' i i' hk hlt hi hi'
      have h1 : (k.val : ℝ) + 1 ≤ k'.val := by exact_mod_cast (show k.val < k'.val from hlt)
      have h2 : (i.val : ℝ) + 1 ≤ i'.val := by
        exact_mod_cast (show i.val < i'.val by rw [hi, hi']; exact slotRank_lt hk hlt)
      exact Or.inr (Or.inr ⟨by simp; linarith, by simp; linarith⟩)
    simp only [dropWord, strand_nil]
    rcases lt_or_gt_of_ne hne with h | h
    · exact key hk h hi hi'
    · simpa using (key hk' h hi' hi).neg
  | cons a w ih =>
    obtain ⟨p, b⟩ := a
    intro K hn k k' hk hk' hne i i' hi hi' t
    have hn' := (slotRank_comp_adjSwap_top K p).trans hn
    by_cases ht : t ≤ 1
    · -- the first letter
      set s := Real.smoothTransition t with hs
      have hs1 : s ≤ 1 := Real.smoothTransition.le_one t
      have hA : letterTime ((p, b) :: w).length t = s := by
        rw [List.length_cons, letterTime, letterTime_of_nonpos _ (by linarith), add_zero]
      simp only [hA, strand_cons_of_le (p, b) w _ hs1]
      rw [keptTime, keptTime_of_nonpos w _ (by linarith : t - 1 ≤ 0), add_zero]
      have key : ∀ {k k' : Fin n} {i i' : Fin n'}, K k → K k' → k < k' → i.val = slotRank K k →
          i'.val = slotRank K k' → IsAligned (halfTurn (p, b) k s - halfTurn (p, b) k' s)
            (strand (dropWord n' ((p, b) :: w) K) i
                (if K ⟨p, by omega⟩ ∧ K ⟨p + 1, by omega⟩ then s else 0) -
              strand (dropWord n' ((p, b) :: w) K) i'
                (if K ⟨p, by omega⟩ ∧ K ⟨p + 1, by omega⟩ then s else 0)) := by
        intro k k' i i' hk hk' hlt hi hi'
        have hlt' : i < i' :=
          Fin.lt_def.2 (by rw [hi, hi']; exact slotRank_lt hk hlt)
        by_cases h : K ⟨p, by omega⟩ ∧ K ⟨p + 1, by omega⟩
        · rw [if_pos h, dropWord_cons_of_kept b w hn h.1 h.2, strand_cons_of_le _ _ i hs1,
            strand_cons_of_le _ _ i' hs1]
          have hsucc := slotRank_succ K ⟨p, by omega⟩
          simp only [h.1, if_true] at hsucc
          by_cases hpair : k.val = p ∧ k'.val = p + 1
          · refine Or.inl ⟨?_, ?_⟩
            · rw [halfTurn_left (p, b) hpair.1, halfTurn_right (p, b) hpair.2,
                halfTurn_left _ (show i.val = slotRank K p by rw [hi, hpair.1]),
                halfTurn_right _ (show i'.val = slotRank K p + 1 by rw [hi', hpair.2, hsucc])]
              ring
            · exact FieldTheoryResults.SurgeryHQFT.Exact.one_le_norm_halfTurn_sub _ hlt.ne s
          · refine Or.inr (Or.inr ⟨?_, ?_⟩)
            · have := halfTurn_re_add_one_le (p, b) hlt hpair s
              simp only [Complex.sub_re]
              linarith
            · have := halfTurn_re_add_one_le
                ((⟨slotRank K p, slotRank_lt_pred hn h.1 h.2⟩ : Fin (n' - 1)), b) hlt'
                (fun ⟨e, e'⟩ => hpair ⟨congrArg Fin.val (eq_of_slotRank_eq (j := ⟨p, by omega⟩)
                  hk h.1 (hi.symm.trans e)), congrArg Fin.val
                  (eq_of_slotRank_eq (j := ⟨p + 1, by omega⟩) hk' h.2
                    (hi'.symm.trans (e'.trans hsucc.symm)))⟩) s
              simp only [Complex.sub_re]
              linarith
        · rw [if_neg h, strand_zero, strand_zero]
          refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · have := halfTurn_re_add_one_le (p, b) hlt (fun ⟨e, e'⟩ => h
              ⟨(congrArg K (Fin.ext e)).symm.trans hk, (congrArg K (Fin.ext e')).symm.trans hk'⟩) s
            simp only [Complex.sub_re]
            linarith
          · have : (i.val : ℝ) + 1 ≤ i'.val := by exact_mod_cast (show i.val < i'.val from hlt')
            simp only [Complex.sub_re, Complex.natCast_re]
            linarith
      rcases lt_or_gt_of_ne hne with h | h
      · exact key hk hk' h hi hi'
      · simpa using (key hk' hk h hi' hi).neg
    · -- the rest of the word
      rw [not_le] at ht
      have hS : Real.smoothTransition t = 1 := Real.smoothTransition.one_of_one_le ht.le
      have hA : letterTime ((p, b) :: w).length t = letterTime w.length (t - 1) + 1 := by
        rw [List.length_cons, letterTime, hS, add_comm]
      have h0 := letterTime_nonneg w.length (t - 1)
      have h0' := keptTime_nonneg w (K ∘ BraidGroup.adjSwap n p) (t - 1)
      simp only [hA, strand_cons_of_one_le (p, b) w _ (by linarith :
        (1 : ℝ) ≤ letterTime w.length (t - 1) + 1), add_sub_cancel_right]
      have hsw : ∀ {j}, K j → (K ∘ BraidGroup.adjSwap n p) (BraidGroup.adjSwap n p j) :=
        fun hj => by simp [BraidGroup.adjSwap, hj]
      have hne' := fun e => hne ((BraidGroup.adjSwap n p).injective e)
      by_cases h : K ⟨p, by omega⟩ ∧ K ⟨p + 1, by omega⟩
      · rw [keptTime, if_pos h, hS, dropWord_cons_of_kept b w hn h.1 h.2,
          strand_cons_of_one_le _ _ i (by linarith), strand_cons_of_one_le _ _ i' (by linarith),
          add_sub_cancel_left]
        exact ih _ hn' (hsw hk) (hsw hk') hne' (slotRank_adjSwap_of_kept h.1 h.2 _ rfl hk hi)
          (slotRank_adjSwap_of_kept h.1 h.2 _ rfl hk' hi') _
      · rw [keptTime, if_neg h, zero_add, dropWord_cons_of_dropped b w h]
        exact ih _ hn' (hsw hk) (hsw hk') hne'
          (hi.trans (slotRank_adjSwap_of_dropped (n' := n') h hk).symm)
          (hi'.trans (slotRank_adjSwap_of_dropped (n' := n') h hk').symm) _

/-- **The segments between the kept strands in both words keep a distance of one.** -/
theorem one_le_norm_kept_lerp (w : List (Fin (n - 1) × Bool)) {K : Fin n → Bool}
    (hn : slotRank K n = n') {k k' : Fin n} (hk : K k) (hk' : K k') (hne : k ≠ k') {i i' : Fin n'}
    (hi : i.val = slotRank K k) (hi' : i'.val = slotRank K k') (t : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) :
    1 ≤ ‖(1 - u) • (strand w k (letterTime w.length t) - strand w k' (letterTime w.length t)) +
      u • (strand (dropWord n' w K) i (keptTime w K t) -
        strand (dropWord n' w K) i' (keptTime w K t))‖ :=
  (isAligned_kept w K hn hk hk' hne hi hi' t).one_le_norm hu

end ShortProofs.SurgeryHQFT
