/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Cover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Layering

/-!
# The layering of the open book of a word

The excursions put before a word do not change its monodromy nor its permutation, so the run of
the word with excursions, which covers the page and closes up by that permutation, is a layering
for the monodromy of the word followed by the isotopy of the run.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.wordDepth`, `bookSchedule`: the depths of the flips.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.bookLayering`: the layering.

## Main results

* `isCovering_bookFlips`, `pageMonodromy_bookWord`: the covering and the monodromy.
* `isStage_wordDepth`: the tables between the depths are stages.
-/

open Function Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex rename centres rimEdges)

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The excursions do not change the monodromy of the page. -/
theorem pageMonodromy_bookWord : pageMonodromy (bookWord w) = pageMonodromy w :=
  funext fun p => Subtype.ext (monodromy_bookWord w p)

/-- **The flips cover the page.** -/
theorem isCovering_bookFlips : IsCovering (rowTable n) (bookFlips w) where
  exists_pair i := exists_pair w i
  exists_cut i m := by
    rw [anticlockwise_rowTable]
    rcases exists_cut w ((number n).symm i) m with ⟨e, he, h⟩ | ⟨k, h⟩ | ⟨f, hf, h⟩
    · exact Or.inl ⟨e, he, Sym2.eq_iff.2 h⟩
    · exact Or.inr (Or.inl ⟨k, Sym2.eq_iff.2 h⟩)
    · refine Or.inr (Or.inr ⟨f, hf, Sym2.eq_iff.2 ?_⟩)
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁.symm, h₂.symm⟩
      · exact Or.inr ⟨h₂.symm, h₁.symm⟩

/-! ### Depths -/

theorem length_wordFlips : ∀ w : List (Fin (n - 1) × Bool), (wordFlips w).length = 9 * w.length
  | [] => rfl
  | a :: w => by
    rw [wordFlips, List.length_append, List.length_map, length_letterFlips, length_wordFlips w,
      List.length_cons]
    ring

/-- **The depths of the flips of a word**: those of the turn in every letter. -/
def wordDepth : List (Fin (n - 1) × Bool) → ℕ → ℝ
  | [], _ => 0
  | a :: w, j => if j ≤ 9 then turnTime a.2 j else wordDepth w (j - 9) + 1

theorem wordDepth_zero : ∀ w : List (Fin (n - 1) × Bool), wordDepth w 0 = 0
  | [] => rfl
  | a :: w => by simp [wordDepth, turnTime]

theorem turnTime_le_one (b : Bool) (j : ℕ) : turnTime b j ≤ 1 := by
  have := quarter_nonneg
  have := quarter_le_half
  simp only [turnTime]
  cases b <;> simp only [cond_true, cond_false] <;> split_ifs <;> linarith

theorem wordDepth_le_succ :
    ∀ (w : List (Fin (n - 1) × Bool)) (j : ℕ), wordDepth w j ≤ wordDepth w (j + 1)
  | [], _ => le_rfl
  | a :: w, j => by
    have ih := wordDepth_le_succ w
    by_cases h : j + 1 ≤ 9
    · simpa [wordDepth, h, show j ≤ 9 by omega] using turnTime_le_succ a.2 j
    simp only [wordDepth, if_neg h]
    split_ifs with h'
    · obtain rfl : j = 9 := by omega
      have h₁ := ih 0
      rw [wordDepth_zero] at h₁
      have := turnTime_le_one a.2 9
      norm_num at h₁ ⊢
      linarith
    · rw [show j + 1 - 9 = j - 9 + 1 by omega]
      linarith [ih (j - 9)]

theorem wordDepth_last : ∀ w : List (Fin (n - 1) × Bool),
    wordDepth w ((wordFlips w).length + 1) = w.length
  | [] => by simp [wordDepth]
  | a :: w => by
    rw [wordDepth, length_wordFlips, List.length_cons, if_neg (by omega),
      show 9 * (w.length + 1) + 1 - 9 = (wordFlips w).length + 1 by rw [length_wordFlips]; omega,
      wordDepth_last w, Nat.cast_succ]

/-- **The flips of a letter are at the times of its turn.** -/
theorem wordDepth_append_cons : ∀ (u : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool)
    (v : List (Fin (n - 1) × Bool)) {j : ℕ}, 0 < j → j ≤ 9 →
    wordDepth (u ++ a :: v) (9 * u.length + j) = u.length + turnTime a.2 j
  | [], a, v, j, _, hj => by simp [wordDepth, hj]
  | c :: u, a, v, j, h0, hj => by
    rw [List.cons_append, wordDepth, List.length_cons, if_neg (by omega),
      show 9 * (u.length + 1) + j - 9 = 9 * u.length + j by omega,
      wordDepth_append_cons u a v h0 hj]
    push_cast
    ring

/-- **The tables between the depths** of the flips of a word are stages. -/
theorem isStage_wordDepth : ∀ (w : List (Fin (n - 1) × Bool)) {j : ℕ},
    j ≤ (wordFlips w).length → ∀ {t : ℝ}, t ∈ Icc (wordDepth w j) (wordDepth w (j + 1)) →
      IsStage (centres w t) (after (rowTable n) ((wordFlips w).take j))
  | [], j, hj, t, ht => by
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact (runs_wordFlips []).isStage_first
  | a :: w, j, hj, t, ht => by
    by_cases h : j ≤ 9 ∧ t ≤ 1
    · have hc : centres (a :: w) t = letterPath a t :=
        funext fun k => Braid.strand_cons_of_le a w k h.2
      rw [wordFlips, List.take_append_of_le_length (by rw [length_letterFlips]; exact h.1), hc]
      refine isStage_letterFlips a ⟨j, by omega⟩ ⟨?_, ?_⟩
      · simpa [wordDepth, h.1] using ht.1
      · rcases h.1.lt_or_eq with h' | rfl
        · simpa [wordDepth, Nat.succ_le_iff.2 h'] using ht.2
        · cases hb : a.2 <;> simpa [turnTime, hb] using h.2
    · have h9 : 9 ≤ j ∧ 1 ≤ t := by
        by_cases h' : j + 1 ≤ 9
        · have := ht.2.trans_eq (if_pos h')
          exact absurd ⟨by omega, this.trans (turnTime_le_one _ _)⟩ h
        · refine ⟨by omega, ?_⟩
          by_cases h'' : j ≤ 9
          · exact (not_le.1 fun ht' => h ⟨h'', ht'⟩).le
          · have h₀ := monotone_nat_of_le_succ (wordDepth_le_succ w) (Nat.zero_le (j - 9))
            rw [wordDepth_zero] at h₀
            have := ht.1
            simp only [wordDepth, if_neg h''] at this
            linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h9.1
      have hm : m ≤ (wordFlips w).length := by
        rw [length_wordFlips, List.length_cons] at hj
        rw [length_wordFlips]
        omega
      have hu : t - 1 ∈ Icc (wordDepth w m) (wordDepth w (m + 1)) := by
        obtain ⟨ht₀, ht₁⟩ := ht
        simp only [wordDepth, if_neg (show ¬ 9 + m + 1 ≤ 9 by omega),
          show 9 + m + 1 - 9 = m + 1 by omega] at ht₁
        refine ⟨?_, by linarith⟩
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [wordDepth_zero]
          linarith [h9.2]
        · simp only [wordDepth, if_neg (show ¬ 9 + m ≤ 9 by omega),
            Nat.add_sub_cancel_left] at ht₀
          linarith
      have hst := isStage_wordDepth w hm hu
      have hc : centres w (t - 1) = centres (a :: w) t ∘ Braid.BraidGroup.adjSwap n a.1 :=
        funext fun k => by
          rw [comp_apply, centres, centres, Braid.strand_cons_of_one_le a w _ h9.2,
            Braid.BraidGroup.adjSwap, Equiv.swap_apply_self]
      rw [IsStage, hc] at hst
      rw [wordFlips, show 9 + m = (letterFlips a).length + m by rw [length_letterFlips],
        List.take_length_add_append, ← List.map_take, after_append, IsStage]
      convert hst.rename (Braid.BraidGroup.adjSwap n a.1) (closeIndex a) using 1
      funext x
      obtain ⟨h', -⟩ := after_map (g := rename (Braid.BraidGroup.adjSwap n a.1))
        (closeIndex a).symm.injective ((wordFlips w).take m)
        (fun f hf => pair_ne_of_mem_wordFlips (List.mem_of_mem_take hf)) (rowTable n)
        (after (rowTable n) (letterFlips a)) (after_letterFlips_symm a)
      rw [← (closeIndex a).symm_apply_apply x, h', anticlockwise_renameTri,
        Equiv.apply_symm_apply]

/-- **The schedule of the flips of the open book of a word**: the excursions at rest at the depth
`0` and the flips of every letter at the times of its turn. -/
def bookSchedule : Schedule (bookWord w) (rowTable n) (bookFlips w) where
  depth j := wordDepth (bookWord w) (j - (staticFlips n).length)
  depth_zero := by simp [wordDepth_zero]
  depth_last := by
    rw [bookFlips, List.length_append,
      show (staticFlips n).length + (wordFlips (bookWord w)).length + 1 - (staticFlips n).length =
        (wordFlips (bookWord w)).length + 1 by omega]
    exact wordDepth_last _
  depth_le := fun {j} _ =>
    monotone_nat_of_le_succ (wordDepth_le_succ _) (Nat.sub_le_sub_right (Nat.le_succ j) _)
  isStage_depth := fun {j} hj t ht => by
    by_cases h : j < (staticFlips n).length
    · rw [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h, wordDepth_zero] at ht
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      obtain ⟨s, h₀, h₁, hle, hst, -⟩ := (runs_staticFlips n).1.exists_depth
      have hs : ∀ i, i ≤ (staticFlips n).length + 1 → 0 ≤ s i ∧ s i ≤ 0 := by
        intro i hi
        constructor
        · induction i with
          | zero => exact h₀.ge
          | succ i ih => exact (ih (by omega)).trans (hle i (by omega))
        · refine (Nat.decreasingInduction (motive := fun k _ => s k ≤ 0) (fun k hk ih =>
            (hle k (by omega)).trans ih) h₁.le hi)
      have := hst j h.le 0 ⟨(hs j (by omega)).2, (hs (j + 1) (by omega)).1⟩
      rw [bookFlips, List.take_append_of_le_length h.le]
      rw [show centres (bookWord w) 0 = slots n from funext fun k => Braid.strand_zero _ k]
      exact this
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [Nat.add_sub_cancel_left,
        show (staticFlips n).length + m + 1 - (staticFlips n).length = m + 1 by omega] at ht
      rw [bookFlips, List.length_append] at hj
      rw [bookFlips, List.take_length_add_append, after_append, (runs_staticFlips n).2]
      exact isStage_wordDepth _ (by omega) ht
  valid hj := (runs_bookFlips w).exists_depth.choose_spec.2.2.2.2 _ hj

/-- The layering of the open book of a word. -/
def bookLayering :
    Layering (page n) (innerPage n) fun p =>
      pageMonodromy w ((bookSchedule w).isotopy (1, p)) :=
  (bookSchedule w).layering (isCovering_bookFlips w)
    (fun _ => (congrFun (pageMonodromy_bookWord w) _).symm) (wordIndex (bookWord w))
    (bookFlips_closing w)

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
