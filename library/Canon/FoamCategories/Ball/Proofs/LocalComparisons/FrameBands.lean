/-
Bands round finitely many levels.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Real.Basic

/-!
# Bands round finitely many levels

An interval with finitely many marked levels is divided, at levels that avoid a given finite set,
into intervals with one marked level each.

## Main results

* `FloerLinks.InnerMoves.exists_bands`: the intervals.
-/

open Set

namespace FloerLinks.InnerMoves

/-- An interval is cut into intervals round single levels. -/
theorem exists_bands (W : Finset ℝ) (lo : ℝ) {V : Finset ℝ} {hi : ℝ} (hne : V.Nonempty)
    (hV : ∀ v ∈ V, v ∈ Ioo lo hi) :
    ∃ (T : Finset ℝ) (a b : ℝ → ℝ), (∀ t ∈ T, t ∈ Ioo lo hi ∧ t ∉ W) ∧
      (∀ v ∈ V, a v ∈ insert lo (insert hi T) ∧ b v ∈ insert lo (insert hi T) ∧ lo ≤ a v ∧
        b v ≤ hi ∧ v ∈ Ioo (a v) (b v) ∧ (∀ t ∈ T, t ∉ Ioo (a v) (b v)) ∧
        ∀ u ∈ V, u ∈ Icc (a v) (b v) → u = v) ∧
      ∀ y ∈ Icc lo hi, ∃ v ∈ V, y ∈ Icc (a v) (b v) := by
  classical
  induction V using Finset.induction_on_max generalizing hi with
  | empty => simp at hne
  | insert m s hlt ih =>
    have hm := hV m (Finset.mem_insert_self m s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨∅, fun _ => lo, fun _ => hi, by simp, fun v hv => ?_, fun y hy => ?_⟩
      · simp only [insert_empty_eq, Finset.mem_singleton] at hv
        subst hv
        exact ⟨by simp, by simp, le_rfl, le_rfl, hm, by simp, by simp⟩
      · exact ⟨m, Finset.mem_insert_self _ _, hy⟩
    have hmax : s.max' hs < m := hlt _ (s.max'_mem hs)
    obtain ⟨t, ht, htW⟩ := (Set.Ioo_infinite hmax).exists_notMem_finset W
    have hst : ∀ v ∈ s, v < t := fun v hv => (s.le_max' v hv).trans_lt ht.1
    have hlot : lo < t := (hV _ (Finset.mem_insert_of_mem (s.max'_mem hs))).1.trans ht.1
    obtain ⟨T, a, b, hT, hband, hcover⟩ := ih hs fun v hv =>
      ⟨(hV v (Finset.mem_insert_of_mem hv)).1, hst v hv⟩
    have hne' : ∀ v ∈ s, v ≠ m := fun v hv => (hlt v hv).ne
    refine ⟨insert t T, Function.update a m t, Function.update b m hi, fun u hu => ?_,
      fun v hv => ?_, fun y hy => ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ⟨⟨hlot, ht.2.trans hm.2⟩, htW⟩
      · exact ⟨⟨(hT u hu).1.1, (hT u hu).1.2.trans (ht.2.trans hm.2)⟩, (hT u hu).2⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · simp only [Function.update_self]
        refine ⟨by simp, by simp, hlot.le, le_rfl, ⟨ht.2, hm.2⟩, fun u hu h => ?_,
          fun u hu h => ?_⟩
        · rcases Finset.mem_insert.1 hu with rfl | hu
          exacts [lt_irrefl _ h.1, lt_asymm h.1 (hT u hu).1.2]
        · exact (Finset.mem_insert.1 hu).resolve_right fun hu => (hst u hu).not_ge h.1
      obtain ⟨hav, hbv, ha, hb, hin, hgap, huniq⟩ := hband v hv
      simp only [Function.update_of_ne (hne' v hv)]
      refine ⟨?_, ?_, ha, hb.trans (ht.2.trans hm.2).le, hin, fun u hu h => ?_, fun u hu h => ?_⟩
      · simp only [Finset.mem_insert] at hav ⊢
        tauto
      · simp only [Finset.mem_insert] at hbv ⊢
        tauto
      · rcases Finset.mem_insert.1 hu with rfl | hu
        exacts [h.2.not_ge hb, hgap u hu h]
      · rcases Finset.mem_insert.1 hu with rfl | hu
        exacts [absurd (h.2.trans hb) ht.2.not_ge, huniq u hu h]
    · rcases le_or_gt y t with hyt | hyt
      · obtain ⟨v, hv, hyv⟩ := hcover y ⟨hy.1, hyt⟩
        exact ⟨v, Finset.mem_insert_of_mem hv, by
          simpa only [Function.update_of_ne (hne' v hv)] using hyv⟩
      · exact ⟨m, Finset.mem_insert_self _ _, by
          simpa only [Function.update_self] using ⟨hyt.le, hy.2⟩⟩

end FloerLinks.InnerMoves
