/-
Drawings with the sideways curves of the handle and other heights.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Handle
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Stagewise
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Other heights on the handle

The sideways coordinates of the handle change only where a ribbon turns, so they make a drawing
with any heights that rise and fall on the same pieces and keep to their sides of the coupons.
These conditions are convex in the heights, so all such drawings have one value.

## Main definitions

* `DefectTQFT.FRS.levelledBox lo hi`: the rectangles of the handle between other levels.
* `DefectTQFT.FRS.IsHandleHeights w lo hi`: the conditions on heights and levels.

## Main results

* `DefectTQFT.FRS.IsHandleHeights.isGood`: they give a diagram.
* `DefectTQFT.FRS.IsHandleHeights.presentedVal_eq`: all of these have one value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace DefectTQFT.FRS

/-- The rectangles of the handle, moved to the levels `lo` and `hi`. -/
def levelledBox (lo hi : Fin 3 → ℝ) (c : Fin 3) : GridBox :=
  ⟨(handleBox c).left, lo c, (handleBox c).width, hi c - lo c⟩

/-- Heights along the ribbons of the handle, monotone away from its turns and beside its
coupons, which lie between the levels `lo` and `hi`. -/
structure IsHandleHeights (w : Fin 6 → ℝ → ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  contDiff : ∀ r, ContDiff ℝ ∞ (w r)
  levels : 0 < lo 0 ∧ lo 0 < hi 0 ∧ hi 0 < lo 1 ∧ lo 1 < hi 1 ∧ hi 1 < lo 2 ∧ lo 2 < hi 2 ∧
    hi 2 < 40
  ends : w 0 0 = 0 ∧ w 0 1 = lo 0 ∧ w 1 0 = lo 1 ∧ w 1 1 = lo 0 ∧ w 2 0 = hi 0 ∧ w 2 1 = 0 ∧
    w 3 0 = hi 1 ∧ w 3 1 = lo 2 ∧ w 4 0 = 40 ∧ w 4 1 = lo 2 ∧ w 5 0 = hi 2 ∧ w 5 1 = 40
  rise : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (w 0) s ∧ 0 < deriv (w 3) s ∧ 0 < deriv (w 5) s
  fall₁ : ∀ s ∈ Icc (0 : ℝ) (20 / 29 - 1 / 10), deriv (w 1) s < 0
  rise₁ : ∀ s ∈ Icc (20 / 29 + 1 / 10 : ℝ) 1, 0 < deriv (w 1) s
  low₁ : ∀ s ∈ Ico (20 / 29 - 1 / 10 : ℝ) 1, w 1 s < lo 0
  pos₁ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < w 1 s
  above₁ : ∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ s' ∈ Icc (0 : ℝ) 1, w 2 s' < w 1 s
  rise₂ : ∀ s ∈ Icc (0 : ℝ) (4 / 13 - 1 / 5), 0 < deriv (w 2) s
  fall₂ : ∀ s ∈ Icc (4 / 13 + 1 / 5 : ℝ) 1, deriv (w 2) s < 0
  high₂ : ∀ s ∈ Ioc (0 : ℝ) (4 / 13), hi 0 < w 2 s
  pos₂ : ∀ s ∈ Ico (0 : ℝ) 1, 0 < w 2 s
  fall₄ : ∀ s ∈ Icc (0 : ℝ) (1 / 2), deriv (w 4) s < 0
  rise₄ : ∀ s ∈ Icc (7 / 8 : ℝ) 1, 0 < deriv (w 4) s
  low₄ : ∀ s ∈ Ico (11 / 16 : ℝ) 1, w 4 s < lo 2
  lt₄ : ∀ s ∈ Ioc (0 : ℝ) 1, w 4 s < 40
  above₄ : ∀ s ∈ Icc (0 : ℝ) (2 / 5), ∀ s' ∈ Icc (0 : ℝ) 1, w 3 s < w 4 s'

variable {w w' : Fin 6 → ℝ → ℝ} {lo hi lo' hi' : Fin 3 → ℝ}

/-! ### The sideways curves -/

theorem smoothStep_middle (a b : ℝ) (hab : a < b) : smoothStep a b ((a + b) / 2) = 1 / 2 := by
  rw [smoothStep, show ((a + b) / 2 - a) / (b - a) = 1 / 2 by
    field_simp [(sub_pos.2 hab).ne']; ring, Real.smoothTransition,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  field_simp
  ring

theorem smoothStep_mem_Ioo {a b s : ℝ} (hs : s ∈ Ioo a b) : smoothStep a b s ∈ Ioo (0 : ℝ) 1 := by
  have hab := hs.1.trans hs.2
  have h1 := smoothStep_lt hab (c := (a + s) / 2) ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
    (show a < (a + s) / 2 by linarith [hs.1]) (show (a + s) / 2 ≤ s by linarith [hs.1])
  have h2 := smoothStep_lt hab (c := (s + b) / 2) ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
    (show s < (s + b) / 2 by linarith [hs.2]) (show (s + b) / 2 ≤ b by linarith [hs.2])
  rw [smoothStep_of_le hab le_rfl] at h1
  rw [smoothStep_of_ge hab le_rfl] at h2
  exact ⟨h1, h2⟩

theorem injOn_smoothStep (a b : ℝ) : InjOn (smoothStep a b) (Ioo a b) := by
  rcases le_or_gt b a with h | h
  · simp [Ioo_eq_empty (not_lt.2 h)]
  · exact ((strictMonoOn_of_deriv_pos (convex_Icc a b)
      (contDiff_smoothStep a b).continuous.continuousOn fun x hx => by
        rw [interior_Icc] at hx
        exact deriv_smoothStep_pos h hx).mono Ioo_subset_Icc_self).injOn

theorem handleAcross_one (s : ℝ) :
    handleAcross 1 s ∈ Icc (20 : ℝ) 36 ∧ (1 / 16 ≤ s → 32 ≤ handleAcross 1 s) ∧
      (1 / 16 ≤ s → s ≤ 20 / 29 - 1 / 10 → handleAcross 1 s = 36) ∧
      (20 / 29 + 1 / 10 ≤ s → handleAcross 1 s = 32) ∧
      (s ∈ Ioo (20 / 29 - 1 / 10) (20 / 29 + 1 / 10) → handleAcross 1 s ∈ Ioo (32 : ℝ) 36) := by
  simp only [handleAcross, mem_Icc, mem_Ioo]
  have a := smoothStep_nonneg (1 / 30) (1 / 16) s
  have a' := smoothStep_le_one (1 / 30) (1 / 16) s
  have b := smoothStep_nonneg (20 / 29 - 1 / 10) (20 / 29 + 1 / 10) s
  have b' := smoothStep_le_one (20 / 29 - 1 / 10) (20 / 29 + 1 / 10) s
  refine ⟨⟨?_, by linarith⟩, fun h => ?_, fun h h' => ?_, fun h => ?_, fun h => ?_⟩
  · rcases le_total s (1 / 16) with h | h
    · rw [smoothStep_of_le (a := 20 / 29 - 1 / 10) (by norm_num) (by linarith)]
      linarith
    · rw [smoothStep_of_ge (a := 1 / 30) (by norm_num) h]
      linarith
  · rw [smoothStep_of_ge (a := 1 / 30) (by norm_num) h]
    linarith
  · rw [smoothStep_of_ge (a := 1 / 30) (by norm_num) h,
      smoothStep_of_le (a := 20 / 29 - 1 / 10) (by norm_num) h']
    norm_num
  · rw [smoothStep_of_ge (a := 1 / 30) (by norm_num) (by linarith),
      smoothStep_of_ge (a := 20 / 29 - 1 / 10) (by norm_num) h]
    norm_num
  · rw [smoothStep_of_ge (a := 1 / 30) (by norm_num) (by linarith [h.1])]
    obtain ⟨h1, h2⟩ := smoothStep_mem_Ioo (mem_Ioo.2 h)
    constructor <;> linarith

theorem handleAcross_two (s : ℝ) :
    handleAcross 2 s ∈ Icc (10 : ℝ) 30 ∧ (s ≤ 4 / 13 - 1 / 5 → handleAcross 2 s = 30) ∧
      (4 / 13 + 1 / 5 ≤ s → handleAcross 2 s = 10) ∧ (4 / 13 ≤ s → handleAcross 2 s ≤ 20) ∧
      (s ∈ Ioo (4 / 13 - 1 / 5) (4 / 13 + 1 / 5) → handleAcross 2 s ∈ Ioo (10 : ℝ) 30) := by
  simp only [handleAcross, mem_Icc, mem_Ioo]
  have a := smoothStep_nonneg (4 / 13 - 1 / 5) (4 / 13 + 1 / 5) s
  have a' := smoothStep_le_one (4 / 13 - 1 / 5) (4 / 13 + 1 / 5) s
  refine ⟨⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [smoothStep_of_le (by norm_num) h]
    norm_num
  · rw [smoothStep_of_ge (by norm_num) h]
    norm_num
  · have := monotone_smoothStep (show (4 / 13 - 1 / 5 : ℝ) < 4 / 13 + 1 / 5 by norm_num)
      (show (4 / 13 - 1 / 5 + (4 / 13 + 1 / 5)) / 2 ≤ s by linarith)
    rw [smoothStep_middle _ _ (by norm_num)] at this
    linarith
  · obtain ⟨h1, h2⟩ := smoothStep_mem_Ioo (mem_Ioo.2 h)
    constructor <;> linarith

theorem handleAcross_three (s : ℝ) :
    handleAcross 3 s ∈ Icc (20 : ℝ) 32 ∧ (2 / 5 ≤ s → handleAcross 3 s = 32) := by
  simp only [handleAcross, mem_Icc]
  have a := smoothStep_nonneg (1 / 6) (2 / 5) s
  have a' := smoothStep_le_one (1 / 6) (2 / 5) s
  refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
  rw [smoothStep_of_ge (by norm_num) h]
  norm_num

theorem handleAcross_four (s : ℝ) :
    handleAcross 4 s ∈ Icc (10 : ℝ) 30 ∧ (s ≤ 1 / 2 → handleAcross 4 s = 10) ∧
      (7 / 8 ≤ s → handleAcross 4 s = 30) ∧ (s ≤ 11 / 16 → handleAcross 4 s ≤ 20) ∧
      (s ∈ Ioo (1 / 2) (7 / 8) → handleAcross 4 s ∈ Ioo (10 : ℝ) 30) := by
  simp only [handleAcross, mem_Icc, mem_Ioo]
  have a := smoothStep_nonneg (1 / 2) (7 / 8) s
  have a' := smoothStep_le_one (1 / 2) (7 / 8) s
  refine ⟨⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [smoothStep_of_le (by norm_num) h]
    norm_num
  · rw [smoothStep_of_ge (by norm_num) h]
    norm_num
  · have := monotone_smoothStep (show (1 / 2 : ℝ) < 7 / 8 by norm_num)
      (show s ≤ (1 / 2 + 7 / 8) / 2 by linarith)
    rw [smoothStep_middle _ _ (by norm_num)] at this
    linarith
  · obtain ⟨h1, h2⟩ := smoothStep_mem_Ioo (mem_Ioo.2 h)
    constructor <;> linarith

namespace IsHandleHeights

variable (H : IsHandleHeights w lo hi)

include H

theorem strictMonoOn (r : Fin 6) {l l' : ℝ} (h : ∀ s ∈ Icc l l', 0 < deriv (w r) s) :
    StrictMonoOn (w r) (Icc l l') :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (H.contDiff r).continuous.continuousOn
    fun s hs => h s (interior_subset hs)

theorem strictAntiOn (r : Fin 6) {l l' : ℝ} (h : ∀ s ∈ Icc l l', deriv (w r) s < 0) :
    StrictAntiOn (w r) (Icc l l') :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (H.contDiff r).continuous.continuousOn
    fun s hs => h s (interior_subset hs)

/-- The heights that the ribbons reach. -/
theorem bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (0 ≤ w 0 s ∧ w 0 s ≤ lo 0 ∧ (w 0 s = lo 0 → s = 1) ∧ (w 0 s = 0 → s = 0)) ∧
    (0 < w 1 s ∧ w 1 s ≤ lo 1 ∧ (lo 1 ≤ w 1 s → s = 0)) ∧
    (0 ≤ w 2 s ∧ w 2 s < lo 1 ∧ (s ≠ 1 → 0 < w 2 s)) ∧
    (hi 1 ≤ w 3 s ∧ w 3 s ≤ lo 2 ∧ (w 3 s = hi 1 → s = 0) ∧ (w 3 s = lo 2 → s = 1)) ∧
    (hi 1 < w 4 s ∧ w 4 s ≤ 40 ∧ (s ≠ 0 → w 4 s < 40)) ∧
    (hi 2 ≤ w 5 s ∧ w 5 s ≤ 40 ∧ (w 5 s = hi 2 → s = 0) ∧ (w 5 s = 40 → s = 1)) := by
  obtain ⟨-, -, -, -, -, -, -⟩ := H.levels
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have key : ∀ r, (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (w r) t) →
      w r 0 ≤ w r s ∧ w r s ≤ w r 1 ∧ (w r s = w r 0 → s = 0) ∧ (w r s = w r 1 → s = 1) :=
    fun r hr =>
      ⟨(H.strictMonoOn r hr).monotoneOn h0 hs hs.1, (H.strictMonoOn r hr).monotoneOn hs h1 hs.2,
        fun e => (H.strictMonoOn r hr).injOn hs h0 e,
        fun e => (H.strictMonoOn r hr).injOn hs h1 e⟩
  obtain ⟨a1, a2, a3, a4⟩ := key 0 fun t ht => (H.rise t ht).1
  obtain ⟨b1, b2, b3, b4⟩ := key 3 fun t ht => (H.rise t ht).2.1
  obtain ⟨c1, c2, c3, c4⟩ := key 5 fun t ht => (H.rise t ht).2.2
  have hlt : ∀ t ∈ Ioc (0 : ℝ) 1, w 1 t < lo 1 := fun t ht => by
    rcases le_or_gt t (20 / 29 - 1 / 10) with h | h
    · exact e10 ▸ H.strictAntiOn 1 H.fall₁ ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, h⟩ ht.1
    · rcases ht.2.eq_or_lt with rfl | h'
      · linarith [H.levels]
      · linarith [H.low₁ t ⟨h.le, h'⟩, H.levels]
  refine ⟨⟨by linarith, by linarith, fun e => a4 (e.trans e01.symm),
    fun e => a3 (e.trans e00.symm)⟩,
    ⟨H.pos₁ s hs, ?_, fun h => ?_⟩, ⟨?_, ?_, fun h => H.pos₂ s ⟨hs.1, hs.2.lt_of_ne h⟩⟩,
    ⟨by linarith, by linarith, fun e => b3 (e.trans e30.symm), fun e => b4 (e.trans e31.symm)⟩,
    ⟨?_, ?_, fun h => H.lt₄ s ⟨hs.1.lt_of_ne (Ne.symm h), hs.2⟩⟩,
    ⟨by linarith, by linarith, fun e => c3 (e.trans e50.symm), fun e => c4 (e.trans e51.symm)⟩⟩
  · rcases hs.1.eq_or_lt with h | h
    · rw [← h, e10]
    · exact (hlt s ⟨h, hs.2⟩).le
  · by_contra hne
    linarith [hlt s ⟨hs.1.lt_of_ne (Ne.symm hne), hs.2⟩]
  · rcases hs.2.eq_or_lt with h | h
    · rw [h, e21]
    · exact (H.pos₂ s ⟨hs.1, h⟩).le
  · exact e10 ▸ H.above₁ 0 ⟨le_rfl, by norm_num⟩ s hs
  · exact e30 ▸ H.above₄ 0 ⟨le_rfl, by norm_num⟩ s hs
  · rcases hs.1.eq_or_lt with h | h
    · rw [← h, e40]
    · exact (H.lt₄ s ⟨h, hs.2⟩).le

/-- Where a ribbon is horizontal it moves sideways. -/
theorem regular (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : deriv (w r) s = 0) :
    deriv (handleAcross r) s ≠ 0 := by
  have hd : ∀ {a b : ℝ}, DifferentiableAt ℝ (smoothStep a b) s := fun {a b} =>
    (contDiff_smoothStep a b).differentiable (by simp) s
  fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h ⊢
  · exact absurd h (H.rise s hs).1.ne'
  · have h1 : 20 / 29 - 1 / 10 < s := by
      by_contra hc
      linarith [H.fall₁ s ⟨hs.1, not_lt.1 hc⟩]
    have h2 : s < 20 / 29 + 1 / 10 := by
      by_contra hc
      linarith [H.rise₁ s ⟨not_lt.1 hc, hs.2⟩]
    simp only [handleAcross]
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_const_add, deriv_const_mul _ hd,
      deriv_const_mul _ hd, deriv_smoothStep_of_gt (by norm_num) (by linarith)]
    linarith [deriv_smoothStep_pos (a := 20 / 29 - 1 / 10) (b := 20 / 29 + 1 / 10)
      (by norm_num) (show s ∈ Ioo _ _ from ⟨h1, h2⟩)]
  · have h1 : 4 / 13 - 1 / 5 < s := by
      by_contra hc
      linarith [H.rise₂ s ⟨hs.1, not_lt.1 hc⟩]
    have h2 : s < 4 / 13 + 1 / 5 := by
      by_contra hc
      linarith [H.fall₂ s ⟨not_lt.1 hc, hs.2⟩]
    simp only [handleAcross]
    rw [deriv_const_sub, deriv_const_mul _ hd]
    linarith [deriv_smoothStep_pos (a := 4 / 13 - 1 / 5) (b := 4 / 13 + 1 / 5)
      (by norm_num) (show s ∈ Ioo _ _ from ⟨h1, h2⟩)]
  · exact absurd h (H.rise s hs).2.1.ne'
  · have h1 : 1 / 2 < s := by
      by_contra hc
      linarith [H.fall₄ s ⟨hs.1, not_lt.1 hc⟩]
    have h2 : s < 7 / 8 := by
      by_contra hc
      linarith [H.rise₄ s ⟨not_lt.1 hc, hs.2⟩]
    simp only [handleAcross]
    rw [deriv_const_add, deriv_const_mul _ hd]
    linarith [deriv_smoothStep_pos (a := 1 / 2) (b := 7 / 8)
      (by norm_num) (show s ∈ Ioo _ _ from ⟨h1, h2⟩)]
  · exact absurd h (H.rise s hs).2.2.ne'

/-- No ribbon meets itself. -/
theorem injOn (r : Fin 6) : InjOn (fun s => (handleAcross r s, w r s)) (Icc (0 : ℝ) 1) := by
  intro s hs s' hs' e
  by_contra hne
  wlog hlt : s < s' generalizing s s'
  · exact this hs' hs e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have key : ∀ {l l' : ℝ}, (∀ t ∈ Icc l l', 0 < deriv (w r) t) ∨
      (∀ t ∈ Icc l l', deriv (w r) t < 0) → l ≤ s → s' ≤ l' → False := fun {l l'} h h1 h2 =>
    hne (h.elim (fun h => (H.strictMonoOn r h).injOn ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ e2)
      fun h => (H.strictAntiOn r h).injOn ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ e2)
  fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e1 e2 key
  · exact key (Or.inl fun t ht => (H.rise t ht).1) hs.1 hs'.2
  · obtain ⟨-, -, a3, a4, a5⟩ := handleAcross_one s
    obtain ⟨-, b2, b3, b4, b5⟩ := handleAcross_one s'
    by_cases hA : s' ≤ 20 / 29 - 1 / 10
    · exact key (Or.inr H.fall₁) hs.1 hA
    push Not at hA
    by_cases hsmall : s < 1 / 16
    · have h1 := H.above₁ s ⟨hs.1, hsmall.le⟩ 0 (left_mem_Icc.2 zero_le_one)
      have := H.levels
      have := H.ends
      rcases hs'.2.eq_or_lt with h | h
      · rw [h] at e2
        linarith
      · linarith [H.low₁ s' ⟨hA.le, h⟩]
    push Not at hsmall
    by_cases hC : 20 / 29 + 1 / 10 ≤ s
    · exact key (Or.inl H.rise₁) hC hs'.2
    push Not at hC
    by_cases hB' : 20 / 29 + 1 / 10 ≤ s'
    · rw [b4 hB'] at e1
      by_cases hs1 : s ≤ 20 / 29 - 1 / 10
      · linarith [a3 hsmall hs1]
      · linarith [(a5 ⟨not_le.1 hs1, hC⟩).1]
    push Not at hB'
    by_cases hs1 : s ≤ 20 / 29 - 1 / 10
    · linarith [a3 hsmall hs1, (b5 ⟨hA, hB'⟩).2]
    · simp only [handleAcross] at e1
      rw [smoothStep_of_ge (a := 1 / 30) (t := s) (by norm_num) hsmall,
        smoothStep_of_ge (a := 1 / 30) (t := s') (by norm_num) (by linarith)] at e1
      exact hne (injOn_smoothStep _ _ ⟨not_le.1 hs1, hC⟩ ⟨hA, hB'⟩ (by linarith))
  · obtain ⟨-, a2, a3, -, a5⟩ := handleAcross_two s
    obtain ⟨-, b2, b3, -, b5⟩ := handleAcross_two s'
    by_cases hA : s' ≤ 4 / 13 - 1 / 5
    · exact key (Or.inl H.rise₂) hs.1 hA
    by_cases hC : 4 / 13 + 1 / 5 ≤ s
    · exact key (Or.inr H.fall₂) hC hs'.2
    push Not at hA hC
    by_cases hs1 : s ≤ 4 / 13 - 1 / 5
    · by_cases hB' : 4 / 13 + 1 / 5 ≤ s'
      · linarith [a2 hs1, b3 hB']
      · linarith [a2 hs1, (b5 ⟨hA, not_le.1 hB'⟩).2]
    by_cases hB' : 4 / 13 + 1 / 5 ≤ s'
    · linarith [b3 hB', (a5 ⟨not_le.1 hs1, hC⟩).1]
    · simp only [handleAcross] at e1
      exact hne (injOn_smoothStep _ _ ⟨not_le.1 hs1, hC⟩ ⟨hA, not_le.1 hB'⟩ (by linarith))
  · exact key (Or.inl fun t ht => (H.rise t ht).2.1) hs.1 hs'.2
  · obtain ⟨-, a2, a3, -, a5⟩ := handleAcross_four s
    obtain ⟨-, b2, b3, -, b5⟩ := handleAcross_four s'
    by_cases hA : s' ≤ 1 / 2
    · exact key (Or.inr H.fall₄) hs.1 hA
    by_cases hC : 7 / 8 ≤ s
    · exact key (Or.inl H.rise₄) hC hs'.2
    push Not at hA hC
    by_cases hs1 : s ≤ 1 / 2
    · by_cases hB' : 7 / 8 ≤ s'
      · linarith [a2 hs1, b3 hB']
      · linarith [a2 hs1, (b5 ⟨hA, not_le.1 hB'⟩).1]
    by_cases hB' : 7 / 8 ≤ s'
    · linarith [b3 hB', (a5 ⟨not_le.1 hs1, hC⟩).2]
    · simp only [handleAcross] at e1
      exact hne (injOn_smoothStep _ _ ⟨not_le.1 hs1, hC⟩ ⟨hA, not_le.1 hB'⟩ (by linarith))
  · exact key (Or.inl fun t ht => (H.rise t ht).2.2) hs.1 hs'.2

/-- Different ribbons do not meet. -/
theorem injective (r r' : Fin 6) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e1 : handleAcross r s = handleAcross r' s') (e2 : w r s = w r' s') : r = r' ∧ s = s' := by
  suffices h : r = r' from ⟨h, H.injOn r hs hs' (by subst h; exact Prod.ext e1 e2)⟩
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := H.levels
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  -- the middle of the arc of the handle is above the bottom line
  have p01 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      handleAcross 0 t = handleAcross 1 t' → w 0 t ≠ w 1 t' := fun t ht t' ht' e e' => by
    have h := (handleAcross_one t').2.1
    have h' : t' < 1 / 16 := not_le.1 fun hc => by
      have := h hc
      simp only [handleAcross] at e this
      linarith
    have h2 := H.above₁ t' ⟨ht'.1, h'.le⟩ 0 h0
    linarith [(H.bounds ht).1.2.1]
  have p02 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      handleAcross 0 t = handleAcross 2 t' → w 0 t ≠ w 2 t' := fun t ht t' ht' e e' => by
    obtain ⟨-, h2, -, h4, -⟩ := handleAcross_two t'
    have h' : t' < 4 / 13 := not_le.1 fun hc => by
      have := h4 hc
      simp only [handleAcross] at e this
      linarith
    rcases ht'.1.eq_or_lt with h | h
    · rw [← h] at e'
      linarith [(H.bounds ht).1.2.1]
    · linarith [(H.bounds ht).1.2.1, H.high₂ t' ⟨h, h'.le⟩]
  have p12 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      handleAcross 1 t = handleAcross 2 t' → w 1 t ≠ w 2 t' := fun t ht t' ht' e e' => by
    have h' : t < 1 / 16 := not_le.1 fun hc => by
      linarith [(handleAcross_one t).2.1 hc, (handleAcross_two t').1.2]
    linarith [H.above₁ t ⟨ht.1, h'.le⟩ t' ht']
  have p34 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      handleAcross 3 t = handleAcross 4 t' → w 3 t ≠ w 4 t' := fun t ht t' ht' e e' => by
    have h' : t < 2 / 5 := not_le.1 fun hc => by
      linarith [(handleAcross_three t).2 hc, (handleAcross_four t').1.2]
    linarith [H.above₄ t ⟨ht.1, h'.le⟩ t' ht']
  have p35 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, w 3 t ≠ w 5 t' := fun t ht t' ht' e' => by
    linarith [(H.bounds ht).2.2.2.1.2.1, (H.bounds ht').2.2.2.2.2.1]
  have p45 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      handleAcross 4 t = handleAcross 5 t' → w 4 t ≠ w 5 t' := fun t ht t' ht' e e' => by
    have h' : 11 / 16 < t := not_le.1 fun hc => by
      have := (handleAcross_four t).2.2.2.1 hc
      simp only [handleAcross] at e this
      linarith
    rcases ht.2.eq_or_lt with h | h
    · rw [h] at e'
      linarith [(H.bounds ht').2.2.2.2.2.1]
    · linarith [H.low₄ t ⟨h'.le, h⟩, (H.bounds ht').2.2.2.2.2.1]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := H.bounds hs
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := H.bounds hs'
  fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e1 e2 ⊢
  all_goals exfalso
  all_goals first
    | linarith
    | exact p01 _ hs _ hs' e1 e2 | exact p01 _ hs' _ hs e1.symm e2.symm
    | exact p02 _ hs _ hs' e1 e2 | exact p02 _ hs' _ hs e1.symm e2.symm
    | exact p12 _ hs _ hs' e1 e2 | exact p12 _ hs' _ hs e1.symm e2.symm
    | exact p34 _ hs _ hs' e1 e2 | exact p34 _ hs' _ hs e1.symm e2.symm
    | exact p35 _ hs _ hs' e2 | exact p35 _ hs' _ hs e2.symm
    | exact p45 _ hs _ hs' e1 e2 | exact p45 _ hs' _ hs e1.symm e2.symm

theorem mem (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    handleAcross r s ∈ Ioo (0 : ℝ) 40 ∧
      (w r s ∈ Ioo (0 : ℝ) 40 ∨ ∃ e, handleGraph.IsFree (r, e) ∧ s = level e) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := H.levels
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := H.bounds hs
  have c1 := (handleAcross_one s).1
  have c2 := (handleAcross_two s).1
  have c3 := (handleAcross_three s).1
  have c4 := (handleAcross_four s).1
  simp only [mem_Icc] at c1 c2 c3 c4
  have c0 : handleAcross 0 s = 30 ∧ handleAcross 5 s = 30 := ⟨rfl, rfl⟩
  fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    by_cases h : s = 0
    · exact Or.inr ⟨false, (handle_isFree_iff _).2 (Or.inl rfl), h⟩
    · exact Or.inl ⟨a0.1.lt_of_ne fun e => h (a0.2.2.2 e.symm), by linarith⟩
  · exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨a1.1, by linarith⟩⟩
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    by_cases h : s = 1
    · exact Or.inr ⟨true, (handle_isFree_iff _).2 (Or.inr (Or.inl rfl)), h⟩
    · exact Or.inl ⟨a2.2.2 h, by linarith⟩
  · exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    by_cases h : s = 0
    · exact Or.inr ⟨false, (handle_isFree_iff _).2 (Or.inr (Or.inr (Or.inl rfl))), h⟩
    · exact Or.inl ⟨by linarith, a4.2.2 h⟩
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    by_cases h : s = 1
    · exact Or.inr ⟨true, (handle_isFree_iff _).2 (Or.inr (Or.inr (Or.inr rfl))), h⟩
    · exact Or.inl ⟨by linarith, a5.2.1.lt_of_ne fun e => h (a5.2.2.2 e)⟩

/-- The ribbons meet the coupons at their bases only. -/
theorem avoids (r : Fin 6) (c : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : handleAcross r s ∈
      Icc (levelledBox lo hi c).left ((levelledBox lo hi c).left + (levelledBox lo hi c).width))
    (hw : w r s ∈
      Icc (levelledBox lo hi c).bottom
        ((levelledBox lo hi c).bottom + (levelledBox lo hi c).height)) :
    ∃ e top, (r, e) ∈ handleLegs c top ∧ s = level e ∧
      w r s = (levelledBox lo hi c).base top := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := H.levels
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := H.bounds hs
  simp only [levelledBox, add_sub_cancel, GridBox.base, mem_Icc] at hu hw ⊢
  have base : ∀ c : Fin 3, ∀ top : Bool, lo c + (hi c - lo c) * level top =
      if top then hi c else lo c := fun c top => by cases top <;> simp [level]
  simp only [base]
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, handleBox] at hu hw ⊢
  all_goals try (exfalso; linarith)
  · have h : s = 1 := a0.2.2.1 (by linarith)
    exact ⟨true, false, by decide, h, by simp [h, e01]⟩
  · have h : s = 1 := by
      rcases le_or_gt s (1 / 16) with h | h
      · linarith [H.above₁ s ⟨hs.1, h⟩ 0 (left_mem_Icc.2 zero_le_one)]
      rcases le_or_gt s (20 / 29 - 1 / 10) with h' | h'
      · linarith [(handleAcross_one s).2.2.1 h.le h']
      rcases hs.2.eq_or_lt with h1 | h1
      · exact h1
      · linarith [H.low₁ s ⟨h'.le, h1⟩]
    exact ⟨true, false, by decide, h, by simp [h, e11]⟩
  · have h : s = 0 := a1.2.2 (by linarith)
    exact ⟨false, false, by decide, h, by simp [h, e10]⟩
  · have h : s = 0 := by
      by_contra hne
      have hpos := hs.1.lt_of_ne (Ne.symm hne)
      rcases le_or_gt s (4 / 13) with h | h
      · linarith [H.high₂ s ⟨hpos, h⟩]
      · linarith [(handleAcross_two s).2.2.2.1 h.le]
    exact ⟨false, true, by decide, h, by simp [h, e20]⟩
  · have h : s = 0 := a3.2.2.1 (by linarith)
    exact ⟨false, true, by decide, h, by simp [h, e30]⟩
  · have h : s = 1 := a3.2.2.2 (by linarith)
    exact ⟨true, false, by decide, h, by simp [h, e31]⟩
  · have h : s = 1 := by
      by_contra hne
      rcases le_or_gt s (11 / 16) with h | h
      · linarith [(handleAcross_four s).2.2.2.1 h]
      · linarith [H.low₄ s ⟨h.le, hs.2.lt_of_ne hne⟩]
    exact ⟨true, false, by decide, h, by simp [h, e41]⟩
  · have h : s = 0 := a5.2.2.1 (by linarith)
    exact ⟨false, true, by decide, h, by simp [h, e50]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N U U' : C} (f' : N ⊗ U' ⟶ M) (h : (U'ᘁ : C) ⟶ U) (f : M ⊗ U ⟶ N)

/-- **The heights give a diagram.** -/
theorem isGood : (gridCurves handleGraph handleAcross w (levelledBox lo hi)).IsGood
    (handleColouring f' h f) (stripEnds M N) (stripEnds M N) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := H.levels
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  refine isGood_gridCurves (fun _ => rfl) contDiff_handleAcross H.contDiff
    (fun r s hs => H.regular r hs) (fun r r' s hs s' hs' => H.injective r r' hs hs')
    ?_ ?_ (fun r c s hs => H.avoids r c hs) ?_ (fun r s hs => H.mem r hs) ?_ ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> simp only [levelledBox, handleBox, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · show ∀ c c' : Fin 3, _
    intro c c' hne
    fin_cases c <;> fin_cases c' <;> first
      | exact absurd rfl hne
      | (simp only [levelledBox, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
         first | (left; linarith) | (right; linarith))
  · show ∀ (c : Fin 3) (top : Bool), _
    intro c top
    have e : handleAcross 1 0 = 20 ∧ handleAcross 3 0 = 20 ∧ handleAcross 1 1 = 32 ∧
        handleAcross 3 1 = 32 ∧ handleAcross 2 0 = 30 ∧ handleAcross 4 1 = 30 := by
      simp only [handleAcross]
      norm_num [smoothStep_of_le, smoothStep_of_ge]
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := e
    have d := H.rise 0 h0
    have d' := H.rise 1 h1
    have f1 := H.fall₁ 0 ⟨le_rfl, by norm_num⟩
    have r1 := H.rise₁ 1 ⟨by norm_num, le_rfl⟩
    have r2 := H.rise₂ 0 ⟨le_rfl, by norm_num⟩
    have r4 := H.rise₄ 1 ⟨by norm_num, le_rfl⟩
    fin_cases c <;> cases top
    · refine ⟨[30, 32], List.Pairwise.sortedLT (by norm_num), by norm_num [levelledBox, handleBox],
        .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil)⟩ <;>
        simp [levelledBox, GridBox.base, level, outward, u3, e01, e11, r1, d'] <;> rfl
    · refine ⟨[30], List.Pairwise.sortedLT (by simp), by norm_num [levelledBox, handleBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        simp [levelledBox, GridBox.base, level, outward, u5, e20, r2]
    · refine ⟨[20], List.Pairwise.sortedLT (by simp), by norm_num [levelledBox, handleBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        simp [levelledBox, GridBox.base, level, outward, u1, e10, f1]
    · refine ⟨[20], List.Pairwise.sortedLT (by simp), by norm_num [levelledBox, handleBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        simp [levelledBox, GridBox.base, level, outward, u2, e30, d]
    · refine ⟨[30, 32], List.Pairwise.sortedLT (by norm_num), by norm_num [levelledBox, handleBox],
        .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil)⟩ <;>
        simp [levelledBox, GridBox.base, level, outward, u4, u6, e31, e41, d', r4]
    · refine ⟨[30], List.Pairwise.sortedLT (by simp), by norm_num [levelledBox, handleBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        simp [levelledBox, GridBox.base, level, outward, e50, d] <;> rfl
  · intro b hb
    obtain ⟨top, a, ha, hc, hd, hu, hv, hev⟩ := handle_free M N U U' f' h f b hb
    refine ⟨top, a, ha, hc, hd, hu, ?_, hev⟩
    rw [← hv]
    rcases (handle_isFree_iff b).1 hb with rfl | rfl | rfl | rfl <;>
      simp [level, handleHeight, quadHeight, e00, e21, e40, e51] <;> norm_num
  · intro top a ha
    obtain ⟨b, hb, hp⟩ := (handleCurves_isGood f' h f).covered top a ha
    obtain ⟨hu, hv⟩ := Prod.mk.inj hp
    change handleAcross b.1 (level b.2) / 40 = _ at hu
    change handleHeight b.1 (level b.2) / 40 = _ at hv
    refine ⟨b, hb, by linarith, ?_⟩
    rw [show 40 * level top = handleHeight b.1 (level b.2) by linarith]
    rcases (handle_isFree_iff b).1 hb with rfl | rfl | rfl | rfl <;>
      simp [level, handleHeight, quadHeight, e00, e21, e40, e51] <;> norm_num

end IsHandleHeights

namespace IsHandleHeights

/-- **The conditions are convex.** -/
theorem combine (H : IsHandleHeights w lo hi) (H' : IsHandleHeights w' lo' hi') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsHandleHeights (fun r s => (1 - u) * w r s + u * w' r s) (fun c => (1 - u) * lo c + u * lo' c)
      fun c => (1 - u) * hi c + u * hi' c := by
  have m : ∀ {a b a' b' : ℝ}, a < b → a' < b' →
      (1 - u) * a + u * a' < (1 - u) * b + u * b' := fun h h' => interp_lt_interp h h' hu
  have p : ∀ {b b' : ℝ}, 0 < b → 0 < b' → 0 < (1 - u) * b + u * b' := fun h h' => by
    simpa using m h h'
  have n : ∀ {a a' : ℝ}, a < 0 → a' < 0 → (1 - u) * a + u * a' < 0 := fun h h' => by
    simpa using m h h'
  have hd : ∀ r s, deriv (fun s => (1 - u) * w r s + u * w' r s) s =
      (1 - u) * deriv (w r) s + u * deriv (w' r) s := fun r s =>
    ((((H.contDiff r).differentiable (by simp) s).hasDerivAt.const_mul (1 - u)).add
      (((H'.contDiff r).differentiable (by simp) s).hasDerivAt.const_mul u)).deriv
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := H.levels
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := H'.levels
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  obtain ⟨f00, f01, f10, f11, f20, f21, f30, f31, f40, f41, f50, f51⟩ := H'.ends
  constructor
  case contDiff =>
    exact fun r => (contDiff_const.mul (H.contDiff r)).add (contDiff_const.mul (H'.contDiff r))
  case levels =>
    refine ⟨p l1 k1, m l2 k2, m l3 k3, m l4 k4, m l5 k5, m l6 k6, ?_⟩
    linarith [m l7 k7]
  case ends =>
    simp only [e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51, f00, f01, f10, f11, f20,
      f21, f30, f31, f40, f41, f50, f51]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  case rise =>
    intro s hs
    simp only [hd]
    exact ⟨p (H.rise s hs).1 (H'.rise s hs).1, p (H.rise s hs).2.1 (H'.rise s hs).2.1,
      p (H.rise s hs).2.2 (H'.rise s hs).2.2⟩
  case fall₁ => exact fun s hs => by rw [hd]; exact n (H.fall₁ s hs) (H'.fall₁ s hs)
  case rise₁ => exact fun s hs => by rw [hd]; exact p (H.rise₁ s hs) (H'.rise₁ s hs)
  case low₁ => exact fun s hs => m (H.low₁ s hs) (H'.low₁ s hs)
  case pos₁ => exact fun s hs => p (H.pos₁ s hs) (H'.pos₁ s hs)
  case above₁ => exact fun s hs s' hs' => m (H.above₁ s hs s' hs') (H'.above₁ s hs s' hs')
  case rise₂ => exact fun s hs => by rw [hd]; exact p (H.rise₂ s hs) (H'.rise₂ s hs)
  case fall₂ => exact fun s hs => by rw [hd]; exact n (H.fall₂ s hs) (H'.fall₂ s hs)
  case high₂ => exact fun s hs => m (H.high₂ s hs) (H'.high₂ s hs)
  case pos₂ => exact fun s hs => p (H.pos₂ s hs) (H'.pos₂ s hs)
  case fall₄ => exact fun s hs => by rw [hd]; exact n (H.fall₄ s hs) (H'.fall₄ s hs)
  case rise₄ => exact fun s hs => by rw [hd]; exact p (H.rise₄ s hs) (H'.rise₄ s hs)
  case low₄ => exact fun s hs => m (H.low₄ s hs) (H'.low₄ s hs)
  case lt₄ => exact fun s hs => by linarith [m (H.lt₄ s hs) (H'.lt₄ s hs)]
  case above₄ => exact fun s hs s' hs' => m (H.above₄ s hs s' hs') (H'.above₄ s hs s' hs')

end IsHandleHeights

/-- The heights of the handle satisfy them. -/
theorem isHandleHeights_handle : IsHandleHeights handleHeight (fun c => (handleBox c).bottom)
    fun c => (handleBox c).bottom + (handleBox c).height := by
  have hmono : ∀ {a b c l l' : ℝ}, 0 < b + 2 * c * l → 0 < b + 2 * c * l' →
      ∀ s ∈ Icc l l', 0 < deriv (quadHeight a b c) s := fun {a b c l l'} h h' s hs => by
    rw [deriv_quadHeight]
    rcases le_total 0 c with hc | hc <;> nlinarith [hs.1, hs.2]
  have hanti : ∀ {a b c l l' : ℝ}, b + 2 * c * l < 0 → b + 2 * c * l' < 0 →
      ∀ s ∈ Icc l l', deriv (quadHeight a b c) s < 0 := fun {a b c l l'} h h' s hs => by
    rw [deriv_quadHeight]
    rcases le_total 0 c with hc | hc <;> nlinarith [hs.1, hs.2]
  constructor
  case contDiff => exact contDiff_handleHeight
  case levels => norm_num [handleBox]
  case ends => norm_num [handleBox, handleHeight, quadHeight]
  case rise => exact fun s hs => ⟨hmono (by norm_num) (by norm_num) s hs,
    hmono (by norm_num) (by norm_num) s hs, hmono (by norm_num) (by norm_num) s hs⟩
  case fall₁ => exact hanti (by norm_num) (by norm_num)
  case rise₁ => exact hmono (by norm_num) (by norm_num)
  case rise₂ => exact hmono (by norm_num) (by norm_num)
  case fall₂ => exact hanti (by norm_num) (by norm_num)
  case fall₄ => exact hanti (by norm_num) (by norm_num)
  case rise₄ => exact hmono (by norm_num) (by norm_num)
  all_goals intro s hs
  all_goals simp only [handleHeight, quadHeight, handleBox, mem_Icc, mem_Ico, mem_Ioc] at hs ⊢
  all_goals try intro t ht
  · nlinarith
  · nlinarith [sq_nonneg (29 * s - 20)]
  · nlinarith [sq_nonneg (13 * t - 4)]
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith [sq_nonneg (16 * t - 11)]

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {M N U U' : C} {f' : N ⊗ U' ⟶ M} {h : (U'ᘁ : C) ⟶ U} {f : M ⊗ U ⟶ N}

/-- **All these drawings have one value.** -/
theorem IsHandleHeights.presentedVal_eq (hθ : TensorCat.IsRibbon θ)
    (H : IsHandleHeights w lo hi) (H' : IsHandleHeights w' lo' hi')
    {T T' : Diagram (stripEnds M N) (stripEnds M N)}
    (hT : T.shape = (gridCurves handleGraph handleAcross w (levelledBox lo hi)).shape
      (handleColouring f' h f))
    (hT' : T'.shape = (gridCurves handleGraph handleAcross w' (levelledBox lo' hi')).shape
      (handleColouring f' h f)) :
    T.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      T'.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) := by
  refine PlanarCurves.presentedVal_eq_of_family hθ (fun u => gridCurves handleGraph handleAcross
    (fun r s => (1 - u) * w r s + u * w' r s)
    (levelledBox (fun c => (1 - u) * lo c + u * lo' c) fun c => (1 - u) * hi c + u * hi' c))
    (fun r => ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_)
    (fun u hu => (H.combine H' hu).isGood f' h f) _ _ (hT.trans ?_) (hT'.trans ?_)
  · exact ((contDiff_handleAcross r).comp contDiff_snd |>.div_const 40).prodMk
      ((((contDiff_const.sub contDiff_fst).mul ((H.contDiff r).comp contDiff_snd)).add
        (contDiff_fst.mul ((H'.contDiff r).comp contDiff_snd))).div_const 40)
  · exact ((contDiff_const.add (contDiff_const.mul contDiff_snd.fst)).div_const 40)
  · exact (((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)).div_const 40
  · exact ((((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)).sub (((contDiff_const.sub contDiff_id).mul
        contDiff_const).add (contDiff_id.mul contDiff_const))).div_const 40
  · simp
  · simp

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The handle is one of these drawings. -/
theorem handleDrawing_shape : (handleDrawing f' h f).shape =
    (gridCurves handleGraph handleAcross handleHeight
      (levelledBox (fun c => (handleBox c).bottom)
        fun c => (handleBox c).bottom + (handleBox c).height)).shape (handleColouring f' h f) := by
  rw [show levelledBox (fun c => (handleBox c).bottom)
      (fun c => (handleBox c).bottom + (handleBox c).height) = handleBox from
    funext fun c => by simp [levelledBox]]
  rfl

end Value

end DefectTQFT.FRS

end
