/-
Times on a band outside the middles of two strands of a crossing.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Canon.Skein.BoundaryTangle

/-!
# Times between the strands of a crossing

The middle of a strand with speed `v` about the time `t` of its band takes the times within
`5 / 2 * |v|` of `t`.  Two such middles without a common time leave free the way from a tip of each
to an end of a rectangle, and on an annulus the way from a tip of the first to one of the second.

## Main definitions and results

* `Skein.MarkedBridge.alongMap`: the part of a band between two times.
* `Skein.MarkedBridge.exists_free_ends`, `Skein.MarkedBridge.exists_free_segment`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Skein.MarkedBridge

/-! ### Parts of bands -/

/-- The change of parameters to the part of a band between the times `r` and `r'`. -/
def alongMap (r r' : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (r + (r' - r) * p.1, p.2)

/-- The change of parameters is smooth. -/
theorem contDiff_alongMap (r r' : ℝ) : ContDiff ℝ ∞ (alongMap r r') :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd

/-- Its times lie between the two given ones. -/
theorem mem_uIcc_alongMap (r r' : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (alongMap r r' p).1 ∈ uIcc r r' := by
  rw [← segment_eq_uIcc, segment_eq_image']
  exact ⟨p.1, hp.1, by simp [alongMap, mul_comm]⟩

/-- Its differential. -/
theorem fderiv_alongMap (r r' : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (alongMap r r') p v = ((r' - r) * v.1, v.2) := by
  have h : HasFDerivAt (alongMap r r')
      (((r' - r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hasFDerivAt_fst.const_mul (r' - r)).const_add r).prodMk hasFDerivAt_snd
  rw [h.fderiv]
  simp

/-- Between different times its differential is injective. -/
theorem alongMap_fderiv_injective {r r' : ℝ} (hne : r ≠ r') (p : ℝ × ℝ) :
    Injective (fderiv ℝ (alongMap r r') p) := by
  intro v w e
  rw [fderiv_alongMap, fderiv_alongMap] at e
  exact Prod.ext (mul_left_cancel₀ (sub_ne_zero.2 hne.symm) (congrArg Prod.fst e :))
    (congrArg Prod.snd e :)

/-! ### Times free of the middles -/

/-- The sign of a speed. -/
theorem exists_sign_mul_eq {v : ℝ} (hv : v ≠ 0) :
    ∃ σ : ℝ, |σ| = 1 ∧ v * σ = |v| := by
  rcases hv.lt_or_gt with h | h
  · exact ⟨-1, by simp, by rw [abs_of_neg h]; ring⟩
  · exact ⟨1, by simp, by rw [abs_of_pos h]; ring⟩

/-- The times of the middle of a strand of speed `v` about the time `t`. -/
theorem abs_mul_mem_middle {t v : ℝ} (hv : v ≠ 0) {X : ℝ} (hX : |X| < 5 / 2) :
    t + v * X ∈ Ioo (t - 5 / 2 * |v|) (t + 5 / 2 * |v|) := by
  have h : |v * X| < 5 / 2 * |v| := by
    rw [abs_mul]
    nlinarith [abs_pos.2 hv]
  exact ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩

/-- Every time between is one of the middle. -/
theorem exists_middle_eq {t v : ℝ} (hv : v ≠ 0) {r : ℝ}
    (hr : r ∈ Ioo (t - 5 / 2 * |v|) (t + 5 / 2 * |v|)) : ∃ X : ℝ, |X| < 5 / 2 ∧ r = t + v * X := by
  refine ⟨(r - t) / v, ?_, by field_simp; ring⟩
  rw [abs_div, div_lt_iff₀ (abs_pos.2 hv), abs_lt]
  constructor <;> linarith [hr.1, hr.2]

/-- Middles without a common time follow one another. -/
theorem not_mem_both_middles {t v t' v' : ℝ} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (hd : ∀ X Y : ℝ, |X| < 5 / 2 → |Y| < 5 / 2 → t + v * X ≠ t' + v' * Y) :
    t + 5 / 2 * |v| ≤ t' - 5 / 2 * |v'| ∨ t' + 5 / 2 * |v'| ≤ t - 5 / 2 * |v| := by
  by_contra h
  push Not at h
  obtain ⟨r, hr₁, hr₂⟩ := exists_between (show max (t - 5 / 2 * |v|) (t' - 5 / 2 * |v'|) <
      min (t + 5 / 2 * |v|) (t' + 5 / 2 * |v'|) from max_lt
    (lt_min (by linarith [abs_pos.2 hv]) (by linarith [h.2]))
    (lt_min (by linarith [h.1]) (by linarith [abs_pos.2 hv'])))
  obtain ⟨X, hX, rfl⟩ := exists_middle_eq (t := t) hv
    ⟨(le_max_left _ _).trans_lt hr₁, hr₂.trans_le (min_le_left _ _)⟩
  obtain ⟨Y, hY, e⟩ := exists_middle_eq (t := t') hv'
    ⟨(le_max_right _ _).trans_lt hr₁, hr₂.trans_le (min_le_right _ _)⟩
  exact hd X Y hX hY e

/-- Two strands on rectangles: from a tip of each an end is reached outside their middles. -/
theorem exists_free_ends {t v t' v' : ℝ} {P : Prop} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (ht : ∀ X ∈ Icc (-3 : ℝ) 3, t + v * X ∈ Icc (0 : ℝ) 1)
    (ht' : ∀ X ∈ Icc (-3 : ℝ) 3, t' + v' * X ∈ Icc (0 : ℝ) 1)
    (hd : P → ∀ X Y : ℝ, |X| < 5 / 2 → |Y| < 5 / 2 → t + v * X ≠ t' + v' * Y) :
    ∃ e e' σ τ : ℝ, (e = 0 ∨ e = 1) ∧ (e' = 0 ∨ e' = 1) ∧ |σ| = 1 ∧ |τ| = 1 ∧
      t + v * (5 / 2 * σ) ≠ e ∧ t' + v' * (5 / 2 * τ) ≠ e' ∧
      (∀ r ∈ uIcc e (t + v * (5 / 2 * σ)), ∀ X : ℝ, |X| < 5 / 2 →
        r ≠ t + v * X ∧ (P → r ≠ t' + v' * X)) ∧
      ∀ r ∈ uIcc e' (t' + v' * (5 / 2 * τ)), ∀ X : ℝ, |X| < 5 / 2 →
        r ≠ t' + v' * X ∧ (P → r ≠ t + v * X) := by
  obtain ⟨s, hs, es⟩ := exists_sign_mul_eq hv
  obtain ⟨s', hs', es'⟩ := exists_sign_mul_eq hv'
  have hb : ∀ {u w σ : ℝ}, (∀ X ∈ Icc (-3 : ℝ) 3, u + w * X ∈ Icc (0 : ℝ) 1) → |σ| = 1 →
      w * σ = |w| → w ≠ 0 →
      0 < u - 5 / 2 * |w| ∧ u + 5 / 2 * |w| < 1 := by
    intro u w σ h hσ e hw
    obtain ⟨hσ₁, hσ₂⟩ := abs_le.1 hσ.le
    have h1 := (h (-3 * σ) ⟨by linarith, by linarith⟩).1
    have h2 := (h (3 * σ) ⟨by linarith, by linarith⟩).2
    rw [show w * (-3 * σ) = -3 * |w| by rw [← e]; ring] at h1
    rw [show w * (3 * σ) = 3 * |w| by rw [← e]; ring] at h2
    exact ⟨by linarith [abs_pos.2 hw], by linarith [abs_pos.2 hw]⟩
  obtain ⟨hlo, hhi⟩ := hb ht hs es hv
  obtain ⟨hlo', hhi'⟩ := hb ht' hs' es' hv'
  have em : t + v * (5 / 2 * -s) = t - 5 / 2 * |v| := by rw [← es]; ring
  have ep : t + v * (5 / 2 * s) = t + 5 / 2 * |v| := by rw [← es]; ring
  have em' : t' + v' * (5 / 2 * -s') = t' - 5 / 2 * |v'| := by rw [← es']; ring
  have ep' : t' + v' * (5 / 2 * s') = t' + 5 / 2 * |v'| := by rw [← es']; ring
  by_cases hord : P → t + 5 / 2 * |v| ≤ t' - 5 / 2 * |v'|
  · refine ⟨0, 1, -s, s', .inl rfl, .inr rfl, by rwa [abs_neg], hs', by rw [em]; exact hlo.ne',
      by rw [ep']; exact hhi'.ne, fun r hr X hX => ?_, fun r hr X hX => ?_⟩
    · rw [em, uIcc_of_le hlo.le] at hr
      refine ⟨fun e => ?_, fun hP e => ?_⟩
      · linarith [(abs_mul_mem_middle (t := t) hv hX).1, hr.2]
      · linarith [(abs_mul_mem_middle (t := t') hv' hX).1, hr.2, hord hP, abs_nonneg v]
    · rw [ep', uIcc_of_ge hhi'.le] at hr
      refine ⟨fun e => ?_, fun hP e => ?_⟩
      · linarith [(abs_mul_mem_middle (t := t') hv' hX).2, hr.1]
      · linarith [(abs_mul_mem_middle (t := t) hv hX).2, hr.1, hord hP, abs_nonneg v']
  · obtain ⟨hP, hlt⟩ := Classical.not_imp.1 hord
    have ho := (not_mem_both_middles hv hv' (hd hP)).resolve_left hlt
    refine ⟨1, 0, s, -s', .inr rfl, .inl rfl, hs, by rwa [abs_neg], by rw [ep]; exact hhi.ne,
      by rw [em']; exact hlo'.ne', fun r hr X hX => ?_, fun r hr X hX => ?_⟩
    · rw [ep, uIcc_of_ge hhi.le] at hr
      refine ⟨fun e => ?_, fun _ e => ?_⟩
      · linarith [(abs_mul_mem_middle (t := t) hv hX).2, hr.1]
      · linarith [(abs_mul_mem_middle (t := t') hv' hX).2, hr.1, abs_nonneg v]
    · rw [em', uIcc_of_le hlo'.le] at hr
      refine ⟨fun e => ?_, fun _ e => ?_⟩
      · linarith [(abs_mul_mem_middle (t := t') hv' hX).1, hr.2]
      · linarith [(abs_mul_mem_middle (t := t) hv hX).1, hr.2, abs_nonneg v']

/-- Two strands on one annulus: a tip of the first reaches one of the second outside all
middles. -/
theorem exists_free_segment {t v t' v' : ℝ} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (hd : ∀ X Y : ℝ, |X| < 5 / 2 → |Y| < 5 / 2 → ∀ k : ℤ, t + v * X ≠ t' + v' * Y + k)
    (hs : ∀ X Y : ℝ, |X| < 5 / 2 → |Y| < 5 / 2 → ∀ k : ℤ, k ≠ 0 →
      t + v * X ≠ t + v * Y + k) :
    ∃ σ τ : ℝ, |σ| = 1 ∧ |τ| = 1 ∧ ∃ k : ℤ,
      ∀ r ∈ uIcc (t + v * (5 / 2 * σ)) (t' + v' * (5 / 2 * τ) + k), ∀ X : ℝ, |X| < 5 / 2 →
        ∀ k' : ℤ, t + v * X ≠ r + k' ∧ t' + v' * X ≠ r + k' := by
  obtain ⟨s, hs₁, es⟩ := exists_sign_mul_eq hv
  obtain ⟨s', hs₁', es'⟩ := exists_sign_mul_eq hv'
  set ρ := 5 / 2 * |v|
  set ρ' := 5 / 2 * |v'|
  have hρ : 0 < ρ := mul_pos (by norm_num) (abs_pos.2 hv)
  have hρ' : 0 < ρ' := mul_pos (by norm_num) (abs_pos.2 hv')
  set k : ℤ := ⌈(t + ρ) - (t' - ρ')⌉
  have hk₁ : t + ρ ≤ t' - ρ' + k := by
    linarith [Int.le_ceil ((t + ρ) - (t' - ρ'))]
  have hk₂ : t' - ρ' + k - 1 < t + ρ := by
    linarith [Int.ceil_lt_add_one ((t + ρ) - (t' - ρ'))]
  refine ⟨s, -s', hs₁, by rwa [abs_neg], k, fun r hr X hX k' => ?_⟩
  rw [show t + v * (5 / 2 * s) = t + ρ by simp only [ρ, ← es]; ring,
    show t' + v' * (5 / 2 * -s') + k = t' - ρ' + k by simp only [ρ', ← es']; ring,
    uIcc_of_le hk₁] at hr
  -- translates of the second middle meet the first nowhere
  have hsep : ∀ l : ℤ, t + ρ ≤ t' - ρ' + l ∨ t' + ρ' + l ≤ t - ρ := by
    intro l
    have h := not_mem_both_middles (t := t) (t' := t' + l) hv hv' fun X Y hX hY e =>
      hd X Y hX hY l (by linarith)
    rcases h with h | h
    · exact .inl (by simp only [ρ, ρ']; linarith)
    · exact .inr (by simp only [ρ, ρ']; linarith)
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h1 : t - ρ < t + v * X := (abs_mul_mem_middle (t := t) hv hX).1
    have h2 : t + v * X < t + ρ := (abs_mul_mem_middle (t := t) hv hX).2
    have hstep : ∀ l : ℤ, l ≠ 0 → t + ρ ≤ t - ρ + l ∨ t + ρ + l ≤ t - ρ := by
      intro l hl
      have h := not_mem_both_middles (t := t) (t' := t + l) hv hv fun X Y hX hY e =>
        hs X Y hX hY l hl (by linarith)
      rcases h with h | h
      · exact .inl (by simp only [ρ]; linarith)
      · exact .inr (by simp only [ρ]; linarith)
    rcases lt_trichotomy k' 0 with hk | hk | hk
    · have hk' : (k' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      rcases hsep (k - 1) with h | h
      · push_cast at h
        linarith
      · push_cast at h
        linarith [hr.2]
    · subst hk
      push_cast at e
      linarith [hr.1]
    · have hk' : (1 : ℝ) ≤ k' := by exact_mod_cast hk
      linarith [hr.1]
  · have h1 : t' - ρ' < t' + v' * X := (abs_mul_mem_middle (t := t') hv' hX).1
    have h2 : t' + v' * X < t' + ρ' := (abs_mul_mem_middle (t := t') hv' hX).2
    rcases le_or_gt k (-k') with hk | hk
    · have hk' : (k : ℝ) ≤ -k' := by exact_mod_cast hk
      linarith [hr.2]
    · have hk' : (-k' : ℝ) ≤ k - 1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      rcases hsep (-k') with h | h
      · push_cast at h
        linarith
      · push_cast at h
        linarith [hr.1]

end Skein.MarkedBridge
