/-
The homogeneous gauge whose level sets are the hooks of a clasp.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Tube
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# The gauge of the hooks

The round parts of the hooks of one sign are homothetic.  So they are the level sets of a
homogeneous gauge of the plane of the hook, continued by `|y|` above the height `0`, where the
legs are upright.

## Main definitions

* `FiniteTypeFoundations.Clasp.hookGauge`: the gauge.

## Main results

* `FiniteTypeFoundations.Clasp.hookGauge_hook`, `exists_hook`: its level sets are the hooks.
-/

open Set Real

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- The sum of the two absolute coordinates of the round part of the hook of size `1`. -/
def hookWeight (T : ℝ) : ℝ :=
  |hookSide T| + 3 / 5 * (1 - T * hookSide T)

/-- The parameter of the round part as a slope, continued by a shift outside `[-1, 1]`. -/
def hookSlope (T : ℝ) : ℝ :=
  hookSide T / hookWeight (max (-1) (min 1 T)) + (T - max (-1) (min 1 T))

theorem hookWeight_mem {T : ℝ} (hT : |T| ≤ 1) : hookWeight T ∈ Icc (3 / 5 : ℝ) 2 := by
  have h0 := mul_hookSide_nonneg T
  have h1 := abs_hookSide_le T
  have h2 : T * hookSide T ≤ |hookSide T| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hT
  simp only [hookWeight, mem_Icc]
  constructor <;> linarith [abs_nonneg (hookSide T)]

theorem abs_clamp (T : ℝ) : |max (-1 : ℝ) (min 1 T)| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_eq {T : ℝ} (hT : |T| ≤ 1) : max (-1 : ℝ) (min 1 T) = T := by
  rw [abs_le] at hT
  rw [min_eq_right hT.2, max_eq_right hT.1]

theorem hookSide_clamp (T : ℝ) : hookSide (max (-1) (min 1 T)) = hookSide T := by
  rcases le_total T (-1) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, hookSide_of_le le_rfl, hookSide_of_le h]
  rcases le_total 1 T with h' | h'
  · rw [min_eq_left h', max_eq_right (by norm_num), hookSide_of_ge le_rfl, hookSide_of_ge h']
  · rw [min_eq_right h', max_eq_right h]

theorem continuous_hookSlope : Continuous hookSlope := by
  have hC : Continuous hookSide := contDiff_hookSide.continuous
  have hw : Continuous hookWeight := by unfold hookWeight; fun_prop
  exact (hC.div (hw.comp (by fun_prop)) fun T =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (hookWeight_mem (abs_clamp T)).1)).add (by fun_prop)

theorem hookSlope_lt {T T' : ℝ} (h : -1 ≤ T) (h' : T' ≤ 1) (hlt : T < T') :
    hookSide T / hookWeight T < hookSide T' / hookWeight T' := by
  have hT : |T| ≤ 1 := abs_le.2 ⟨h, by linarith⟩
  have hT' : |T'| ≤ 1 := abs_le.2 ⟨by linarith, h'⟩
  have hw := (hookWeight_mem hT).1
  have hw' := (hookWeight_mem hT').1
  have hC := hookSide_lt h h' hlt
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  rcases le_or_gt 0 (hookSide T) with h0 | h0
  · simp only [hookWeight, abs_of_nonneg h0, abs_of_nonneg (h0.trans hC.le)]
    nlinarith [mul_nonneg (mul_nonneg h0 (h0.trans hC.le)) (sub_nonneg.2 hlt.le)]
  rcases le_or_gt (hookSide T') 0 with h1 | h1
  · simp only [hookWeight, abs_of_neg h0, abs_of_nonpos h1]
    nlinarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h0.le h1) (sub_nonneg.2 hlt.le)]
  · nlinarith [mul_neg_of_neg_of_pos h0 (lt_of_lt_of_le (by norm_num) hw' : 0 < hookWeight T'),
      mul_pos h1 (lt_of_lt_of_le (by norm_num) hw : 0 < hookWeight T)]

theorem hookSlope_eq {T : ℝ} (hT : |T| ≤ 1) : hookSlope T = hookSide T / hookWeight T := by
  rw [hookSlope, clamp_eq hT, sub_self, add_zero]

theorem hookSlope_one : hookSlope 1 = 1 := by
  rw [hookSlope_eq (by norm_num), hookWeight, hookSide_of_ge le_rfl]
  norm_num

theorem hookSlope_neg_one : hookSlope (-1) = -1 := by
  rw [hookSlope_eq (by norm_num), hookWeight, hookSide_of_le le_rfl]
  norm_num

theorem hookSlope_of_ge {T : ℝ} (hT : 1 ≤ T) : hookSlope T = T := by
  rw [hookSlope, min_eq_left hT, max_eq_right (by norm_num), hookWeight, hookSide_of_ge hT,
    hookSide_of_ge le_rfl]
  norm_num

theorem hookSlope_of_le {T : ℝ} (hT : T ≤ -1) : hookSlope T = T := by
  rw [hookSlope, min_eq_right (by linarith), max_eq_left hT, hookWeight, hookSide_of_le hT,
    hookSide_of_le le_rfl]
  norm_num

theorem strictMono_hookSlope : StrictMono hookSlope := by
  refine StrictMonoOn.Iic_union_Ici (a := (1 : ℝ)) ?_ fun a ha b hb hab => ?_
  · refine fun a ha b hb hab => ?_
    rw [mem_Iic] at ha hb
    rcases le_or_gt b (-1) with h | h
    · rw [hookSlope_of_le (hab.le.trans h), hookSlope_of_le h]; exact hab
    rcases le_or_gt a (-1) with h' | h'
    · calc hookSlope a ≤ -1 := by rw [hookSlope_of_le h']; exact h'
        _ = hookSlope (-1) := hookSlope_neg_one.symm
        _ < hookSlope b := by
          rw [hookSlope_eq (by norm_num), hookSlope_eq (abs_le.2 ⟨h.le, hb⟩)]
          exact hookSlope_lt le_rfl hb h
    · rw [hookSlope_eq (abs_le.2 ⟨h'.le, ha⟩), hookSlope_eq (abs_le.2 ⟨h.le, hb⟩)]
      exact hookSlope_lt h'.le hb hab
  · rw [hookSlope_of_ge (mem_Ici.1 ha), hookSlope_of_ge (mem_Ici.1 hb)]; exact hab

/-- The slope as an order isomorphism of the line. -/
def hookSlopeIso : ℝ ≃o ℝ :=
  strictMono_hookSlope.orderIsoOfSurjective hookSlope <| by
    refine continuous_hookSlope.surjective ?_ ?_
    · exact Filter.tendsto_id.congr' (Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop 1)
        fun T hT => (hookSlope_of_ge hT).symm)
    · exact Filter.tendsto_id.congr' (Filter.eventuallyEq_of_mem (Filter.Iic_mem_atBot (-1))
        fun T hT => (hookSlope_of_le hT).symm)

theorem hookSlopeIso_apply (T : ℝ) : hookSlopeIso T = hookSlope T := rfl

/-- The gauge of the hooks in the coordinates `(y, z)` of their plane. -/
def hookGauge (v : ℝ × ℝ) : ℝ :=
  (|v.1| + max 0 (-v.2)) / hookWeight (max (-1) (min 1
    (hookSlopeIso.symm (v.1 / (|v.1| + max 0 (-v.2))))))

theorem hookGauge_nonneg (v : ℝ × ℝ) : 0 ≤ hookGauge v :=
  div_nonneg (add_nonneg (abs_nonneg _) (le_max_left _ _))
    (le_trans (by norm_num) (hookWeight_mem (abs_clamp _)).1)

theorem hookGauge_bounds (v : ℝ × ℝ) :
    (|v.1| + max 0 (-v.2)) / 2 ≤ hookGauge v ∧
      hookGauge v ≤ 5 / 3 * (|v.1| + max 0 (-v.2)) := by
  have hD : 0 ≤ |v.1| + max 0 (-v.2) := add_nonneg (abs_nonneg _) (le_max_left _ _)
  obtain ⟨hw, hw'⟩ := hookWeight_mem (abs_clamp
    (hookSlopeIso.symm (v.1 / (|v.1| + max 0 (-v.2)))))
  refine ⟨div_le_div_of_nonneg_left hD (by linarith) hw', ?_⟩
  refine (div_le_div_of_nonneg_left hD (by norm_num) hw).trans ?_
  linarith

theorem continuous_hookGauge : Continuous hookGauge := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hD : |v.1| + max 0 (-v.2) = 0
  · rw [ContinuousAt, show hookGauge v = 0 by rw [hookGauge, hD, zero_div]]
    refine squeeze_zero hookGauge_nonneg (fun w => (hookGauge_bounds w).2) ?_
    have h : Filter.Tendsto (fun w : ℝ × ℝ => 5 / 3 * (|w.1| + max 0 (-w.2))) (nhds v)
        (nhds (5 / 3 * (|v.1| + max 0 (-v.2)))) :=
      (by fun_prop : Continuous fun w : ℝ × ℝ => 5 / 3 * (|w.1| + max 0 (-w.2))).tendsto v
    simpa [hD] using h
  · have hs : Continuous hookSlopeIso.symm := hookSlopeIso.symm.continuous
    have hw : Continuous hookWeight := by
      have hC : Continuous hookSide := contDiff_hookSide.continuous
      unfold hookWeight; fun_prop
    refine (by fun_prop : Continuous fun w : ℝ × ℝ => |w.1| + max 0 (-w.2)).continuousAt.div ?_
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (hookWeight_mem (abs_clamp _)).1))
    exact (hw.comp' (continuous_const.max (continuous_const.min hs))).continuousAt.comp'
      (continuous_fst.continuousAt.div (by fun_prop : Continuous fun w : ℝ × ℝ =>
        |w.1| + max 0 (-w.2)).continuousAt hD)

theorem hookGauge_smul {k : ℝ} (hk : 0 < k) (v : ℝ × ℝ) :
    hookGauge (k • v) = k * hookGauge v := by
  have e : |k * v.1| + max 0 (-(k * v.2)) = k * (|v.1| + max 0 (-v.2)) := by
    rw [abs_mul, abs_of_pos hk, mul_add, mul_max_of_nonneg _ _ hk.le, mul_zero, mul_neg]
  rw [hookGauge, hookGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, e,
    mul_div_mul_left _ _ hk.ne', mul_div_assoc]

/-- Above the height `0` the gauge is the distance to the middle. -/
theorem hookGauge_of_nonneg {v : ℝ × ℝ} (hv : 0 ≤ v.2) : hookGauge v = |v.1| := by
  rw [hookGauge, max_eq_left (show -v.2 ≤ 0 by linarith), add_zero]
  rcases eq_or_ne v.1 0 with h | h
  · simp [h]
  have e : hookWeight (max (-1) (min 1 (hookSlopeIso.symm (v.1 / |v.1|)))) = 1 := by
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [abs_of_neg h', div_neg, div_self h,
        show hookSlopeIso.symm (-1) = -1 from hookSlopeIso.symm_apply_eq.2 hookSlope_neg_one.symm,
        clamp_eq (by norm_num), hookWeight, hookSide_of_le le_rfl]
      norm_num
    · rw [abs_of_pos h', div_self h,
        show hookSlopeIso.symm 1 = 1 from hookSlopeIso.symm_apply_eq.2 hookSlope_one.symm,
        clamp_eq (by norm_num), hookWeight, hookSide_of_ge le_rfl]
      norm_num
  rw [e, div_one]

theorem hookHeight_neg_iff {T l : ℝ} (hl : 0 < l) : hookHeight T l < 0 ↔ |T| < 1 := by
  have hm : 0 < l + (1 / 3 - l) * smoothTransition (hookRise T) := by
    have h0 := smoothTransition.nonneg (hookRise T)
    have h1 := smoothTransition.le_one (hookRise T)
    rcases h0.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_nonneg hl.le (sub_nonneg.2 h1)]
  rw [hookHeight, ← not_le, ← not_le, ← hookRise_nonneg_iff, mul_nonneg_iff_of_pos_left (by norm_num),
    mul_nonneg_iff_of_pos_right hm]

/-- The hook of size `l` is on the level `l` of the gauge. -/
theorem hookGauge_hook {T l : ℝ} (hl : 0 < l) :
    hookGauge (l * hookSide T, hookHeight T l) = l := by
  rcases le_or_gt 1 |T| with hT | hT
  · rw [hookGauge_of_nonneg (not_lt.1 (mt (hookHeight_neg_iff hl).1 (not_lt.2 hT)))]
    have h1 : |hookSide T| = 1 := by
      rcases le_abs.1 hT with h | h
      · simp [hookSide_of_ge h]
      · simp [hookSide_of_le (show T ≤ -1 by linarith)]
    simp [abs_mul, h1, abs_of_pos hl]
  · have hR : hookRise T ≤ 0 := (not_le.1 (mt hookRise_nonneg_iff.1 (not_le.2 hT))).le
    have hw := (hookWeight_mem hT.le).1
    have e : |l * hookSide T| + max 0 (-hookHeight T l) = l * hookWeight T := by
      rw [max_eq_right (by linarith [(hookHeight_neg_iff hl).2 hT]), hookHeight_of_nonpos hR,
        hookRise, hookWeight, abs_mul, abs_of_pos hl]
      ring
    rw [hookGauge, e, mul_div_mul_left _ _ hl.ne', ← hookSlope_eq hT.le, ← hookSlopeIso_apply,
      OrderIso.symm_apply_apply, clamp_eq hT.le, mul_div_assoc, div_self (by linarith), mul_one]

/-- A point up to the height `1` on a positive level is on a hook between the faces. -/
theorem exists_hook {y z : ℝ} (hz : z ≤ 1) (hl : 0 < hookGauge (y, z)) :
    ∃ T ∈ Icc (-6 : ℝ) 6, y = hookGauge (y, z) * hookSide T ∧
      z = hookHeight T (hookGauge (y, z)) := by
  rcases lt_or_ge z 0 with hneg | hnn
  · have hzz : max 0 (-z) = -z := max_eq_right (by linarith)
    have hD : 0 < |y| + -z := add_pos_of_nonneg_of_pos (abs_nonneg y) (by linarith)
    set T := hookSlopeIso.symm (y / (|y| + -z)) with hTd
    have hsl : hookSlope T = y / (|y| + -z) := by
      rw [hTd, ← hookSlopeIso_apply, OrderIso.apply_symm_apply]
    have hT : |T| < 1 := by
      have hlt : |y / (|y| + -z)| < 1 := by
        rw [abs_div, abs_of_pos hD, div_lt_one hD]; linarith
      rw [← hsl, abs_lt] at hlt
      refine abs_lt.2 ⟨strictMono_hookSlope.lt_iff_lt.1 (by rw [hookSlope_neg_one]; exact hlt.1),
        strictMono_hookSlope.lt_iff_lt.1 (by rw [hookSlope_one]; exact hlt.2)⟩
    have hw : hookWeight T ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hookWeight_mem hT.le).1)
    have hG : hookGauge (y, z) = (|y| + -z) / hookWeight T := by
      simp only [hookGauge, hzz, ← hTd, clamp_eq hT.le]
    rw [hookSlope_eq hT.le, div_eq_div_iff hw hD.ne'] at hsl
    have hy : y = hookGauge (y, z) * hookSide T := by
      rw [hG]; field_simp; linarith
    have hR : hookRise T ≤ 0 := (not_le.1 (mt hookRise_nonneg_iff.1 (not_le.2 hT))).le
    refine ⟨T, ⟨by linarith [(abs_lt.1 hT).1], by linarith [(abs_lt.1 hT).2]⟩, hy, ?_⟩
    rw [hookHeight_of_nonpos hR]
    have e : |y| + -z = hookGauge (y, z) * hookWeight T := by rw [hG]; field_simp
    rw [hookWeight, mul_add] at e
    conv at e => lhs; rw [hy, abs_mul, abs_of_pos hl]
    rw [hookRise]
    linarith
  · rw [hookGauge_of_nonneg hnn] at hl ⊢
    have hy0 : y ≠ 0 := fun h => by simp [h] at hl
    have hc : Continuous fun T => hookHeight T |y| := by
      have := contDiff_hookRise.continuous
      unfold hookHeight; fun_prop
    have hend : ∀ T : ℝ, |T| = 6 → hookHeight T |y| = 1 := fun T hT => by
      rw [hookHeight_of_one_le (by rw [hookRise_eq (by rw [hT]; norm_num), hT]; norm_num),
        hookRise_eq (by rw [hT]; norm_num), hT]
      norm_num
    have hmid : ∀ T : ℝ, |T| = 1 → hookHeight T |y| = 0 := fun T hT => by
      rw [hookHeight, hookRise_eq hT.ge, hT]; ring
    rcases lt_or_gt_of_ne hy0 with h | h
    · obtain ⟨T, hT, hTz⟩ := intermediate_value_Icc' (show (-6 : ℝ) ≤ -1 by norm_num) hc.continuousOn
        (show z ∈ Icc (hookHeight (-1) |y|) (hookHeight (-6) |y|) by
          rw [hmid _ (by norm_num), hend _ (by norm_num)]; exact ⟨hnn, hz⟩)
      refine ⟨T, ⟨hT.1, by linarith [hT.2]⟩, ?_, hTz.symm⟩
      simp [hookSide_of_le hT.2, abs_of_neg h]
    · obtain ⟨T, hT, hTz⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 6 by norm_num) hc.continuousOn
        (show z ∈ Icc (hookHeight 1 |y|) (hookHeight 6 |y|) by
          rw [hmid _ (by norm_num), hend _ (by norm_num)]; exact ⟨hnn, hz⟩)
      refine ⟨T, ⟨by linarith [hT.1], hT.2⟩, ?_, hTz.symm⟩
      simp [hookSide_of_ge hT.1, abs_of_pos h]

end Clasp

end FiniteTypeFoundations

end
