/-
The profile of a hanging arc: one lowest point, legs in the plane of the feet.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Straighten

/-!
# The profile of a hanging arc

The height of an arc falls until the parameter one half and rises after it; at the lowest point
the arc crosses over from the left foot to the right one.

## Main results

* `FiniteTypeFoundations.LineCap.injOn_legProfile`: the projection of an arc is injective.
* `FiniteTypeFoundations.LineCap.legHeight_ge_quarter`: where the legs are.
-/

open Set
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.LineCap

theorem smoothTransition_lt_half {x : ℝ} (h : x < 1 / 2) : smoothTransition x < 1 / 2 := by
  have hh : smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
    linarith [Canon.smoothTransition_one_sub (1 / 2 : ℝ),
      show smoothTransition (1 - 1 / 2 : ℝ) = smoothTransition (1 / 2) by norm_num]
  rcases le_or_gt x 0 with h0 | h0
  · rw [Real.smoothTransition.zero_of_nonpos h0]
    norm_num
  · exact hh ▸ Canon.smoothTransition_strictMonoOn ⟨h0.le, by linarith⟩ (by norm_num) h

theorem half_lt_smoothTransition {x : ℝ} (h : 1 / 2 < x) : 1 / 2 < smoothTransition x := by
  linarith [smoothTransition_lt_half (show 1 - x < 1 / 2 by linarith),
    Canon.smoothTransition_one_sub x]

theorem smoothTransition_half : smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
  linarith [Canon.smoothTransition_one_sub (1 / 2 : ℝ),
    show smoothTransition (1 - 1 / 2 : ℝ) = smoothTransition (1 / 2) by norm_num]

theorem crossOver_arg_lt {t : ℝ} (h : t < 1 / 2) : 4 * bendDepth t - 1 / 3 < 1 / 2 := by
  rcases le_total t (1 / 3) with h' | h'
  · linarith [monotone_bendDepth h', bendDepth_of_ge (le_refl (1 / 3 : ℝ))]
  · linarith [bendDepth_of_ge h']

theorem crossOver_arg_gt {t : ℝ} (h : 1 / 2 < t) : 1 / 2 < 4 * bendDepth t - 1 / 3 := by
  linarith [bendDepth_of_ge (show 1 / 3 ≤ t by linarith)]

/-- The slope of the height. -/
theorem deriv_legHeight_neg {t : ℝ} (h : t < 1 / 2) : deriv legHeight t < 0 := by
  rw [(hasDerivAt_legHeight t).deriv]
  nlinarith [smoothTransition_lt_half (crossOver_arg_lt h),
    Real.smoothTransition.le_one (12 * t - 3), Real.smoothTransition.nonneg (12 * t - 3),
    Real.smoothTransition.nonneg (4 * bendDepth t - 1 / 3)]

theorem deriv_legHeight_pos {t : ℝ} (h : 1 / 2 < t) : 0 < deriv legHeight t := by
  rw [(hasDerivAt_legHeight t).deriv,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 12 * t - 3 by linarith)]
  linarith [half_lt_smoothTransition (crossOver_arg_gt h)]

theorem deriv_legHeight_half : deriv legHeight (1 / 2) = 0 := by
  rw [(hasDerivAt_legHeight _).deriv, bendDepth_of_ge (by norm_num),
    Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 12 * (1 / 2) - 3 by norm_num)]
  norm_num [smoothTransition_half]

theorem deriv_legHeight_eq_zero {t : ℝ} (h : deriv legHeight t = 0) : t = 1 / 2 := by
  rcases lt_trichotomy t (1 / 2) with h' | h' | h'
  · exact absurd h (deriv_legHeight_neg h').ne
  · exact h'
  · exact absurd h (deriv_legHeight_pos h').ne'

theorem strictAntiOn_legHeight : StrictAntiOn legHeight (Iic (1 / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Iic _) contDiff_legHeight.continuous.continuousOn fun t ht =>
    deriv_legHeight_neg (by rwa [interior_Iic] at ht)

theorem strictMonoOn_legHeight : StrictMonoOn legHeight (Ici (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_legHeight.continuous.continuousOn fun t ht =>
    deriv_legHeight_pos (by rwa [interior_Ici] at ht)

theorem legHeight_half_le : legHeight (1 / 2) ≤ 1 / 4 ∧ -1 / 2 ≤ legHeight (1 / 2) := by
  rw [legHeight, bendDepth_of_ge (by norm_num), bendRise]
  have h1 : ramp (4 * ((1 : ℝ) / 2 - 7 / 24) - 1 / 3) ≤ 1 / 2 :=
    (monotone_ramp (by norm_num)).trans_eq ramp_one
  exact ⟨by linarith, by linarith [ramp_nonneg (4 * ((1 : ℝ) / 2 - 7 / 24) - 1 / 3)]⟩

theorem le_legHeight (t : ℝ) : -1 / 2 ≤ legHeight t := by
  refine legHeight_half_le.2.trans ?_
  rcases le_total t (1 / 2) with h | h
  · exact strictAntiOn_legHeight.antitoneOn h self_mem_Iic h
  · exact strictMonoOn_legHeight.monotoneOn self_mem_Ici h h

theorem legHeight_zero : legHeight 0 = 1 := by rw [legHeight_of_le (by norm_num)]; norm_num

theorem legHeight_one : legHeight 1 = 1 := by rw [legHeight_of_ge (by norm_num)]; norm_num

theorem legHeight_lt_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : legHeight t < 1 := by
  rcases le_total t (1 / 2) with h | h
  · exact legHeight_zero ▸ strictAntiOn_legHeight (show (0 : ℝ) ≤ 1 / 2 by norm_num) h ht.1
  · exact legHeight_one ▸ strictMonoOn_legHeight h (show (1 : ℝ) / 2 ≤ 1 by norm_num) ht.2

/-- Above the height one quarter there are only the legs. -/
theorem legHeight_ge_quarter {t : ℝ} (h : 1 / 4 ≤ legHeight t) : t ≤ 1 / 4 ∨ 3 / 4 ≤ t := by
  rcases le_total t (1 / 2) with ht | ht
  · refine Or.inl (not_lt.1 fun hlt => ?_)
    have := strictAntiOn_legHeight (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num) ht hlt
    rw [legHeight_of_le le_rfl] at this
    linarith
  · refine Or.inr (not_lt.1 fun hlt => ?_)
    have := strictMonoOn_legHeight ht (show (1 : ℝ) / 2 ≤ 3 / 4 by norm_num) hlt
    rw [legHeight_of_ge (show (5 : ℝ) / 8 ≤ 3 / 4 by norm_num)] at this
    linarith

theorem legShift_lt {t : ℝ} (h : t < 1 / 2) : legShift t < 1 / 4 := by
  have := smoothTransition_lt_half (crossOver_arg_lt h)
  simp only [legShift, crossOver]
  linarith

theorem lt_legShift {t : ℝ} (h : 1 / 2 < t) : 1 / 4 < legShift t := by
  have := half_lt_smoothTransition (crossOver_arg_gt h)
  simp only [legShift, crossOver]
  linarith

/-- The projection of an arc to the plane of the feet is injective. -/
theorem injOn_legProfile : Function.Injective fun t => (legShift t, legHeight t) := by
  intro t t' e
  obtain ⟨es, eh⟩ := Prod.ext_iff.1 e
  rcases le_total t (1 / 2) with h | h <;> rcases le_total t' (1 / 2) with h' | h'
  · exact strictAntiOn_legHeight.injOn h h' eh
  · rcases h.lt_or_eq with hl | rfl
    · rcases h'.lt_or_eq with hl' | rfl
      · exact absurd es ((legShift_lt hl).trans (lt_legShift hl')).ne
      · exact strictAntiOn_legHeight.injOn h self_mem_Iic eh
    · exact strictMonoOn_legHeight.injOn self_mem_Ici h' eh
  · rcases h'.lt_or_eq with hl' | rfl
    · rcases h.lt_or_eq with hl | rfl
      · exact absurd es ((legShift_lt hl').trans (lt_legShift hl)).ne'
      · exact strictAntiOn_legHeight.injOn self_mem_Iic h' eh
    · exact strictMonoOn_legHeight.injOn h self_mem_Ici eh
  · exact strictMonoOn_legHeight.injOn h h' eh

/-- Where the height is stationary the arc crosses over. -/
theorem hasDerivAt_legShift_half : HasDerivAt legShift 4 (1 / 2) := by
  have hs : HasDerivAt smoothTransition 2 (4 * ((1 : ℝ) / 2 - 7 / 24) - 1 / 3) := by
    norm_num
    exact Canon.smoothTransition_hasDerivAt_half
  have h := (hs.comp (1 / 2 : ℝ)
    ((((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (7 / 24)).const_mul 4).sub_const (1 / 3))).div_const
      (2 : ℝ)
  refine (h.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds (show (1 / 3 : ℝ) < 1 / 2 by norm_num)] with t ht
  simp [legShift, crossOver, bendDepth_of_ge ht.le]

end FiniteTypeFoundations.LineCap

end
