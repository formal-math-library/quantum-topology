/-
The second derivative test at a one-sided maximum.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The second derivative test for one-sided maxima

* `ContactCurves.ConormalDGA.second_deriv_nonpos`: at a maximum on a closed half line where the
  first derivative vanishes the second one is not positive.
* `ContactCurves.ConormalDGA.hasDerivAt_log_shifted`,
  `ContactCurves.ConormalDGA.hasDerivAt_logDeriv_shifted`: the first two derivatives of
  `log (c + (t - x) ^ 2)`.
-/

open Set Filter
open scoped Topology

namespace ContactCurves.ConormalDGA

/-- At a maximum on a closed half line at whose end the first derivative vanishes, the second
derivative is not positive. -/
theorem second_deriv_nonpos {g B : ℝ → ℝ} {b c : ℝ}
    (hg : ∀ᶠ x in 𝓝[≥] b, HasDerivWithinAt g (B x) (Ici b) x) (hB0 : B b = 0)
    (hB : HasDerivWithinAt B c (Ici b) b) (hmax : ∀ᶠ x in 𝓝[≥] b, g x ≤ g b) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have hpos : ∀ᶠ x in 𝓝[>] b, 0 < B x := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hB.mono Ioi_subset_Ici_self)
    filter_upwards [hs.eventually (eventually_gt_nhds hc), self_mem_nhdsWithin] with x h hx
    rw [slope_def_field, hB0, sub_zero] at h
    exact (div_pos_iff_of_pos_right (sub_pos.2 hx)).1 h
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (hg.and hmax)
  obtain ⟨v, hv, hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpos
  have hm : StrictMonoOn g (Icc b (min u v)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => ((hu' ⟨hx.1, hx.2.trans (min_le_left _ _)⟩).1.continuousWithinAt).mono
        fun y hy => hy.1) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [((hu' ⟨hx.1.le, hx.2.le.trans (min_le_left _ _)⟩).1.hasDerivAt
      (Ici_mem_nhds hx.1)).deriv]
    exact hv' ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hlt : b < min u v := lt_min hu hv
  exact absurd (hu' ⟨hlt.le, min_le_left _ _⟩).2
    (hm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).not_ge

/-- The derivative of `log (c + (t - x) ^ 2)`. -/
theorem hasDerivAt_log_shifted (x c : ℝ) {t : ℝ} (h : c + (t - x) ^ 2 ≠ 0) :
    HasDerivAt (fun s => Real.log (c + (s - x) ^ 2)) (2 * ((t - x) / (c + (t - x) ^ 2))) t := by
  have := ((((hasDerivAt_id t).sub_const x).fun_pow 2).const_add c).log h
  exact this.congr_deriv (by simp; ring)

/-- The derivative of half the logarithmic derivative of `c + (t - x) ^ 2`. -/
theorem hasDerivAt_logDeriv_shifted (x c : ℝ) {t : ℝ} (h : c + (t - x) ^ 2 ≠ 0) :
    HasDerivAt (fun s => (s - x) / (c + (s - x) ^ 2))
      ((c - (t - x) ^ 2) / (c + (t - x) ^ 2) ^ 2) t := by
  have := ((hasDerivAt_id t).sub_const x).div ((((hasDerivAt_id t).sub_const x).fun_pow 2).const_add c) h
  exact this.congr_deriv (by simp; ring)

end ContactCurves.ConormalDGA
