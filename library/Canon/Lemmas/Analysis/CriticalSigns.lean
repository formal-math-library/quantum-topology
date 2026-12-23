/-
Signs near a nondegenerate critical point of a function of one real variable.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Signs near a nondegenerate critical point

Near a critical point of a function of one real variable at which the second derivative is not
zero, the derivative has one sign before the point and the other sign after it, and the critical
value is a strict extremum.

* `MorseReparam.eventually_of_deriv_deriv_neg`: negative second derivative, a maximum.
* `MorseReparam.eventually_of_deriv_deriv_pos`: positive second derivative, a minimum.
-/

open Set Filter
open scoped Topology

namespace MorseReparam

/-- Near a nondegenerate critical point of a function on the line with negative second
derivative, the function increases before the point and decreases after it, and its values are
smaller than the critical value. -/
theorem eventually_of_deriv_deriv_neg {h : ℝ → ℝ} {t : ℝ} (hh : Differentiable ℝ h)
    (hd : DifferentiableAt ℝ (deriv h) t) (h1 : deriv h t = 0) (h2 : deriv (deriv h) t < 0) :
    (∀ᶠ r in 𝓝[<] t, 0 < deriv h r ∧ h r < h t) ∧
      ∀ᶠ r in 𝓝[>] t, deriv h r < 0 ∧ h r < h t := by
  have hs : Tendsto (slope (deriv h) t) (𝓝[≠] t) (𝓝 (deriv (deriv h) t)) :=
    hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
  have hev : ∀ᶠ r in 𝓝 t, r ∈ ({t}ᶜ : Set ℝ) → slope (deriv h) t r < 0 :=
    eventually_nhdsWithin_iff.1 (hs.eventually (gt_mem_nhds h2))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hsl : ∀ r, r ≠ t → |r - t| < δ → deriv h r / (r - t) < 0 := by
    intro r hr hrd
    have := hball (by rwa [Real.dist_eq]) hr
    rwa [slope_def_field, h1, sub_zero] at this
  have hpos : ∀ r ∈ Ioo (t - δ) t, 0 < deriv h r := by
    intro r hr
    have h3 := hsl r hr.2.ne (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have h4 : r - t < 0 := by linarith [hr.2]
    by_contra hcon
    have : 0 ≤ deriv h r / (r - t) := div_nonneg_of_nonpos (not_lt.1 hcon) h4.le
    linarith
  have hneg : ∀ r ∈ Ioo t (t + δ), deriv h r < 0 := by
    intro r hr
    have h3 := hsl r hr.1.ne' (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have h4 : 0 < r - t := by linarith [hr.1]
    by_contra hcon
    have : 0 ≤ deriv h r / (r - t) := div_nonneg (not_lt.1 hcon) h4.le
    linarith
  have hmono : StrictMonoOn h (Ioc (t - δ) t) :=
    strictMonoOn_of_deriv_pos (convex_Ioc _ _) hh.continuous.continuousOn
      (by rw [interior_Ioc]; exact hpos)
  have hanti : StrictAntiOn h (Ico t (t + δ)) :=
    strictAntiOn_of_deriv_neg (convex_Ico _ _) hh.continuous.continuousOn
      (by rw [interior_Ico]; exact hneg)
  constructor
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self t hδ)] with r hr
    exact ⟨hpos r hr, hmono ⟨hr.1, hr.2.le⟩ ⟨by linarith, le_rfl⟩ hr.2⟩
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ)] with r hr
    exact ⟨hneg r hr, hanti ⟨le_rfl, by linarith⟩ ⟨hr.1.le, hr.2⟩ hr.1⟩

/-- Near a nondegenerate critical point of a function on the line with positive second
derivative, the function decreases before the point and increases after it, and its values are
larger than the critical value. -/
theorem eventually_of_deriv_deriv_pos {h : ℝ → ℝ} {t : ℝ} (hh : Differentiable ℝ h)
    (hd : DifferentiableAt ℝ (deriv h) t) (h1 : deriv h t = 0) (h2 : 0 < deriv (deriv h) t) :
    (∀ᶠ r in 𝓝[<] t, deriv h r < 0 ∧ h t < h r) ∧
      ∀ᶠ r in 𝓝[>] t, 0 < deriv h r ∧ h t < h r := by
  have hneg : deriv (fun r => -h r) = fun r => -deriv h r := funext fun r => deriv.fun_neg
  have key := eventually_of_deriv_deriv_neg (h := fun r => -h r) hh.neg
    (by rw [hneg]; exact hd.neg) (by rw [hneg]; show -deriv h t = 0; rw [h1, neg_zero])
    (by rw [hneg, deriv.fun_neg]; exact neg_neg_of_pos h2)
  rw [hneg] at key
  beta_reduce at key
  constructor
  · filter_upwards [key.1] with r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · filter_upwards [key.2] with r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

end MorseReparam
