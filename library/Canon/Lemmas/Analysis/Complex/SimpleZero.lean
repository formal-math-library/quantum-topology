/-
A simple zero of a holomorphic function survives small perturbations.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

/-!
# Persistence of a simple zero

Let `g` be holomorphic near `p` with a simple zero there.  On every small closed disc about `p` a
holomorphic function that is uniformly close to `g` on the bounding circle has exactly one zero,
it is simple and inside: by the maximum principle it is close on the disc, by Cauchy's estimate
so is its derivative on the half disc, so it is injective there.

## Main results

* `Complex.exists_forall_existsUnique_simple_zero`: the statement.
-/

open Metric Set Filter Topology

noncomputable section

namespace Complex

/-- **A simple zero persists.**  Near a simple zero of `g` at `p`, for every small radius a
function holomorphic on the disc and close to `g` on the circle has exactly one zero in the
closed disc, inside and simple. -/
theorem exists_forall_existsUnique_simple_zero {g : ℂ → ℂ} {p : ℂ} (hg : AnalyticAt ℂ g p)
    (h0 : g p = 0) (h1 : deriv g p ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ ε > 0, ∀ f : ℂ → ℂ, DiffContOnCl ℂ f (ball p r) →
      (∀ z ∈ sphere p r, ‖f z - g z‖ ≤ ε) →
      ∃ z ∈ ball p r, f z = 0 ∧ deriv f z ≠ 0 ∧ ∀ y ∈ closedBall p r, f y = 0 → y = z := by
  set L := deriv g p
  have hLpos : 0 < ‖L‖ := norm_pos_iff.2 h1
  -- the derivative is nearly constant on a small disc
  have hnear : ∀ᶠ y in 𝓝 p, AnalyticAt ℂ g y ∧ ‖deriv g y - L‖ ≤ ‖L‖ / 8 := by
    refine hg.eventually_analyticAt.and ?_
    have : Tendsto (fun y => ‖deriv g y - L‖) (𝓝 p) (𝓝 0) :=
      (((hg.deriv.continuousAt.sub continuousAt_const).norm :
        ContinuousAt (fun y => ‖deriv g y - L‖) p).tendsto).trans (by simp)
    exact (this.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ‖L‖ / 8))).mono
      fun y hy => le_of_lt hy
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  filter_upwards [Ioo_mem_nhdsGT hR] with r ⟨hr, hrR⟩
  have hin : ∀ y ∈ closedBall p r, AnalyticAt ℂ g y ∧ ‖deriv g y - L‖ ≤ ‖L‖ / 8 := fun y hy =>
    hball y (closedBall_subset_ball hrR hy)
  have hlin : ∀ (F : ℂ → ℂ) (c : ℝ) (s : Set ℂ), Convex ℝ s →
      (∀ y ∈ s, DifferentiableAt ℂ F y ∧ ‖deriv F y - L‖ ≤ c) → ∀ x ∈ s, ∀ y ∈ s,
      ‖F y - F x - L * (y - x)‖ ≤ c * ‖y - x‖ := by
    intro F c s hs hF x hx y hy
    have := hs.norm_image_sub_le_of_norm_deriv_le (f := fun w => F w - L * w) (C := c)
      (fun w hw => (hF w hw).1.sub ((differentiableAt_id).const_mul L))
      (fun w hw => by
        have hd : HasDerivAt (fun w => F w - L * w) (deriv F w - L * 1) w :=
          (hF w hw).1.hasDerivAt.sub ((hasDerivAt_id w).const_mul L)
        rw [hd.deriv, mul_one]
        exact (hF w hw).2) hx hy
    calc ‖F y - F x - L * (y - x)‖ = ‖(F y - L * y) - (F x - L * x)‖ := by ring_nf
      _ ≤ c * ‖y - x‖ := this
  have hgrow : ∀ y ∈ closedBall p r, 7 / 8 * ‖L‖ * ‖y - p‖ ≤ ‖g y‖ := by
    intro y hy
    have h := hlin g (‖L‖ / 8) _ (convex_closedBall p r)
      (fun w hw => ⟨(hin w hw).1.differentiableAt, (hin w hw).2⟩) p (mem_closedBall_self hr.le) y hy
    rw [h0, sub_zero] at h
    have h2 := norm_sub_norm_le (L * (y - p)) (g y)
    rw [norm_sub_rev, norm_mul] at h2
    linarith
  refine ⟨‖L‖ * r / 16, by positivity, fun f hf hfg => ?_⟩
  have hd : DiffContOnCl ℂ (fun y => f y - g y) (ball p r) :=
    hf.sub (DifferentiableOn.diffContOnCl (fun y hy =>
      (hin y (by rwa [closure_ball p hr.ne'] at hy)).1.differentiableAt.differentiableWithinAt))
  have hclose : ∀ y ∈ closedBall p r, ‖f y - g y‖ ≤ ‖L‖ * r / 16 := fun y hy =>
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
      (fun z hz => hfg z (by rwa [frontier_ball p hr.ne'] at hz))
      (by rwa [closure_ball p hr.ne'])
  -- the derivative on the half disc
  have hder : ∀ y ∈ closedBall p (r / 2), DifferentiableAt ℂ f y ∧ ‖deriv f y - L‖ ≤ ‖L‖ / 4 := by
    intro y hy
    have hsub : ball y (r / 2) ⊆ ball p r := ball_subset_ball' (by
      linarith [mem_closedBall.1 hy])
    have hcl : closedBall y (r / 2) ⊆ closedBall p r := closedBall_subset_closedBall' (by
      linarith [mem_closedBall.1 hy])
    have hyr : y ∈ ball p r := mem_ball.2 (by linarith [mem_closedBall.1 hy])
    have hfd : DifferentiableAt ℂ f y := hf.differentiableAt isOpen_ball hyr
    have hbound := norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < r / 2)
      (hd.mono hsub) (fun z hz => hclose z (hcl (sphere_subset_closedBall hz)))
    rw [show (fun y => f y - g y) = f - g from rfl,
      deriv_sub hfd (hin y (ball_subset_closedBall hyr)).1.differentiableAt] at hbound
    have hb : ‖L‖ * r / 16 / (r / 2) = ‖L‖ / 8 := by field_simp; ring
    rw [hb] at hbound
    refine ⟨hfd, ?_⟩
    calc ‖deriv f y - L‖ = ‖(deriv f y - deriv g y) + (deriv g y - L)‖ := by ring_nf
      _ ≤ ‖deriv f y - deriv g y‖ + ‖deriv g y - L‖ := norm_add_le _ _
      _ ≤ ‖L‖ / 4 := by linarith [(hin y (ball_subset_closedBall hyr)).2]
  -- the zeros are in the half disc
  have hhalf : ∀ y ∈ closedBall p r, f y = 0 → y ∈ closedBall p (r / 2) := by
    intro y hy hfy
    have h := hclose y hy
    rw [hfy, zero_sub, norm_neg] at h
    rw [mem_closedBall, dist_eq_norm]
    nlinarith [hgrow y hy]
  -- existence
  obtain ⟨z, hz, hfz⟩ : ∃ z ∈ ball p r, f z = 0 := by
    by_contra hno
    push Not at hno
    have hne : ∀ y ∈ closure (ball p r), f y ≠ 0 := by
      intro y hy hfy
      rw [closure_ball p hr.ne'] at hy
      exact hno y (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 (hhalf y hy hfy)) (by linarith))) hfy
    have hsph : ∀ y ∈ frontier (ball p r), ‖f⁻¹ y‖ ≤ (‖L‖ * r / 2)⁻¹ := by
      intro y hy
      rw [frontier_ball p hr.ne'] at hy
      rw [Pi.inv_apply, norm_inv]
      refine inv_anti₀ (by positivity) ?_
      have h2 := norm_sub_norm_le (g y) (f y)
      rw [norm_sub_rev] at h2
      have h3 := hgrow y (sphere_subset_closedBall hy)
      rw [mem_sphere_iff_norm.1 hy] at h3
      linarith [hfg y hy, mul_pos hLpos hr]
    have := norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hf.inv hne) hsph
      (subset_closure (mem_ball_self hr))
    rw [Pi.inv_apply, norm_inv, inv_le_inv₀
      (norm_pos_iff.2 (hne p (subset_closure (mem_ball_self hr)))) (by positivity)] at this
    have h4 := hclose p (mem_closedBall_self hr.le)
    rw [h0, sub_zero] at h4
    linarith [mul_pos hLpos hr]
  have hzh := hhalf z (ball_subset_closedBall hz) hfz
  refine ⟨z, hz, hfz, fun hd0 => ?_, fun y hy hfy => ?_⟩
  · have := (hder z hzh).2
    rw [hd0, zero_sub, norm_neg] at this
    linarith
  · have h := hlin f (‖L‖ / 4) _ (convex_closedBall p (r / 2)) hder z hzh y (hhalf y hy hfy)
    rw [hfy, hfz, sub_zero, zero_sub, norm_neg, norm_mul] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (y - z)]))

end Complex

end
