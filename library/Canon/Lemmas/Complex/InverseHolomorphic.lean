import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The inverse of a holomorphic homeomorphism of plane domains is holomorphic

A complex differentiable bijection between open subsets of the plane whose inverse is continuous
has a complex differentiable inverse: where the derivative does not vanish this is the inverse
function theorem, and the zeros of the derivative are isolated, so the inverse extends over
their images by the removable singularity theorem.
-/

open Set

namespace Complex

/-- A complex differentiable bijection `f` of an open set `U` of the plane onto an open set `V`
whose inverse `g` is continuous on `V` has a complex differentiable inverse. -/
theorem differentiableOn_of_bijOn_of_invOn {U V : Set ℂ} {f g : ℂ → ℂ} (hU : IsOpen U)
    (hV : IsOpen V) (hf : DifferentiableOn ℂ f U) (hfUV : BijOn f U V) (hgf : InvOn g f U V)
    (hg : ContinuousOn g V) : DifferentiableOn ℂ g V := by
  have hgU : MapsTo g V U := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hfUV.surjOn hw
    rw [hgf.1 hz]
    exact hz
  have hgcont : ∀ w ∈ V, ContinuousAt g w := fun w hw => hg.continuousAt (hV.mem_nhds hw)
  -- where the derivative of `f` does not vanish, the inverse function theorem applies
  have step : ∀ w ∈ V, deriv f (g w) ≠ 0 → DifferentiableAt ℂ g w := fun w hw hne =>
    (HasDerivAt.of_local_left_inverse (hgcont w hw)
      (hf.differentiableAt (hU.mem_nhds (hgU hw))).hasDerivAt hne
      (Filter.mem_of_superset (hV.mem_nhds hw) fun y hy => hgf.2 hy)).differentiableAt
  intro w₀ hw₀
  have hz₀ : g w₀ ∈ U := hgU hw₀
  have hfan : AnalyticAt ℂ f (g w₀) := hf.analyticAt (hU.mem_nhds hz₀)
  rcases hfan.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · -- the derivative vanishes near `g w₀`: then `f` is constant on a ball, against injectivity
    exfalso
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h0 (hU.mem_nhds hz₀))
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (g w₀) r).isPreconnected (hf.mono fun z hz => (hball hz).2)
      (fun z hz => (hball hz).1) (Metric.mem_ball_self hr)
      (show g w₀ + (r / 2 : ℝ) ∈ Metric.ball (g w₀) r by
        rw [Metric.mem_ball, dist_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hr)]
        exact half_lt_self hr)
    have := hfUV.injOn hz₀ (hball (show g w₀ + (r / 2 : ℝ) ∈ Metric.ball (g w₀) r by
        rw [Metric.mem_ball, dist_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hr)]
        exact half_lt_self hr)).2 hconst
    have hr2 : ((r / 2 : ℝ) : ℂ) = 0 := by
      simpa using this.symm
    exact (half_pos hr).ne' (by exact_mod_cast hr2)
  · -- the zeros of the derivative are isolated: `g` is differentiable around `w₀` off `w₀`
    have htend : Filter.Tendsto g (nhdsWithin w₀ {w₀}ᶜ) (nhdsWithin (g w₀) {g w₀}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hgcont w₀ hw₀).tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hV.mem_nhds hw₀)] with w hw hwV h
      rw [mem_singleton_iff] at h
      exact hw (by rw [mem_singleton_iff, ← hgf.2 hwV, ← hgf.2 hw₀, h])
    have hdiff : ∀ᶠ w in nhdsWithin w₀ {w₀}ᶜ, DifferentiableAt ℂ g w := by
      filter_upwards [htend.eventually hne, nhdsWithin_le_nhds (hV.mem_nhds hw₀)] with w hw hwV
      exact step w hwV hw
    obtain ⟨s, hs, hsopen, hws⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hdiff)
    have hgs : DifferentiableOn ℂ g s :=
      (differentiableOn_compl_singleton_and_continuousAt_iff (hsopen.mem_nhds hws)).1
        ⟨fun w hw => (hs w hw.1 hw.2).differentiableWithinAt, hgcont w₀ hw₀⟩
    exact (hgs.differentiableAt (hsopen.mem_nhds hws)).differentiableWithinAt

end Complex
