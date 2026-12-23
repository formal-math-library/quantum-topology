/-
Curves along a vector field are reparametrised pieces of its trajectories.
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curves along a vector field

A curve whose velocity is at each inner time a positive multiple of a vector field is a piece of one
trajectory of the field, run in another time: `ComplementaryLemmas.FlowLine.exists_time_change`.
-/

open Set Topology

namespace ComplementaryLemmas.FlowLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A curve along a field is a piece of a trajectory.** Let the velocity of `σ` on `(a, b)` be `C`
times a locally Lipschitz field `v`, where the rate `C` is continuous and positive. If the
trajectory `γ` of the field passes at the time `s₀` through the point `σ m` of the curve, then the
curve is `γ` run in an increasing time `φ`. -/
theorem exists_time_change {v : E → E} (hv : LocallyLipschitz v) {σ γ : ℝ → E} {C : ℝ → ℝ}
    {a b m s₀ : ℝ} (hm : m ∈ Ioo a b) (hC : ContinuousOn C (Ioo a b))
    (hpos : ∀ t ∈ Ioo a b, 0 < C t) (hσ : ∀ t ∈ Ioo a b, HasDerivAt σ (C t • v (σ t)) t)
    (hγ : IsIntegralCurve γ fun _ => v) (h0 : γ s₀ = σ m) :
    ∃ φ : ℝ → ℝ, φ m = s₀ ∧ StrictMonoOn φ (Ioo a b) ∧ (∀ t ∈ Ioo a b, HasDerivAt φ (C t) t) ∧
      ∀ t ∈ Ioo a b, σ t = γ (φ t) := by
  have hsub : ∀ {t}, t ∈ Ioo a b → uIcc m t ⊆ Ioo a b := fun ht =>
    ordConnected_Ioo.uIcc_subset hm ht
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun t => s₀ + ∫ x in m..t, C x) (C t) t := fun t ht =>
    (intervalIntegral.integral_hasDerivAt_right (hC.mono (hsub ht)).intervalIntegrable
      (hC.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hC.continuousAt (Ioo_mem_nhds ht.1 ht.2))).const_add s₀
  refine ⟨fun t => s₀ + ∫ x in m..t, C x, by simp, ?_, hd, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioo] at ht
    rw [(hd t ht).deriv]
    exact hpos t ht
  set φ : ℝ → ℝ := fun t => s₀ + ∫ x in m..t, C x with hφ
  have hg : ∀ t ∈ Ioo a b, HasDerivAt (fun t => γ (φ t)) (C t • v (γ (φ t))) t := fun t ht =>
    (hγ (φ t)).scomp t (hd t ht)
  -- the times at which the two curves agree form an open and closed part of the interval
  let U : Set ℝ := {t | t ∈ Ioo a b ∧ σ t = γ (φ t)}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    obtain ⟨K, s, hs, hK⟩ := hv (σ t)
    have hI := Ioo_mem_nhds ht.1.1 ht.1.2
    have hb : ∀ᶠ x in 𝓝 t, C x < C t + 1 :=
      (hC.continuousAt hI).eventually_lt continuousAt_const (by simp)
    have key : σ =ᶠ[𝓝 t] fun t => γ (φ t) := by
      refine ODE_solution_unique_of_eventually (v := fun t y => C t • v y) (s := fun _ => s)
        (K := (C t + 1).toNNReal * K) ?_ ?_ ?_ ht.2
      · filter_upwards [hI, hb] with x hx hxb
        refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
        have h1 : 0 < C t := hpos t ht.1
        rw [dist_smul₀, Real.norm_of_nonneg (hpos x hx).le, NNReal.coe_mul,
          Real.coe_toNNReal _ (by linarith), mul_assoc]
        exact mul_le_mul hxb.le (hK.dist_le_mul y hy z hz) dist_nonneg (by linarith)
      · filter_upwards [hI, (hσ t ht.1).continuousAt.eventually_mem hs] with x hx hxs
        exact ⟨hσ x hx, hxs⟩
      · filter_upwards [hI, (hg t ht.1).continuousAt.eventually_mem (ht.2 ▸ hs)] with x hx hxs
        exact ⟨hg x hx, hxs⟩
    filter_upwards [hI, key] with x hx hxe using ⟨hx, hxe⟩
  have := isPreconnected_Ioo.subset_of_closure_inter_subset hU ⟨m, hm, hm, by simp [hφ, h0]⟩
    fun t ⟨htc, ht⟩ => ⟨ht, tendsto_nhds_unique_of_frequently_eq (hσ t ht).continuousAt
      (hg t ht).continuousAt ((mem_closure_iff_frequently.1 htc).mono fun x hx => hx.2)⟩
  exact fun t ht => (this ht).2

end ComplementaryLemmas.FlowLine
