/-
The symbol of two loops under a displacement of a closed curve.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.Regulator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Displacements of closed curves

A closed curve on a Riemann surface is moved off a point by a small displacement near that point. If
two functions are regular along the curve and near the point, the symbol of their loops stays the
same: near the point they are exponentials `exp a` and `exp b`, and the form `a db` has a primitive.

## Main results

* `ComplementaryLemmas.loopSymbol_mul_exp`: the change of the symbol of two loops.
* `ComplementaryLemmas.exists_displacement`: a closed curve that misses the point and has the same symbol.
-/

noncomputable section

open Filter Set MeasureTheory Complex
open scoped Topology Manifold Real ContDiff

namespace ComplementaryLemmas

variable {F G α β κ : ℝ → ℂ}

/-- The exponential of a closed curve in the plane. -/
theorem isLoop_exp (hα : ∀ t, ContDiffAt ℝ 1 α t) (hα' : α 0 = α 1) :
    IsLoop fun t => exp (α t) :=
  ⟨fun t _ => ⟨(hα t).cexp, exp_ne_zero _⟩, congrArg exp hα'⟩

/-- The symbol of the exponential of a closed curve with a loop. -/
theorem loopSymbol_exp (hα : ∀ t, ContDiffAt ℝ 1 α t) (hα' : α 0 = α 1) (hG : IsLoop G) :
    loopSymbol (fun t => exp (α t)) G =
      exp ((2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, α t * logDeriv G t) := by
  rw [loopSymbol_eq (isLoop_exp hα hα') hG (b := loopLog G)
    (fun t _ => (hα t).continuousAt.continuousWithinAt) (fun _ _ => rfl)
    (hG.exp_loopLog zero_mem_Icc), hα', sub_self, mul_zero, sub_zero]

/-- The symbol does not change when two loops are changed by exponentials of closed curves, if the
change of the integral is that of a function along the curve. -/
theorem loopSymbol_mul_exp (hF : IsLoop F) (hG : IsLoop G) (hα : ∀ t, ContDiffAt ℝ 1 α t)
    (hα' : α 0 = α 1) (hβ : ∀ t, ContDiffAt ℝ 1 β t) (hβ' : β 0 = β 1)
    (hκ : ∀ t, HasDerivAt κ (α t * (logDeriv G t + deriv β t) - β t * logDeriv F t) t)
    (hκ' : κ 0 = κ 1) :
    loopSymbol (fun t => F t * exp (α t)) (fun t => G t * exp (β t)) = loopSymbol F G := by
  have hα₁ := isLoop_exp hα hα'
  have hβ₁ := isLoop_exp hβ hβ'
  have h1 := loopSymbol_mul_loopSymbol hF hβ₁
  have hder : ∀ t, logDeriv (fun t => exp (β t)) t = deriv β t := fun t => by
    rw [logDeriv_apply, deriv_cexp ((hβ t).differentiableAt one_ne_zero), mul_comm,
      mul_div_cancel_right₀ _ (exp_ne_zero _)]
  rw [loopSymbol_mul_left hF hα₁ (hG.mul hβ₁), loopSymbol_mul_right hF hG hβ₁,
    loopSymbol_mul_right hα₁ hG hβ₁, eq_inv_of_mul_eq_one_left h1, loopSymbol_exp hβ hβ' hF,
    loopSymbol_exp hα hα' hG, loopSymbol_exp hα hα' hβ₁, ← exp_neg, mul_assoc, ← exp_add, ← exp_add]
  refine (congrArg (loopSymbol F G * ·) ?_).trans (mul_one _)
  have hi : ∀ {u v : ℝ → ℂ}, (∀ t, ContDiffAt ℝ 1 u t) → ContinuousOn v (Icc 0 1) →
      IntervalIntegrable (fun t => u t * v t) volume 0 1 := fun hu hv => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.mul (fun t _ => (hu t).continuousAt.continuousWithinAt) hv
  have h2 : ContinuousOn (deriv β) (Icc 0 1) :=
    ((contDiff_iff_contDiffAt.2 hβ).continuous_deriv le_rfl).continuousOn
  have h3 := hi hα hG.continuousOn_logDeriv
  have h4 := hi hα h2
  have h5 := hi hβ hF.continuousOn_logDeriv
  have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hκ t)
    (by simpa only [mul_add] using (h3.add h4).sub h5)
  simp only [mul_add] at h6
  rw [hκ', sub_self, intervalIntegral.integral_sub (h3.add h4) h5,
    intervalIntegral.integral_add h3 h4] at h6
  simp only [hder]
  rw [← exp_zero, ← mul_add, ← mul_neg, ← mul_add, neg_add_eq_sub, h6, mul_zero]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {γ : ℝ → X}

/-- A curve of class `C¹` is of class `C¹` in every chart. -/
theorem contDiffAt_chart_comp (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {a : X} {t : ℝ}
    (ht : γ t ∈ (extChartAt 𝓘(ℂ) a).source) : ContDiffAt ℝ 1 (extChartAt 𝓘(ℂ) a ∘ γ) t := by
  have h0 : (extChartAt 𝓘(ℂ) (γ t)).symm (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∈
      (extChartAt 𝓘(ℂ) a).source := by rwa [extChartAt_to_inv]
  have h1 := TopologicalRecursion.analyticAt_transition (b := a)
    (mem_extChartAt_target (I := 𝓘(ℂ)) (γ t)) h0
  refine ((h1.contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_extChartAt hγ t)).congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuous.continuousAt.eventually
    ((isOpen_extChartAt_source (I := 𝓘(ℂ)) (γ t)).mem_nhds (mem_extChartAt_source (γ t)))] with s hs
  exact congrArg _ ((extChartAt 𝓘(ℂ) (γ t)).left_inv hs).symm

/-- A curve of class `C¹` misses a point in each disc of a chart. -/
theorem exists_notMem_curve (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (a : X) (c : ℂ) {r : ℝ}
    (hr : 0 < r) : ∃ z ∈ Metric.ball c r, ∀ t, γ t ∈ (extChartAt 𝓘(ℂ) a).source →
      extChartAt 𝓘(ℂ) a (γ t) ≠ z := by
  have h1 : dimH ((extChartAt 𝓘(ℂ) a ∘ γ) '' {t | γ t ∈ (extChartAt 𝓘(ℂ) a).source}) <
      Module.finrank ℝ ℂ := by
    refine (dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans_lt ?_
    · obtain ⟨K, u, hu, hK⟩ := (contDiffAt_chart_comp hγ ht).exists_lipschitzOnWith
      exact ⟨K, u, mem_nhdsWithin_of_mem_nhds hu, hK⟩
    · refine (dimH_mono (subset_univ _)).trans_lt ?_
      rw [Real.dimH_univ, Complex.finrank_real_complex]
      norm_num
  obtain ⟨z, hz, hz'⟩ := (dense_compl_of_dimH_lt_finrank h1).exists_mem_open Metric.isOpen_ball
    (Metric.nonempty_ball.2 hr : (Metric.ball c r).Nonempty)
  exact ⟨z, hz', fun t ht h => hz ⟨t, ht, h⟩⟩

/-- A curve is of class `C¹` if it is so in some chart. -/
theorem contMDiffAt_of_chart {a : X} {t : ℝ} (hγ : ContinuousAt γ t)
    (ht : γ t ∈ (extChartAt 𝓘(ℂ) a).source) (h : ContDiffAt ℝ 1 (extChartAt 𝓘(ℂ) a ∘ γ) t) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ t := by
  refine contMDiffAt_iff_target.2 ⟨hγ, contMDiffAt_iff_contDiffAt.2 ?_⟩
  have h1 := TopologicalRecursion.analyticAt_transition (b := γ t)
    ((extChartAt 𝓘(ℂ) a).map_source ht) (by
      rw [(extChartAt 𝓘(ℂ) a).left_inv ht]
      exact mem_extChartAt_source (γ t))
  refine ((h1.contDiffAt.restrict_scalars ℝ).comp t h).congr_of_eventuallyEq ?_
  filter_upwards [hγ.eventually ((isOpen_extChartAt_source (I := 𝓘(ℂ)) a).mem_nhds ht)] with s hs
  exact congrArg _ ((extChartAt 𝓘(ℂ) a).left_inv hs).symm

/-- A regular function is holomorphic in every chart. -/
theorem IsRegularAt.analyticAt {f : X → ℂ} {a : X} {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℂ) a).target)
    (h : IsRegularAt f ((extChartAt 𝓘(ℂ) a).symm z)) :
    AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) a).symm) z := by
  set q := (extChartAt 𝓘(ℂ) a).symm z
  have h1 := TopologicalRecursion.analyticAt_transition (b := q) hz (mem_extChartAt_source q)
  have h2 : AnalyticAt ℂ ((f ∘ (extChartAt 𝓘(ℂ) q).symm) ∘
      extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) a).symm) z := AnalyticAt.comp h.1 h1
  refine h2.congr ?_
  filter_upwards [TopologicalRecursion.eventually_transition (b := q) hz (mem_extChartAt_source q)]
    with w hw
  exact congrArg f hw

/-- A function without zeros on a disc has a logarithm there. -/
theorem exists_log_ball {h : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ Metric.ball c R, AnalyticAt ℂ h z ∧ h z ≠ 0) :
    ∃ a : ℂ → ℂ, (∀ z ∈ Metric.ball c R, HasDerivAt a (logDeriv h z) z) ∧
      ∀ z ∈ Metric.ball c R, exp (a z) = h z := by
  have h1 : DifferentiableOn ℂ (logDeriv h) (Metric.ball c R) := fun z hz =>
    (((hh z hz).1.deriv.differentiableAt).div (hh z hz).1.differentiableAt
      (hh z hz).2).differentiableWithinAt
  have hc := Metric.mem_ball_self (x := c) hR
  obtain ⟨a, ha, ha'⟩ := h1.isExactOn_ball.with_val_at c (log (h c))
  refine ⟨a, ha', fun z hz => ?_⟩
  have h2 : ∀ z ∈ Metric.ball c R, HasDerivAt (fun z => exp (-a z) * h z) 0 z := fun z hz => by
    convert! (ha' z hz).neg.cexp.mul (hh z hz).1.differentiableAt.hasDerivAt using 1
    rw [logDeriv_apply]
    field_simp [(hh z hz).2]
    ring
  have h3 := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball c R).isPreconnected
    (fun z hz => (h2 z hz).differentiableAt.differentiableWithinAt) (differentiableOn_const 1)
    (fun z hz => by rw [(h2 z hz).deriv]; simp) hc (by
      rw [ha, exp_neg, exp_log (hh c hc).2, inv_mul_cancel₀ (hh c hc).2]) hz
  dsimp only at h3
  rw [exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at h3
  exact h3

/-- The change of a holomorphic function on a disc under a displacement, along a curve. -/
theorem contDiffAt_displacement {D : Set ℂ} (hD : IsOpen D) {a a' ψ : ℂ → ℂ} {w : ℝ → ℂ} {t : ℝ}
    (ha : ∀ z ∈ D, HasDerivAt a (a' z) z) (hψ : ContDiff ℝ 1 ψ) (hw : ContDiffAt ℝ 1 w t)
    (ht : w t ∈ D) (hψt : ψ (w t) ∈ D) :
    ContDiffAt ℝ 1 (fun s => a (ψ (w s)) - a (w s)) t ∧
      HasDerivAt (fun s => a (w s)) (a' (w t) * deriv w t) t ∧
      HasDerivAt (fun s => a (ψ (w s))) (a' (ψ (w t)) * deriv (fun s => ψ (w s)) t) t := by
  have h0 : DifferentiableOn ℂ a D := fun z hz =>
    (ha z hz).differentiableAt.differentiableWithinAt
  have h1 : ∀ z ∈ D, ContDiffAt ℝ 1 a z := fun z hz =>
    (h0.analyticAt (hD.mem_nhds hz)).contDiffAt.restrict_scalars ℝ
  have h2 : ContDiffAt ℝ 1 (fun s => ψ (w s)) t := hψ.contDiffAt.comp t hw
  exact ⟨((h1 _ hψt).comp t h2).sub ((h1 _ ht).comp t hw),
    (ha _ ht).comp t (hw.differentiableAt one_ne_zero).hasDerivAt,
    (ha _ hψt).comp t (h2.differentiableAt one_ne_zero).hasDerivAt⟩

/-- The derivative of the change of the primitive of `a db` under a displacement, up to a term that
the change of `b` gives. -/
theorem hasDerivAt_displacement {D : Set ℂ} (hD : IsOpen D) {a a' b b' H ψ : ℂ → ℂ} {w : ℝ → ℂ}
    {t : ℝ} (ha : ∀ z ∈ D, HasDerivAt a (a' z) z) (hb : ∀ z ∈ D, HasDerivAt b (b' z) z)
    (hH : ∀ z ∈ D, HasDerivAt H (a z * b' z) z) (hψ : ContDiff ℝ 1 ψ) (hw : ContDiffAt ℝ 1 w t)
    (ht : w t ∈ D) (hψt : ψ (w t) ∈ D) :
    HasDerivAt (fun s => H (ψ (w s)) - H (w s) - a (w s) * (b (ψ (w s)) - b (w s)))
      ((a (ψ (w t)) - a (w t)) * (b' (w t) * deriv w t +
        deriv (fun s => b (ψ (w s)) - b (w s)) t) -
          (b (ψ (w t)) - b (w t)) * (a' (w t) * deriv w t)) t := by
  obtain ⟨-, h1, h2⟩ := contDiffAt_displacement hD ha hψ hw ht hψt
  obtain ⟨-, h3, h4⟩ := contDiffAt_displacement hD hb hψ hw ht hψt
  obtain ⟨-, h5, h6⟩ := contDiffAt_displacement hD hH hψ hw ht hψt
  refine ((h6.sub h5).sub (h1.mul (h4.sub h3))).congr_deriv ?_
  have h7 : deriv (fun s => b (ψ (w s)) - b (w s)) t = _ := (h4.sub h3).deriv
  rw [h7, Pi.sub_apply]
  ring

/-- A closed curve along which two functions are regular can be moved off a point without a change
of their symbol. -/
theorem exists_displacement {f g : X → ℂ} {U : Set X} (hU : IsOpen U)
    (hf : ∀ p ∈ U, IsRegularAt f p) (hg : ∀ p ∈ U, IsRegularAt g p) (σ : X)
    (hγ : IsClosedCurve γ) (hγU : ∀ t, γ t ∈ U) :
    ∃ γ' : ℝ → X, IsClosedCurve γ' ∧ (∀ t, γ' t ∈ U \ {σ}) ∧
      loopSymbol (f ∘ γ') (g ∘ γ') = loopSymbol (f ∘ γ) (g ∘ γ) := by
  by_cases hσ : σ ∈ U
  swap
  · exact ⟨γ, hγ, fun t => ⟨hγU t, fun h => hσ (h ▸ hγU t)⟩, rfl⟩
  set e := extChartAt 𝓘(ℂ) σ with he
  set c := e σ with hc
  have hc' : e.symm c = σ := extChartAt_to_inv σ
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ Metric.ball c ε, z ∈ e.target ∧ e.symm z ∈ U := by
    refine Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and
      (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) σ)
      ((continuousAt_extChartAt_symm (I := 𝓘(ℂ)) σ).eventually (hU.mem_nhds ?_)))
    rwa [← he, ← hc, hc']
  obtain ⟨a, ha, ha'⟩ := exists_log_ball (h := f ∘ e.symm) hε fun z hz =>
    ⟨(hf _ (hball z hz).2).analyticAt (hball z hz).1, (hf _ (hball z hz).2).2⟩
  obtain ⟨b, hb, hb'⟩ := exists_log_ball (h := g ∘ e.symm) hε fun z hz =>
    ⟨(hg _ (hball z hz).2).analyticAt (hball z hz).1, (hg _ (hball z hz).2).2⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, ∀ z ∈ Metric.ball c ε,
      HasDerivAt H (a z * logDeriv (g ∘ e.symm) z) z := by
    refine DifferentiableOn.isExactOn_ball fun z hz => ?_
    have h1 : AnalyticAt ℂ (g ∘ e.symm) z := (hg _ (hball z hz).2).analyticAt (hball z hz).1
    exact ((ha z hz).differentiableAt.mul (h1.deriv.differentiableAt.div h1.differentiableAt
      (hg _ (hball z hz).2).2)).differentiableWithinAt
  have hR : 0 < ε / 4 := by positivity
  let χ : ContDiffBump c := ⟨ε / 4, ε / 2, hR, by linarith⟩
  obtain ⟨z₀, hz₀, hz₀γ⟩ := exists_notMem_curve hγ.1 σ c hR
  let ψ : ℂ → ℂ := fun z => z + (χ z : ℝ) * (c - z₀)
  have hψ : ContDiff ℝ 1 ψ :=
    contDiff_id.add ((ofRealCLM.contDiff.comp χ.contDiff).mul contDiff_const)
  have hψ₁ : ∀ z, ε / 2 ≤ dist z c → ψ z = z := fun z hz => by
    have : χ z = 0 := χ.zero_of_le_dist hz
    simp [ψ, this]
  have hχ : ∀ z, ‖((χ z : ℝ) : ℂ) * (c - z₀)‖ < ε / 4 := fun z => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg χ.nonneg]
    rw [Metric.mem_ball', dist_eq] at hz₀
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt hz₀
  have hψ₂ : ∀ z ∈ Metric.ball c ε, ψ z ∈ Metric.ball c ε := fun z hz => by
    rcases le_or_gt (ε / 2) (dist z c) with h | h
    · rwa [hψ₁ z h]
    · rw [Metric.mem_ball, dist_eq, show ψ z - c = z - c + (χ z : ℝ) * (c - z₀) by ring]
      rw [dist_eq] at h
      linarith [norm_add_le (z - c) ((χ z : ℝ) * (c - z₀)), hχ z]
  have hψ₃ : ∀ z, ψ z = c → z = z₀ := fun z h => by
    rcases le_or_gt (dist z c) (ε / 4) with h1 | h1
    · have h2 : χ z = 1 := χ.one_of_mem_closedBall h1
      simp only [ψ, h2, ofReal_one, one_mul] at h
      linear_combination h
    · have h2 : z - c = -((χ z : ℝ) * (c - z₀)) := by linear_combination h
      rw [dist_eq, h2, norm_neg] at h1
      exact absurd (hχ z) h1.not_gt
  let W : ℝ → Prop := fun t => γ t ∈ e.source ∧ e (γ t) ∈ Metric.ball c ε
  have hw : ∀ t, W t → ContDiffAt ℝ 1 (fun s => e (γ s)) t := fun t ht =>
    contDiffAt_chart_comp hγ.1 ht.1
  have hW : ∀ t, W t → ∀ᶠ s in 𝓝 t, W s := fun t ht =>
    (hγ.1.continuous.continuousAt.eventually
      ((isOpen_extChartAt_source (I := 𝓘(ℂ)) σ).mem_nhds ht.1)).and
        ((hw t ht).continuousAt.eventually (Metric.isOpen_ball.mem_nhds ht.2))
  have hW' : ∀ t, ¬ W t → ∀ᶠ s in 𝓝 t, γ s ∈ e.source → ψ (e (γ s)) = e (γ s) := fun t ht => by
    have h1 : IsClosed (e.symm '' Metric.closedBall c (ε / 2)) := by
      refine ((isCompact_closedBall c (ε / 2)).image_of_continuousOn fun z hz => ?_).isClosed
      exact (continuousAt_extChartAt_symm'' (hball z (Metric.closedBall_subset_ball
        (by linarith) hz)).1).continuousWithinAt
    have h2 : γ t ∉ e.symm '' Metric.closedBall c (ε / 2) := by
      rintro ⟨z, hz, h3⟩
      have h4 := Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hz
      exact ht ⟨h3 ▸ e.map_target (hball z h4).1, by rwa [← h3, e.right_inv (hball z h4).1]⟩
    filter_upwards [hγ.1.continuous.continuousAt.eventually (h1.isOpen_compl.mem_nhds h2)]
      with s hs hs'
    refine hψ₁ _ (not_lt.1 fun h3 => hs ⟨e (γ s), h3.le, e.left_inv hs'⟩)
  classical
  have h01 : γ 1 = γ 0 := by simpa using hγ.2 0
  let γ' : ℝ → X := fun t => if γ t ∈ e.source then e.symm (ψ (e (γ t))) else γ t
  let δ : (ℂ → ℂ) → ℝ → ℂ := fun h t => if W t then h (e (γ t)) else 0
  have hδ : ∀ h, δ h 0 = δ h 1 := fun h => by simp only [δ, W, h01]
  have hδ₁ : ∀ h t, W t → δ h =ᶠ[𝓝 t] fun s => h (e (γ s)) := fun h t ht =>
    (hW t ht).mono fun s hs => if_pos hs
  have hδ₂ : ∀ h : ℂ → ℂ, (∀ z, ψ z = z → h z = 0) → ∀ t, ¬ W t → δ h =ᶠ[𝓝 t] fun _ => 0 :=
    fun h hh t ht => (hW' t ht).mono fun s hs => by
      by_cases hs' : W s
      · exact (if_pos hs').trans (hh _ (hs hs'.1))
      · exact if_neg hs'
  have hcont : ∀ {u u' : ℂ → ℂ}, (∀ z ∈ Metric.ball c ε, HasDerivAt u (u' z) z) →
      ∀ t, ContDiffAt ℝ 1 (δ fun z => u (ψ z) - u z) t := fun {u _} hu t => by
    by_cases ht : W t
    · exact (contDiffAt_displacement Metric.isOpen_ball hu hψ (hw t ht) ht.2
        (hψ₂ _ ht.2)).1.congr_of_eventuallyEq (hδ₁ (fun z => u (ψ z) - u z) t ht)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hδ₂ (fun z => u (ψ z) - u z) (fun z hz => by rw [hz, sub_self]) t ht)
  have hlog : ∀ {h : X → ℂ}, (∀ p ∈ U, IsRegularAt h p) → ∀ t, W t →
      logDeriv (h ∘ γ) t = logDeriv (h ∘ e.symm) (e (γ t)) * deriv (fun s => e (γ s)) t :=
    fun {h} hh t ht => by
      have h1 : h ∘ γ =ᶠ[𝓝 t] (h ∘ e.symm) ∘ fun s => e (γ s) := by
        filter_upwards [hW t ht] with s hs
        exact congrArg h (e.left_inv hs.1).symm
      have h2 : AnalyticAt ℂ (h ∘ e.symm) (e (γ t)) :=
        (hh _ (hball _ ht.2).2).analyticAt (hball _ ht.2).1
      have h3 := logDeriv_comp (g := fun s => e (γ s)) h2.differentiableAt
        ((hw t ht).differentiableAt one_ne_zero)
      rw [← h3, logDeriv_apply, logDeriv_apply, h1.deriv_eq, h1.self_of_nhds]
  have hκ : ∀ t, HasDerivAt (δ fun z => H (ψ z) - H z - a z * (b (ψ z) - b z))
      (δ (fun z => a (ψ z) - a z) t * (logDeriv (g ∘ γ) t + deriv (δ fun z => b (ψ z) - b z) t) -
        δ (fun z => b (ψ z) - b z) t * logDeriv (f ∘ γ) t) t := fun t => by
    by_cases ht : W t
    · have h1 := hasDerivAt_displacement Metric.isOpen_ball ha hb hH hψ (hw t ht) ht.2
        (hψ₂ _ ht.2)
      rw [← hlog hf t ht, ← hlog hg t ht] at h1
      have h2 := hδ₁ (fun z => b (ψ z) - b z) t ht
      rw [h2.deriv_eq, h2.self_of_nhds, (hδ₁ (fun z => a (ψ z) - a z) t ht).self_of_nhds]
      exact h1.congr_of_eventuallyEq
        (hδ₁ (fun z => H (ψ z) - H z - a z * (b (ψ z) - b z)) t ht)
    · have h2 := hδ₂ (fun z => b (ψ z) - b z) (fun z hz => by rw [hz, sub_self]) t ht
      rw [h2.self_of_nhds, (hδ₂ (fun z => a (ψ z) - a z) (fun z hz => by rw [hz, sub_self])
        t ht).self_of_nhds, zero_mul, zero_mul, sub_zero]
      exact (hasDerivAt_const t 0).congr_of_eventuallyEq
        (hδ₂ (fun z => H (ψ z) - H z - a z * (b (ψ z) - b z))
          (fun z hz => by rw [hz, sub_self, sub_self, mul_zero, sub_zero]) t ht)
  have hγ' : ∀ t, ¬ W t → γ' t = γ t := fun t ht => by
    by_cases h : γ t ∈ e.source
    · exact (if_pos h).trans ((congrArg e.symm ((hW' t ht).self_of_nhds h)).trans (e.left_inv h))
    · exact if_neg h
  have hval : ∀ {h : X → ℂ} {u : ℂ → ℂ}, (∀ z ∈ Metric.ball c ε, exp (u z) = (h ∘ e.symm) z) →
      h ∘ γ' = fun t => (h ∘ γ) t * exp (δ (fun z => u (ψ z) - u z) t) := fun {h u} hu =>
    funext fun t => by
      by_cases ht : W t
      · have h1 : γ' t = e.symm (ψ (e (γ t))) := if_pos ht.1
        have h2 : δ (fun z => u (ψ z) - u z) t = u (ψ (e (γ t))) - u (e (γ t)) := if_pos ht
        have h3 : (h ∘ γ) t = (h ∘ e.symm) (e (γ t)) := congrArg h (e.left_inv ht.1).symm
        rw [h2, h3, ← hu _ ht.2, ← exp_add, add_sub_cancel, hu _ (hψ₂ _ ht.2), Function.comp_apply,
          h1]
        rfl
      · have h2 : δ (fun z => u (ψ z) - u z) t = 0 := if_neg ht
        rw [h2, exp_zero, mul_one]
        exact congrArg h (hγ' t ht)
  have heγ' : ∀ t, W t → γ' t = e.symm (ψ (e (γ t))) := fun t ht => if_pos ht.1
  refine ⟨γ', ⟨fun t => ?_, fun t => ?_⟩, fun t => ?_, ?_⟩
  · by_cases ht : W t
    · have h1 := (hball _ (hψ₂ _ ht.2)).1
      have h2 : ContDiffAt ℝ 1 (fun s => ψ (e (γ s))) t := hψ.contDiffAt.comp t (hw t ht)
      refine contMDiffAt_of_chart (a := σ) ?_ ?_ (h2.congr_of_eventuallyEq ?_)
      · refine ContinuousAt.congr (f := fun s => e.symm (ψ (e (γ s)))) ?_
          ((hW t ht).mono fun s hs => (heγ' s hs).symm)
        exact ContinuousAt.comp (f := fun s => ψ (e (γ s))) (continuousAt_extChartAt_symm'' h1)
          h2.continuousAt
      · rw [heγ' t ht]
        exact e.map_target h1
      · filter_upwards [hW t ht] with s hs
        exact (congrArg e (heγ' s hs)).trans (e.right_inv (hball _ (hψ₂ _ hs.2)).1)
    · refine (hγ.1 t).congr_of_eventuallyEq ?_
      filter_upwards [hW' t ht] with s hs
      by_cases h : γ s ∈ e.source
      · exact (if_pos h).trans ((congrArg e.symm (hs h)).trans (e.left_inv h))
      · exact if_neg h
  · simp only [γ', hγ.2 t]
  · by_cases ht : W t
    · rw [heγ' t ht]
      refine ⟨(hball _ (hψ₂ _ ht.2)).2, fun h => hz₀γ t ht.1 (hψ₃ _ ?_)⟩
      rw [← e.right_inv (hball _ (hψ₂ _ ht.2)).1, (h : e.symm _ = σ)]
    · rw [hγ' t ht]
      refine ⟨hγU t, fun h => ht ⟨?_, ?_⟩⟩
      · rw [(h : γ t = σ)]
        exact mem_extChartAt_source σ
      · rw [(h : γ t = σ)]
        exact Metric.mem_ball_self hε
  · rw [hval ha', hval hb']
    exact loopSymbol_mul_exp (hγ.isLoop fun t => hf _ (hγU t)) (hγ.isLoop fun t => hg _ (hγU t))
      (hcont ha) (hδ fun z => a (ψ z) - a z) (hcont hb) (hδ fun z => b (ψ z) - b z) hκ
      (hδ fun z => H (ψ z) - H z - a z * (b (ψ z) - b z))

end ComplementaryLemmas

end
