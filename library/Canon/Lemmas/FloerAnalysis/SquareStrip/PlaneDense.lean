/-
Smooth functions on a wide strip: the values of the standard operator are dense.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Smooth functions on a wide strip are dense

The values of the operator `d/dt - i d/ds` with the mass of the interval, at smooth functions with
compact support that are real on the edges of the strip, are dense in the square integrable paths.

## Main result

* `FloerAnalysis.dense_isStripTest`
-/

open MeasureTheory Set Complex
open scoped ContDiff RealInnerProductSpace Topology
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

section Weak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {x x' p p' : SquarePaths H}

/-- Integrals of a weak derivative, tested with a path and its translates. -/
private theorem inner_eq_zero_of_weak (hp : IsTimeDeriv p p')
    (h : ∀ s, ⟪cutPath 1 (-s) p, x'⟫ + ⟪cutPath 1 (-s) p', x⟫ = 0) (c : ℝ) :
    ⟪p, cutPath 1 c x - (x + ∫ s in (0 : ℝ)..c, cutPath 1 s x')⟫ = 0 := by
  have hc := continuous_cutPath_one x'
  have h2 (s : ℝ) (z : SquarePaths H) : ⟪cutPath 1 (-s) p, z⟫ = ⟪p, cutPath 1 s z⟫ := by
    rw [← inner_cutPath_one s, cutPath_one_add, add_neg_cancel, cutPath_one]
  have h3 (s : ℝ) : HasDerivAt (fun s => ⟪p, cutPath 1 s x⟫) ⟪p, cutPath 1 s x'⟫ s := by
    have h4 := ((hp.hasDerivAt (-s)).scomp s (hasDerivAt_neg s)).inner ℝ (hasDerivAt_const s x)
    refine (h4.congr_of_eventuallyEq (.of_forall fun a => (h2 a x).symm)).congr_deriv ?_
    have h5 := h s
    rw [h2] at h5
    rw [inner_zero_right, zero_add, neg_smul, one_smul, inner_neg_left]
    linarith
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := c) (fun s _ => h3 s)
    ((continuous_const.inner hc).intervalIntegrable _ _)
  have h5 := (innerSL ℝ p).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 c)
  simp only [innerSL_apply_apply] at h5
  rw [h5, cutPath_one] at h4
  rw [inner_sub_right, inner_add_right, h4]
  ring

omit [CompleteSpace H] in
/-- Products of test functions of the time with vectors. -/
private theorem exists_isTimeDeriv {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (v : H) : ∃ p p' : SquarePaths H, IsTimeDeriv p p' ∧ (p =ᵐ[volume] fun t => θ t • v) ∧
      p' =ᵐ[volume] fun t => deriv θ t • v := by
  have hu : ContDiff ℝ ∞ fun t => θ t • v := hθ.smul contDiff_const
  have hc : HasCompactSupport fun t => θ t • v := hθc.smul_right
  have hm := hu.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc
  have hm' := (hu.continuous_deriv (by simp)).memLp_of_hasCompactSupport (p := 2) (μ := volume)
    hc.deriv
  refine ⟨_, _, isTimeDeriv_of_hasCompactSupport (hu.of_le (by simp)) hc hm hm', hm.coeFn_toLp,
    hm'.coeFn_toLp.trans (.of_forall fun t => ?_)⟩
  exact ((hθ.differentiable (by simp) t).hasDerivAt.smul_const v).deriv

/-- Weak derivatives of square integrable paths are derivatives. -/
private theorem isTimeDeriv_of_inner {D : Set H} (hD : Dense D)
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → ∀ v ∈ D, ∀ p p' : SquarePaths H,
      p =ᵐ[volume] (fun t => θ t • v) → p' =ᵐ[volume] (fun t => deriv θ t • v) →
        ⟪p, x'⟫ + ⟪p', x⟫ = 0) : IsTimeDeriv x x' := by
  refine isTimeDeriv_iff.2 fun c => ?_
  obtain ⟨g, hg⟩ : ∃ g, g = cutPath 1 c x - (x + ∫ s in (0 : ℝ)..c, cutPath 1 s x') := ⟨_, rfl⟩
  have h0 : DenseRange (ℝ ∙ g)ᗮ.subtype := denseRange_of_smul hD fun θ hθ hθc v hv => by
    obtain ⟨p, p', hp, h1, h2⟩ := exists_isTimeDeriv hθ hθc v
    refine ⟨⟨p, Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_⟩, h1⟩
    rw [hg]
    refine inner_eq_zero_of_weak hp (fun s => ?_) c
    have h3 := (measurePreserving_add_right volume (-s)).quasiMeasurePreserving
    refine h (fun t => θ (t + -s)) (hθ.comp (by fun_prop))
      (hθc.comp_homeomorph (.addRight (-s))) v hv _ _ ((coeFn_cutPath_one (-s) p).trans (h3.ae h1))
        ?_
    simp only [deriv_comp_add_const]
    exact (coeFn_cutPath_one (-s) p').trans (h3.ae h2)
  have h1 : ⟪g, g⟫ = 0 := h0.induction_on (p := fun q => ⟪g, q⟫ = 0) g
    (isClosed_eq (by fun_prop) continuous_const)
      fun q => Submodule.mem_orthogonal_singleton_iff_inner_right.1 q.2
  exact sub_eq_zero.1 (hg.symm.trans ((inner_self_eq_zero (𝕜 := ℝ)).1 h1))

end Weak

variable {d : ℕ} {α β : ℝ}

/-- The solutions of the equation on the interval are restrictions of smooth functions. -/
private theorem exists_profile (hαβ : α < β) {g : ℝ → EuclideanSpace ℂ (Fin d)}
    (hg : ContDiff ℝ ∞ g) {v : IntervalFunctions d α β} (hv : v =ᵐ[volume.restrict (Icc α β)] g) :
    ∃ w : ℝ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      conjVector d (w α) = w α ∧ conjVector d (w β) = w β ∧
      intervalInverse α β v =ᵐ[volume.restrict (Icc α β)] w ∧
      ∀ s ∈ Icc α β, (intervalMass α β : ℂ) • w s - I • deriv w s = g s := by
  obtain ⟨u, hu, hα, hβ, huv⟩ := exists_intervalInverse_eq hαβ subset_rfl hg.continuous hv
  have hus : ContDiff ℝ ∞ u := contDiff_infty.2 fun n => by
    induction n with
    | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hu s).continuousAt)
    | succ n ih =>
      have h1 : ContDiff ℝ n (deriv u) := by
        rw [funext fun s => (hu s).deriv]
        exact ((hg.of_le (by exact_mod_cast le_top)).sub
          (ih.const_smul (intervalMass α β : ℂ))).const_smul I
      exact_mod_cast contDiff_succ_iff_deriv.2 ⟨fun s => (hu s).differentiableAt, by simp, h1⟩
  let f : ContDiffBump ((α + β) / 2) := ⟨β - α, β - α + 1, by linarith, by linarith⟩
  have hf (s : ℝ) (hs : s ∈ Icc α β) : (fun s => f s • u s) =ᶠ[𝓝 s] u := by
    have h1 : s ∈ Metric.ball ((α + β) / 2) f.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    filter_upwards [f.eventuallyEq_one_of_mem_ball h1] with x hx
    rw [hx, Pi.one_apply, one_smul]
  have hα' := (hf α (left_mem_Icc.2 hαβ.le)).eq_of_nhds
  have hβ' := (hf β (right_mem_Icc.2 hαβ.le)).eq_of_nhds
  refine ⟨fun s => f s • u s, f.contDiff.smul hus, f.hasCompactSupport.smul_right, ?_, ?_, ?_,
    fun s hs => ?_⟩
  · exact (congrArg (conjVector d) hα').trans (hα.trans hα'.symm)
  · exact (congrArg (conjVector d) hβ').trans (hβ.trans hβ'.symm)
  · filter_upwards [huv, ae_restrict_mem measurableSet_Icc] with s h1 hs
    rw [h1, indicator_of_mem hs, (hf s hs).eq_of_nhds]
  · rw [(hf s hs).deriv_eq, (hu s).deriv, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add]
    exact (congrArg (_ • · + _) (hf s hs).eq_of_nhds).trans (add_sub_cancel _ _)

/-- The products of test functions of the time with functions on the interval. -/
private theorem exists_isStripTest {w g : ℝ → EuclideanSpace ℂ (Fin d)} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hα : conjVector d (w α) = w α) (hβ : conjVector d (w β) = w β)
    (hg : ∀ s ∈ Icc α β, (intervalMass α β : ℂ) • w s - I • deriv w s = g s) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
    ∃ a : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a ∧ ∀ s ∈ Icc α β, ∀ t,
      fderiv ℝ a ⟨s, t⟩ I + ((intervalMass α β : ℂ) • a ⟨s, t⟩ - I • fderiv ℝ a ⟨s, t⟩ 1) =
        θ t • g s + deriv θ t • w s := by
  have h1 (z : ℂ) : HasFDerivAt (fun z : ℂ => θ z.im • w z.re) _ z :=
    ((hθ.differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt).smul
      ((hw.differentiable (by simp) z.re).hasDerivAt.hasFDerivAt.comp z reCLM.hasFDerivAt)
  refine ⟨fun z => θ z.im • w z.re, ⟨(hθ.comp imCLM.contDiff).smul (hw.comp reCLM.contDiff), ?_,
    fun t => ?_, fun t => ?_⟩, fun s hs t => ?_⟩
  · refine .intro (hwc.isCompact.reProdIm hθc.isCompact) fun z hz => ?_
    by_cases h2 : z.re ∈ tsupport w
    · rw [image_eq_zero_of_notMem_tsupport fun h3 => hz ⟨h2, h3⟩, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport h2, smul_zero]
  · simp only [map_smul, hα]
  · simp only [map_smul, hβ]
  · rw [(h1 _).fderiv, ← hg s hs]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, imCLM_apply, I_im,
      ContinuousLinearMap.comp_apply, reCLM_apply, I_re, one_re, one_im, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, zero_smul, smul_zero, zero_add, one_smul, add_zero,
      smul_eq_mul, mul_one, mul_zero]
    rw [add_comm, smul_sub, smul_comm (θ t), smul_comm (θ t) I]

/-- **Smooth functions on a wide strip**, real on its edges: the values of the standard operator are
dense. -/
theorem dense_isStripTest (hαβ : α < β) : Dense {x : SquarePaths (IntervalFunctions d α β) |
    ∃ a : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a ∧
      IsPlanePath (fun z => fderiv ℝ a z I +
        ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)) x} := by
  let X : Submodule ℝ (SquarePaths (IntervalFunctions d α β)) :=
    { carrier := {x | ∃ a : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a ∧
        IsPlanePath (fun z => fderiv ℝ a z I +
          ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)) x}
      zero_mem' := ⟨0, ⟨contDiff_const, .zero, by simp, by simp⟩, by
        filter_upwards [Lp.coeFn_zero (IntervalFunctions d α β) 2 volume] with t h1
        rw [h1, Pi.zero_apply]
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2
          (volume.restrict (Icc α β))] with s h2
        rw [h2]
        simp⟩
      add_mem' := by
        rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
        refine ⟨a + b, ⟨ha.contDiff.add hb.contDiff, ha.hasCompactSupport.add hb.hasCompactSupport,
          fun t => by simp [ha.left, hb.left], fun t => by simp [ha.right, hb.right]⟩, ?_⟩
        filter_upwards [hx, hy, Lp.coeFn_add x y] with t h1 h2 h3
        rw [h3, Pi.add_apply]
        filter_upwards [h1, h2, Lp.coeFn_add (x t) (y t)] with s h4 h5 h6
        rw [h6, Pi.add_apply, h4, h5, fderiv_add (ha.contDiff.differentiable (by simp) _)
          (hb.contDiff.differentiable (by simp) _)]
        simp only [add_apply, Pi.add_apply, smul_add]
        abel
      smul_mem' := by
        rintro c x ⟨a, ha, hx⟩
        refine ⟨c • a, ⟨ha.contDiff.const_smul c, ha.hasCompactSupport.smul_left,
          fun t => by simp [ha.left], fun t => by simp [ha.right]⟩, ?_⟩
        filter_upwards [hx, Lp.coeFn_smul c x] with t h1 h3
        rw [h3, Pi.smul_apply]
        filter_upwards [h1, Lp.coeFn_smul c (x t)] with s h4 h6
        rw [h6, Pi.smul_apply, h4, fderiv_const_smul (ha.contDiff.differentiable (by simp) _)]
        simp only [smul_apply, Pi.smul_apply]
        module }
  have hG : (intervalInverse α β : IntervalFunctions d α β →L[ℝ] _).toLinearMap.IsSymmetric :=
    isSymmetric_intervalInverse hαβ subset_rfl
  have h0 : Xᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy => by
    set G : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β := intervalInverse α β
    have h1 : IsTimeDeriv (G.compLpL 2 volume y) y := by
      refine isTimeDeriv_of_inner (Lp.dense_hasCompactSupport_contDiff (p := 2)
        ENNReal.ofNat_ne_top) fun θ hθ hθc v ⟨g, hvg, _, hg⟩ p p' hp hp' => ?_
      obtain ⟨w, hw, hwc, hα, hβ, hwv, hwg⟩ := exists_profile hαβ hg hvg
      obtain ⟨a, ha, ha'⟩ := exists_isStripTest hw hwc hα hβ hwg hθ hθc
      rw [← inner_compLpL hG, ← inner_add_left]
      refine hy _ ⟨a, ha, ?_⟩
      filter_upwards [hp, hp', Lp.coeFn_add p (G.compLpL 2 volume p'),
        G.coeFn_compLpL (p := 2) p'] with t h1 h2 h3 h4
      rw [h3, Pi.add_apply, h1, h4, h2, map_smul]
      filter_upwards [Lp.coeFn_add (θ t • v) (deriv θ t • G v), Lp.coeFn_smul (θ t) v,
        Lp.coeFn_smul (deriv θ t) (G v), hvg, hwv, ae_restrict_mem measurableSet_Icc]
        with s h5 h6 h7 h8 h9 hs
      rw [h5, Pi.add_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h8, h9, ha' s hs]
    have h2 : G.compLpL 2 volume y = 0 := by
      have h3 := h1.inner_add (h1.compLpL G)
      rw [← inner_compLpL hG y] at h3
      exact (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)
    rw [h2] at h1
    exact HasDerivAt.unique h1 ((hasDerivAt_const (0 : ℝ) (0 : SquarePaths _)).congr_of_eventuallyEq
      (.of_forall fun c => map_zero (cutPath 1 c)))
  exact (Submodule.dense_iff_topologicalClosure_eq_top (s := X)).2
    (Submodule.topologicalClosure_eq_top_iff.2 h0)

end FloerAnalysis
