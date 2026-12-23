/-
Solutions of the Cauchy-Riemann equation on the half-plane with real edge values.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Operators
import Canon.Lemmas.BareCurves.Linear.Coordinates

/-!
# Solutions with real edge values

A smooth right-hand side with support in a bounded part of the open half-plane is `∂ₛu + i ∂ₜu`
there for a smooth map `u` that is real on the edge and bounded by the norm of the right-hand side
in `L⁴`.

## Main results

* `BareCurves.exists_edge_solution`: this solution.
-/

open Complex ContinuousLinearMap HolomorphicDisc MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Convolution ENNReal NNReal

noncomputable section

namespace BareCurves

variable {n : ℕ}

/-- A solution on a square. -/
theorem exists_plane_solution (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0, ∀ f : ℝ × ℝ → Fin n → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 R →
      ∃ w : ℝ × ℝ → Fin n → ℂ, ContDiff ℝ ∞ w ∧
        (∀ q ∈ ball (0 : ℝ × ℝ) R, fderiv ℝ w q (1, 0) + I • fderiv ℝ w q (0, 1) = f q) ∧
          ∀ q, ‖w q‖ₑ ≤ C * eLpNorm f 4 volume := by
  obtain ⟨C, hC⟩ := exists_convolution_le (Fin n → ℂ)
  obtain ⟨L, hLR, hL⟩ : ∃ L : ℝ, L = 2 * R ∧ 0 < L := ⟨_, rfl, by positivity⟩
  let g : ℂ ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.smulLeft (Units.mk0 L hL.ne')).trans
    equivRealProdCLM
  have hg : ∀ z, g z = (L * z.re, L * z.im) := fun z => by simp [g, Units.smul_def]
  have hgs : ∀ q, g.symm q = ⟨L⁻¹ * q.1, L⁻¹ * q.2⟩ := fun q => by
    rw [ContinuousLinearEquiv.symm_apply_eq, hg]
    simp [hL.ne']
  have hmap : Measure.map g volume = ENNReal.ofReal (L ^ 2)⁻¹ • volume := by
    have h1 : (g : ℂ → ℝ × ℝ) = (fun q => L • q) ∘ equivRealProdCLM := funext fun z => by
      rw [hg]
      rfl
    have h2 := Measure.map_addHaar_smul (volume : Measure (ℝ × ℝ)) hL.ne'
    rw [h1, ← Measure.map_map (measurable_const_smul L) equivRealProdCLM.continuous.measurable]
    rw [show Measure.map equivRealProdCLM volume = volume from
      volume_preserving_equiv_real_prod.map_eq, h2, abs_of_nonneg (by positivity)]
    simp
  refine ⟨C * L.toNNReal * (ENNReal.ofReal (L ^ 2)⁻¹ ^ (1 / 4 : ℝ)).toNNReal, fun f hf hs => ?_⟩
  have hσ : ContDiff ℝ ∞ (f ∘ g) := hf.comp g.contDiff
  have hσc : HasCompactSupport (f ∘ g) :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
      ((subset_tsupport f).trans hs)).comp_homeomorph g.toHomeomorph
  have hσs : (f ∘ g).support ⊆ closedBall 0 2 := fun z hz => by
    have h1 := mem_closedBall_zero_iff.1 (hs (subset_tsupport f hz))
    rw [hg, Prod.norm_mk, max_le_iff, norm_mul, norm_mul, Real.norm_of_nonneg hL.le] at h1
    rw [mem_closedBall_zero_iff]
    have h2 := Complex.norm_le_abs_re_add_abs_im z
    have h3 : |z.re| ≤ 1 := by
      by_contra! h
      nlinarith [h1.1, Real.norm_eq_abs z.re]
    have h4 : |z.im| ≤ 1 := by
      by_contra! h
      nlinarith [h1.2, Real.norm_eq_abs z.im]
    linarith
  set u := kernel ⋆[lsmul ℝ ℂ, volume] (f ∘ g) with hu
  have hud : ContDiff ℝ ∞ u := (contDiff_convolution hσ hσc).1
  refine ⟨fun q => L • u (g.symm q), (hud.comp g.symm.contDiff).const_smul _, fun q hq => ?_,
    fun q => ?_⟩
  · have h1 : ∀ v, fderiv ℝ (fun q => L • u (g.symm q)) q v =
        L • fderiv ℝ u (g.symm q) (g.symm v) := fun v => by
      have h := ((hud.differentiable (by simp) (g.symm q)).hasFDerivAt.comp q
        g.symm.hasFDerivAt).const_smul L
      exact congrArg (fun T : ℝ × ℝ →L[ℝ] Fin n → ℂ => T v) h.fderiv
    have h2 : g.symm (1, 0) = L⁻¹ • (1 : ℂ) := by
      rw [hgs]
      apply Complex.ext <;> simp
    have h3 : g.symm (0, 1) = L⁻¹ • I := by
      rw [hgs]
      apply Complex.ext <;> simp
    have hz : g.symm q ∈ ball (0 : ℂ) 1 := by
      have h4 := mem_ball_zero_iff.1 hq
      rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h4
      have h5 := Complex.norm_le_abs_re_add_abs_im (g.symm q)
      rw [hgs] at h5 ⊢
      rw [mem_ball_zero_iff]
      simp only [abs_mul, abs_inv, abs_of_pos hL] at h5
      refine h5.trans_lt ?_
      rw [← mul_add, inv_mul_lt_iff₀ hL]
      linarith
    rw [h1, h1, h2, h3, map_smul, map_smul, smul_inv_smul₀ hL.ne', smul_inv_smul₀ hL.ne',
      fderiv_convolution_add hσ hσc hσs hz, Function.comp_apply, g.apply_symm_apply]
  · have h1 : eLpNorm (f ∘ g) 4 volume =
        ENNReal.ofReal (L ^ 2)⁻¹ ^ (1 / 4 : ℝ) * eLpNorm f 4 volume := by
      rw [← eLpNorm_map_measure hf.continuous.aestronglyMeasurable
        g.continuous.measurable.aemeasurable, hmap, eLpNorm_smul_measure_of_ne_top (by simp),
        smul_eq_mul]
      simp
    have h2 : ‖L‖ₑ = L.toNNReal := by
      rw [← ofReal_norm, Real.norm_of_nonneg hL.le]
      rfl
    have h3 : ((ENNReal.ofReal (L ^ 2)⁻¹ ^ (1 / 4 : ℝ)).toNNReal : ℝ≥0∞) =
        ENNReal.ofReal (L ^ 2)⁻¹ ^ (1 / 4 : ℝ) :=
      ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    rw [enorm_smul, h2]
    push_cast
    rw [h3, mul_comm (C : ℝ≥0∞), mul_assoc, mul_assoc, ← h1]
    exact mul_le_mul_right ((hC _ hσ hσc).1 _) _

/-- **A solution with real edge values.** -/
theorem exists_edge_solution (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0, ∀ f : ℝ × ℝ → Fin n → ℂ, ContDiff ℝ ∞ f →
      tsupport f ⊆ closedBall 0 R ∩ {q | 0 < q.1} → ∃ u : ℝ × ℝ → Fin n → ℂ, ContDiff ℝ ∞ u ∧
        (∀ t k, (u (0, t) k).im = 0) ∧ (∀ q ∈ halfPlane ∩ ball 0 R,
          fderiv ℝ u q (1, 0) + I • fderiv ℝ u q (0, 1) = f q) ∧
          ∀ q, ‖u q‖ₑ ≤ C * eLpNorm f 4 volume := by
  obtain ⟨C, hC⟩ := exists_plane_solution n hR
  refine ⟨2 * C, fun f hf hs => ?_⟩
  obtain ⟨w, hw, hwf, hwC⟩ := hC f hf (hs.trans inter_subset_left)
  let c : (Fin n → ℂ) →L[ℝ] Fin n → ℂ :=
    ContinuousLinearMap.pi fun k => (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj k)
  have hc : ∀ y k, c y k = conj (y k) := fun y k => rfl
  let r : ℝ × ℝ →L[ℝ] ℝ × ℝ := (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hr : ∀ q, r q = (-q.1, q.2) := fun q => rfl
  refine ⟨fun q => w q + c (w (r q)), hw.add (c.contDiff.comp (hw.comp r.contDiff)),
    fun t k => ?_, fun q hq => ?_, fun q => ?_⟩
  · simp [hr, hc]
  · have h1 : ∀ v, fderiv ℝ (fun q => w q + c (w (r q))) q v =
        fderiv ℝ w q v + c (fderiv ℝ w (r q) (r v)) := fun v => by
      have h := (hw.differentiable (by simp) q).hasFDerivAt.add (c.hasFDerivAt.comp q
        ((hw.differentiable (by simp) (r q)).hasFDerivAt.comp q r.hasFDerivAt))
      exact congrArg (fun T : ℝ × ℝ →L[ℝ] Fin n → ℂ => T v) h.fderiv
    have h2 : r q ∈ ball (0 : ℝ × ℝ) R := by
      have h := hq.2
      rw [mem_ball_zero_iff, Prod.norm_def] at h ⊢
      rwa [hr, norm_neg]
    have h3 : f (r q) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have h4 : 0 < -q.1 := (hs h).2
      have h5 : 0 ≤ q.1 := hq.1
      linarith
    have h4 := hwf _ h2
    rw [h3] at h4
    have h5 := congrArg c h4
    have h6 : c (I • fderiv ℝ w (r q) (0, 1)) = -I • c (fderiv ℝ w (r q) (0, 1)) := by
      ext k
      simp [hc]
    rw [map_add, h6, map_zero] at h5
    have h7 : r (1, 0) = -(1, 0) := by simp [hr]
    have h8 : r (0, 1) = (0, 1) := by simp [hr]
    rw [h1, h1, h7, h8, map_neg, map_neg, ← hwf q hq.2, smul_add]
    have h9 : c (fderiv ℝ w (r q) (1, 0)) = I • c (fderiv ℝ w (r q) (0, 1)) := by
      rw [← sub_eq_zero, ← h5, neg_smul, sub_eq_add_neg]
    rw [h9]
    abel
  · have h1 : ‖c (w (r q))‖ₑ = ‖w (r q)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      simp [Pi.norm_def, hc]
    refine (enorm_add_le _ _).trans ?_
    rw [h1]
    refine (add_le_add (hwC q) (hwC (r q))).trans_eq ?_
    push_cast
    ring

end BareCurves

end
