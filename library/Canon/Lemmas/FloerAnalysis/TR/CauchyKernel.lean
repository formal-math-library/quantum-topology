/-
The fundamental solution of the Cauchy-Riemann operator in the plane.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CauchyTransform
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Solving the Cauchy-Riemann equation by the kernel `1 / (2 π z)`

For a compactly supported `C¹` map `v` of the plane into a complex Banach space,
`∫ w⁻¹ (v_s + i v_t)(w) = -2 π v 0`, so convolution with `(2 π z)⁻¹` inverts `∂/∂s + i ∂/∂t`.
On supports in a fixed disc the inverse is bounded on `L²`.

## Main results

* `FloerAnalysis.integral_inv_smul_dbar`: the identity.
* `FloerAnalysis.exists_dbar_solution`: the solution of `u_s + i u_t = f` with its `L²` bound.
-/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Real Convolution ENNReal

noncomputable section

namespace FloerAnalysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- For a compactly supported `C¹` map of the plane, the Cauchy kernel recovers the value at the
origin from `v_s + i v_t`. -/
theorem integral_inv_smul_dbar {v : ℂ → F} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    ∫ w : ℂ, w⁻¹ • (fderiv ℝ v w 1 + Complex.I • fderiv ℝ v w Complex.I) = -(2 * π) • v 0 := by
  set P : ℝ × ℝ → ℂ := fun x => x.1 * (Real.cos x.2 + Real.sin x.2 * Complex.I) with hP
  set A : ℝ × ℝ → F := fun x => fderiv ℝ v (P x) (Real.cos x.2 + Real.sin x.2 * Complex.I) with hA
  set B : ℝ × ℝ → F := fun x =>
    fderiv ℝ v (P x) (-(Real.sin x.2 : ℂ) + Real.cos x.2 * Complex.I) with hB
  have hPc : Continuous P := by fun_prop
  have hd := hv.continuous_fderiv one_ne_zero
  have hAc : Continuous A := (hd.comp hPc).clm_apply (by fun_prop)
  have hBc : Continuous B := (hd.comp hPc).clm_apply (by fun_prop)
  have hPn : ∀ x : ℝ × ℝ, ‖P x‖ = |x.1| := fun x => by
    simp [hP]
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hout : ∀ x : ℝ × ℝ, R < x.1 → fderiv ℝ v (P x) = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ fun hmem => by
      have h := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, hPn] at h
      exact absurd ((le_abs_self _).trans h) (not_le.2 hx)
  have hint : ∀ G : ℝ × ℝ → F, Continuous G → (∀ x : ℝ × ℝ, R < x.1 → G x = 0) →
      IntegrableOn G (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := fun G hG h0 =>
    ((hG.continuousOn.integrableOn_compact (isCompact_Icc.prod
        isCompact_Icc)).of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) fun x hx => h0 x (by
        by_contra h
        exact hx.2 ⟨⟨(le_of_lt hx.1.1 : (0 : ℝ) ≤ x.1), not_lt.1 h⟩, Ioo_subset_Icc_self hx.1.2⟩))
  have iA := hint A hAc fun x hx => by simp [hA, hout x hx]
  have iB := hint B hBc fun x hx => by simp [hB, hout x hx]
  have hvP : ∀ (x : ℝ × ℝ) (e : ℂ) (γ : ℝ → ℂ) (t : ℝ), γ t = P x → HasDerivAt γ e t →
      HasDerivAt (fun y => v (γ y)) (fderiv ℝ v (P x) e) t := fun x e γ t hγ hd => by
    rw [← hγ]
    exact ((hv.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hd
  -- the radial part
  have hA1 : ∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, A x = -(2 * π) • v 0 := by
    have hr : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), A (r, θ) = -v 0 := fun θ => by
      have hder : ∀ r : ℝ, HasDerivAt (fun y => v (P (y, θ))) (A (r, θ)) r := fun r =>
        hvP (r, θ) _ _ r rfl (by
          simpa [hP] using ((hasDerivAt_id r).ofReal_comp.mul_const
            (((Real.cos θ : ℝ) : ℂ) + (Real.sin θ : ℝ) * Complex.I)))
      have hlim : Tendsto (fun y => v (P (y, θ))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop R] with r hr
        refine (image_eq_zero_of_notMem_tsupport fun hmem => ?_).symm
        have h := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right, hPn] at h
        exact absurd ((le_abs_self _).trans h) (not_le.2 hr)
      have hi : IntegrableOn (fun r => A (r, θ)) (Ioi (0 : ℝ)) :=
        ((hAc.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
          (isCompact_Icc (a := 0) (b := R))).of_forall_sdiff_eq_zero measurableSet_Ioi
            fun r hr => by
          have : R < r := not_le.1 fun h => hr.2 ⟨le_of_lt hr.1, h⟩
          simp [hA, hout (r, θ) this]
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hder r) hi hlim]
      simp [hP]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← setIntegral_prod_swap,
      setIntegral_prod (fun z : ℝ × ℝ => A z.swap) iA.swap]
    simp only [Prod.swap_prod_mk, hr, setIntegral_const]
    simp [Real.pi_pos.le, two_mul, add_smul]
  -- the angular part
  have hB1 : ∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, B x = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, setIntegral_prod B iB]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    have hder : ∀ θ : ℝ, HasDerivAt (fun y => v (P (r, y))) (r • B (r, θ)) θ := fun θ => by
      rw [hB, ← map_smul]
      refine hvP (r, θ) _ _ θ rfl ?_
      have h := (((Real.hasDerivAt_cos θ).ofReal_comp.add
        ((Real.hasDerivAt_sin θ).ofReal_comp.mul_const Complex.I)).const_mul (r : ℂ))
      simpa [hP, Complex.real_smul, mul_add] using h
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ)
      (((continuous_const.smul (hBc.comp (continuous_const.prodMk
          continuous_id)))).intervalIntegrable
        (-π) π)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      integral_smul] at h
    have hend : P (r, π) = P (r, -π) := by simp [hP]
    rw [hend, sub_self, smul_eq_zero] at h
    exact h.resolve_left (ne_of_gt hr)
  rw [← Complex.integral_comp_polarCoord_symm]
  have htar : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  calc ∫ x in polarCoord.target, x.1 • (fun w => w⁻¹ •
        (fderiv ℝ v w 1 + Complex.I • fderiv ℝ v w Complex.I)) (Complex.polarCoord.symm x)
      = ∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (A x + Complex.I • B x) := by
        rw [htar]
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun x hx => ?_
        have hr : (x.1 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx.1)
        set c : ℂ := (Real.cos x.2 : ℂ) + (Real.sin x.2 : ℂ) * Complex.I with hc'
        have hsc : (Real.cos x.2 : ℂ) ^ 2 + (Real.sin x.2 : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq x.2
        have hinv : (x.1 : ℂ) * ((x.1 : ℂ) * c)⁻¹ =
            (Real.cos x.2 : ℂ) - (Real.sin x.2 : ℂ) * Complex.I := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
          refine inv_eq_of_mul_eq_one_right ?_
          rw [hc']
          linear_combination hsc - (Real.sin x.2 : ℂ) ^ 2 * Complex.I_mul_I
        have hlin : ∀ (L : ℂ →L[ℝ] F) (a b : ℝ),
            L ((a : ℂ) + (b : ℂ) * Complex.I) = (a : ℂ) • L 1 + (b : ℂ) • L Complex.I :=
          fun L a b => by
            rw [show (a : ℂ) + (b : ℂ) * Complex.I = a • (1 : ℂ) + b • Complex.I by
              simp [Complex.real_smul], map_add, map_smul, map_smul]
            simp [Complex.coe_smul]
        simp only [Complex.polarCoord_symm_apply, ← Complex.coe_smul, smul_smul]
        rw [hinv, hA, hB]
        beta_reduce
        rw [hlin, show (-(Real.sin x.2 : ℂ)) = ((-Real.sin x.2 : ℝ) : ℂ) by simp,
          hlin]
        simp only [hP, smul_add, smul_smul, Complex.ofReal_neg]
        match_scalars <;> ring_nf <;> (simp only [Complex.I_sq]; ring)
    _ = -(2 * π) • v 0 := by
        have iB' : Integrable (fun x => Complex.I • B x)
            (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) := iB.smul Complex.I
        rw [integral_add iA iB',
          integral_smul, hA1, hB1]
        simp

/-- Cauchy-Schwarz for a weight: `(∫ g h)² ≤ (∫ g) (∫ g h²)`. -/
theorem sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {g h : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) :
    (∫⁻ a, g a * h a ∂μ) ^ 2 ≤ (∫⁻ a, g a ∂μ) * ∫⁻ a, g a * h a ^ 2 ∂μ := by
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun a => g a ^ (1 / 2 : ℝ)) (g := fun a => g a ^ (1 / 2 : ℝ) * h a)
    (hg.pow_const _) ((hg.pow_const _).mul hh)
  have e₁ : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e₂ : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]
    norm_num
  have e₃ : ∀ a, (g a ^ (1 / 2 : ℝ) * h a) ^ (2 : ℝ) = g a * h a ^ 2 := fun a => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, e₂, ENNReal.rpow_two]
  simp only [Pi.mul_apply, ← mul_assoc, e₁, e₂, e₃] at key
  calc (∫⁻ a, g a * h a ∂μ) ^ 2
      ≤ ((∫⁻ a, g a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a * h a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' key 2
    _ = _ := by rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, e₂, e₂]

/-- A compactly supported `Cⁿ` right-hand side, `n ≥ 1`, has a `Cⁿ` solution of `u_s + i u_t = f`,
and for supports in a fixed disc its `L²` norm on that disc is bounded by that of `f`. -/
theorem exists_dbar_solution (R : ℝ) {n : ℕ∞} (hn : 1 ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℂ → F, ContDiff ℝ n f →
    HasCompactSupport f → tsupport f ⊆ Metric.closedBall 0 R →
    ∃ u : ℂ → F, ContDiff ℝ n u ∧
      (∀ z, fderiv ℝ u z 1 + Complex.I • fderiv ℝ u z Complex.I = f z) ∧
      ∫⁻ z in Metric.closedBall 0 R, ‖u z‖ₑ ^ 2 ≤ C * ∫⁻ z, ‖f z‖ₑ ^ 2 := by
  set k : ℂ → ℂ := fun t => ((2 * π : ℝ)⁻¹ : ℂ) * t⁻¹ with hk
  have hkl : LocallyIntegrable k := by
    simpa [hk, Pi.smul_def] using locallyIntegrable_inv.smul ((2 * π : ℝ)⁻¹ : ℂ)
  set K₂ := Metric.closedBall (0 : ℂ) (2 * R) with hK₂
  set g : ℂ → ℝ≥0∞ := K₂.indicator fun t => ‖k t‖ₑ with hg
  have hgm : Measurable g :=
    ((measurable_const.mul measurable_inv).enorm).indicator measurableSet_closedBall
  set M := ∫⁻ t, g t with hM
  have hMtop : M ≠ ∞ := by
    rw [hM, hg, lintegral_indicator measurableSet_closedBall]
    exact ((hkl.integrableOn_isCompact (isCompact_closedBall _ _)).2).ne
  refine ⟨M * M, ENNReal.mul_ne_top hMtop hMtop, fun f hfn hc hsupp => ?_⟩
  have hf : ContDiff ℝ 1 f := hfn.of_le (by exact_mod_cast hn)
  set L : ℂ →L[ℝ] F →L[ℝ] F := lsmul ℝ ℂ with hL
  set u := k ⋆[L] f with hu
  refine ⟨u, hc.contDiff_convolution_right L hkl hfn, fun z => ?_, ?_⟩
  · have hd := hc.hasFDerivAt_convolution_right L hkl hf z
    have hi : Integrable fun t => L.precompR ℂ (k t) (fderiv ℝ f (z - t)) :=
      (hc.fderiv ℝ).convolutionExists_right (L.precompR ℂ) hkl
        (hf.continuous_fderiv one_ne_zero) z
    rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi,
      ContinuousLinearMap.integral_apply hi, ← integral_smul, ← integral_add
        (hi.apply_continuousLinearMap 1) (show Integrable fun t =>
          Complex.I • (L.precompR ℂ (k t) (fderiv ℝ f (z - t))) Complex.I from
          (hi.apply_continuousLinearMap Complex.I).smul Complex.I)]
    have hvd : ∀ t : ℂ, ∀ e, fderiv ℝ (fun w => f (z - w)) t e = -fderiv ℝ f (z - t) e :=
      fun t e => by
        have h : HasFDerivAt (fun w => f (z - w))
            ((fderiv ℝ f (z - t)).comp (-ContinuousLinearMap.id ℝ ℂ)) t :=
          ((hf.differentiable one_ne_zero) (z - t)).hasFDerivAt.comp t
            ((hasFDerivAt_id t).const_sub z)
        simp [h.fderiv]
    have key := integral_inv_smul_dbar (hf.comp (contDiff_const.sub contDiff_id))
      (hc.comp_homeomorph (Homeomorph.subLeft z))
    simp only [Function.comp_def, id_eq, hvd, sub_zero] at key
    have e : ∀ t, (L.precompR ℂ (k t) (fderiv ℝ f (z - t))) 1 +
        Complex.I • (L.precompR ℂ (k t) (fderiv ℝ f (z - t))) Complex.I =
          (-(2 * π)⁻¹ : ℝ) • (t⁻¹ • (-fderiv ℝ f (z - t) 1 +
            Complex.I • -fderiv ℝ f (z - t) Complex.I)) := fun t => by
      change k t • fderiv ℝ f (z - t) 1 + Complex.I • k t • fderiv ℝ f (z - t) Complex.I = _
      simp only [hk, ← Complex.coe_smul]
      match_scalars <;> ring
    simp only [e, integral_smul, key, smul_smul]
    rw [show -(2 * π)⁻¹ * -(2 * π) = 1 by field_simp, one_smul]
  · have hfm : Measurable fun t => ‖f t‖ₑ := (continuous_enorm.comp hf.continuous).measurable
    have hb : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖u z‖ₑ ≤ ∫⁻ t, g t * ‖f (z - t)‖ₑ := by
      intro z hz
      rw [hu, convolution_def]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
      simp only [hL, lsmul_apply, enorm_smul]
      by_cases ht : t ∈ K₂
      · simp [hg, ht]
      · have : f (z - t) = 0 := image_eq_zero_of_notMem_tsupport fun hmem => ht (by
          have h := hsupp hmem
          simp only [hK₂, Metric.mem_closedBall, dist_zero_right] at hz h ⊢
          linarith [norm_sub_norm_le t z, norm_sub_rev t z])
        simp [this]
    calc ∫⁻ z in Metric.closedBall 0 R, ‖u z‖ₑ ^ 2
        ≤ ∫⁻ z in Metric.closedBall 0 R, M * ∫⁻ t, g t * ‖f (z - t)‖ₑ ^ 2 :=
          setLIntegral_mono' measurableSet_closedBall fun z hz =>
            (pow_le_pow_left' (hb z hz) 2).trans (sq_lintegral_mul_le volume hgm.aemeasurable
              (hfm.comp (measurable_const.sub measurable_id)).aemeasurable)
      _ ≤ ∫⁻ z, M * ∫⁻ t, g t * ‖f (z - t)‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
      _ = M * M * ∫⁻ z, ‖f z‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ hMtop, lintegral_lintegral_swap]
          · have h : ∀ t, ∫⁻ z, g t * ‖f (z - t)‖ₑ ^ 2 = g t * ∫⁻ z, ‖f z‖ₑ ^ 2 := fun t => by
              rw [lintegral_const_mul, lintegral_sub_right_eq_self (fun y => ‖f y‖ₑ ^ 2) t]
              exact (hfm.comp (measurable_id.sub_const t)).pow_const 2
            simp_rw [h]
            rw [lintegral_mul_const _ hgm, mul_assoc]
          · exact ((hgm.comp measurable_snd).mul
              ((hfm.comp (measurable_fst.sub measurable_snd)).pow_const 2)).aemeasurable

end FloerAnalysis
