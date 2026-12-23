/-
Mollification in square mean on a finite-dimensional space.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mollification in square mean

The mollification of a square integrable function is its convolution with a bump of integral one
and radius `ε`. Convolution with a kernel multiplies the norm in square mean by at most the mass
of the kernel, and the gradient of the bump has mass proportional to `ε⁻¹`.

## Main definitions

* `DiracSystem.mollifier μ ε`: the bump of radius `ε` and integral one.
* `DiracSystem.mollify μ ε w`: its convolution with `w`.

## Main results

* `DiracSystem.integral_norm_sq_le_of_kernel`: the bound of a convolution in square mean.
* `DiracSystem.integral_norm_fderiv_mollifier`: the mass of the gradient of the bump.
* `DiracSystem.integral_norm_sq_mollify_sub_le`: a function with a derivative in square mean is
  `ε`-close to its mollification.
-/

open MeasureTheory Metric
open scoped Convolution Pointwise ContDiff

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The inequality of Cauchy and Schwarz for a nonnegative weight. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {h f : α → ℝ}
    (h0 : ∀ x, 0 ≤ h x) (hi : Integrable h ν) (hf : Integrable (fun x => h x * f x) ν)
    (hf2 : Integrable (fun x => h x * f x ^ 2) ν) :
    (∫ x, h x * f x ∂ν) ^ 2 ≤ (∫ x, h x ∂ν) * ∫ x, h x * f x ^ 2 ∂ν := by
  have key : ∀ l : ℝ, 0 ≤ l ^ 2 * (∫ x, h x ∂ν) - 2 * l * (∫ x, h x * f x ∂ν) +
      ∫ x, h x * f x ^ 2 ∂ν := by
    intro l
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi.const_mul _) (hf.const_mul _),
      ← integral_add (f := fun x => l ^ 2 * h x - 2 * l * (h x * f x))
        ((hi.const_mul _).sub (hf.const_mul _)) hf2]
    refine integral_nonneg fun x => ?_
    have := mul_nonneg (h0 x) (sq_nonneg (l - f x))
    calc (0 : ℝ) ≤ h x * (l - f x) ^ 2 := this
      _ = l ^ 2 * h x - 2 * l * (h x * f x) + h x * f x ^ 2 := by ring
  have h3 := discrim_le_zero (a := ∫ x, h x ∂ν) (b := -2 * ∫ x, h x * f x ∂ν)
    (c := ∫ x, h x * f x ^ 2 ∂ν) fun l => le_of_le_of_eq (key l) (by ring)
  simp only [discrim] at h3
  nlinarith [h3]

omit [NormedSpace ℝ F] in
/-- Convolution with a nonnegative kernel multiplies the square mean norm by at most the mass of
the kernel. -/
theorem integral_norm_sq_le_of_kernel {h : E → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    (h0 : ∀ x, 0 ≤ h x) {f : E → ℝ} (hf : MemLp f 2 μ) {g : E → F}
    (hg : AEStronglyMeasurable g μ) (hle : ∀ x, ‖g x‖ ≤ ∫ t, h t * f (x - t) ∂μ) :
    MemLp g 2 μ ∧ ∫ x, ‖g x‖ ^ 2 ∂μ ≤ (∫ t, h t ∂μ) ^ 2 * ∫ x, f x ^ 2 ∂μ := by
  have hi : Integrable h μ := hc.integrable_of_hasCompactSupport hs
  have hf2 : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  set k := h ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] fun x => f x ^ 2
  have hk : Integrable k μ := hi.integrable_convolution _ hf2
  have hpt : ∀ x, ‖g x‖ ^ 2 ≤ (∫ t, h t ∂μ) * k x := by
    intro x
    have e1 := hs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hc
      (hf.locallyIntegrable one_le_two) x
    have e2 := hs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hc
      hf2.locallyIntegrable x
    exact (pow_le_pow_left₀ (norm_nonneg _) (hle x) 2).trans (sq_integral_mul_le h0 hi e1 e2)
  have hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (hk.const_mul (∫ t, h t ∂μ)).mono' (hg.norm.pow 2)
      (ae_of_all _ fun x => by simpa using hpt x)
  refine ⟨(memLp_two_iff_integrable_sq_norm hg).2 hg2, ?_⟩
  calc ∫ x, ‖g x‖ ^ 2 ∂μ ≤ ∫ x, (∫ t, h t ∂μ) * k x ∂μ := integral_mono hg2 (hk.const_mul _) hpt
    _ = _ := by
        rw [integral_const_mul, integral_convolution _ hi hf2]
        simp only [ContinuousLinearMap.mul_apply']
        ring

section Bump

variable (μ) in
/-- The bump of radius `ε` about the origin with integral one. -/
def mollifier (ε : ℝ) (x : E) : ℝ :=
  (ε ^ Module.finrank ℝ E)⁻¹ *
    (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)).normed μ (ε⁻¹ • x)

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The bump of radius `ε` is smooth. -/
theorem contDiff_mollifier (ε : ℝ) : ContDiff ℝ ∞ (mollifier μ ε) :=
  contDiff_const.mul ((ContDiffBump.contDiff_normed _).comp (contDiff_id.const_smul ε⁻¹))

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The bump of radius `ε` is nonnegative. -/
theorem mollifier_nonneg {ε : ℝ} (hε : 0 < ε) (x : E) : 0 ≤ mollifier μ ε x :=
  mul_nonneg (by positivity) (ContDiffBump.nonneg_normed _ _)

/-- The bump of radius `ε` vanishes outside the ball of radius `ε`. -/
theorem mollifier_eq_zero {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ε ≤ ‖x‖) : mollifier μ ε x = 0 := by
  refine mul_eq_zero_of_right _ (Function.notMem_support.1 fun h => ?_)
  rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hε), inv_mul_lt_iff₀ hε, mul_one] at h
  exact h.not_ge hx

/-- The support of the bump of radius `ε` lies in the closed ball of radius `ε`. -/
theorem tsupport_mollifier_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollifier μ ε) ⊆ closedBall (0 : E) ε :=
  closure_minimal (fun _ hx => mem_closedBall_zero_iff.2
    (le_of_not_gt fun h => hx (mollifier_eq_zero hε h.le))) isClosed_closedBall

/-- The bump of radius `ε` has compact support. -/
theorem hasCompactSupport_mollifier {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (mollifier μ ε) :=
  (isCompact_closedBall (0 : E) ε).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mollifier_subset hε)

/-- The bump of radius `ε` has integral one. -/
theorem integral_mollifier {ε : ℝ} (hε : 0 < ε) : ∫ x, mollifier μ ε x ∂μ = 1 := by
  simp only [mollifier]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ _ hε.le,
    ContDiffBump.integral_normed, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ hε.ne')]

variable (μ) in
/-- The mass of the gradient of the bump of radius `ε` is inversely proportional to `ε`. -/
theorem integral_norm_fderiv_mollifier : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∫ x, ‖fderiv ℝ (mollifier μ ε) x‖ ∂μ = C / ε := by
  set φ : E → ℝ := (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)).normed μ
  refine ⟨∫ x, ‖fderiv ℝ φ x‖ ∂μ, integral_nonneg fun _ => norm_nonneg _, fun ε hε => ?_⟩
  have hd : ∀ x, ‖fderiv ℝ (mollifier μ ε) x‖ =
      (ε ^ Module.finrank ℝ E)⁻¹ * ε⁻¹ * ‖fderiv ℝ φ (ε⁻¹ • x)‖ := by
    intro x
    have hφ : DifferentiableAt ℝ φ (ε⁻¹ • x) :=
      ((ContDiffBump.contDiff_normed _ (n := 1)).differentiable one_ne_zero) _
    have h1 := (hφ.hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul ε⁻¹)).const_mul (ε ^ Module.finrank ℝ E)⁻¹
    simp only [Function.comp_apply] at h1
    rw [show mollifier μ ε = fun y => (ε ^ Module.finrank ℝ E)⁻¹ * φ (ε⁻¹ • y) from rfl,
      HasFDerivAt.fderiv h1, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity), mul_assoc]
  simp_rw [hd]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ
    (fun y => ‖fderiv ℝ φ y‖) hε.le, smul_eq_mul]
  field_simp

end Bump

section Mollify

variable (μ) in
/-- The mollification of `w` at the radius `ε`. -/
def mollify (ε : ℝ) (w : E → F) : E → F :=
  mollifier μ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The value of the mollification. -/
theorem mollify_apply (ε : ℝ) (w : E → F) (x : E) :
    mollify μ ε w x = ∫ t, mollifier μ ε t • w (x - t) ∂μ :=
  rfl

variable {ε : ℝ} {w : E → F}

/-- A mollification is smooth. -/
theorem contDiff_mollify (hε : 0 < ε) (hw : LocallyIntegrable w μ) :
    ContDiff ℝ ∞ (mollify μ ε w) :=
  (hasCompactSupport_mollifier hε).contDiff_convolution_left _ (contDiff_mollifier ε) hw

/-- The derivatives of a mollification. -/
theorem fderiv_mollify_apply [CompleteSpace F] (hε : 0 < ε) (hw : LocallyIntegrable w μ) (x v : E) :
    fderiv ℝ (mollify μ ε w) x v =
      ∫ t, fderiv ℝ (mollifier μ ε) t v • w (x - t) ∂μ := by
  have h1 : ContDiff ℝ 1 (mollifier μ ε : E → ℝ) := (contDiff_mollifier ε).of_le (by simp)
  set L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have hd : HasFDerivAt (mollifier μ ε ⋆[L, μ] w) _ x :=
    (hasCompactSupport_mollifier hε).hasFDerivAt_convolution_left L h1 hw x
  have hint : Integrable (fun t => L.precompL E (fderiv ℝ (mollifier μ ε) t) (w (x - t))) μ :=
    ((hasCompactSupport_mollifier hε).fderiv ℝ).convolutionExists_left (L.precompL E)
      (h1.continuous_fderiv one_ne_zero) hw x
  unfold mollify
  rw [← hL, hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint]
  simp only [ContinuousLinearMap.precompL_apply, hL, ContinuousLinearMap.lsmul_apply]

/-- A mollification does not increase the norm in square mean. -/
theorem memLp_mollify (hε : 0 < ε) (hw : MemLp w 2 μ) :
    MemLp (mollify μ ε w) 2 μ ∧ ∫ x, ‖mollify μ ε w x‖ ^ 2 ∂μ ≤ ∫ x, ‖w x‖ ^ 2 ∂μ := by
  have h := integral_norm_sq_le_of_kernel (contDiff_mollifier ε).continuous
    (hasCompactSupport_mollifier hε) (mollifier_nonneg hε) hw.norm
    (contDiff_mollify hε (hw.locallyIntegrable one_le_two)).continuous.aestronglyMeasurable
    fun x => calc ‖mollify μ ε w x‖ ≤ ∫ t, ‖mollifier μ ε t • w (x - t)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ t, mollifier μ ε t * ‖w (x - t)‖ ∂μ := integral_congr_ae (ae_of_all _ fun t => by
          simp [norm_smul, abs_of_nonneg (mollifier_nonneg (μ := μ) hε t)])
  simpa [integral_mollifier (μ := μ) hε] using h

/-- The mollification vanishes where `w` vanishes on the ball of radius `ε`. -/
theorem mollify_eq_zero (hε : 0 < ε) {x : E} (h : ∀ y, ‖x - y‖ < ε → w y = 0) :
    mollify μ ε w x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  rcases lt_or_ge ‖t‖ ε with ht | ht
  · simp [h (x - t) (by simpa using ht)]
  · simp [mollifier_eq_zero (μ := μ) hε ht]

/-- A translate of a function with compact support is close to it in square mean, by the norm of
its derivative. -/
theorem integral_norm_sq_translate_sub_le [CompleteSpace F] {u : E → F} (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) (t : E) :
    ∫ x, ‖u (x - t) - u x‖ ^ 2 ∂μ ≤ ‖t‖ ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  have hD := hu.continuous_fderiv one_ne_zero
  have hpt : ∀ x, ‖u (x - t) - u x‖ ^ 2 ≤
      ∫ s in Set.Icc (0 : ℝ) 1, ‖t‖ ^ 2 * ‖fderiv ℝ u (x - s • t)‖ ^ 2 := by
    intro x
    have hder : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => u (x - s • t)) (-(fderiv ℝ u (x - s • t) t)) s := by
      intro s _
      have hl : HasDerivAt (fun s : ℝ => x - s • t) (-t) s := by
        simpa using ((hasDerivAt_id s).smul_const t).const_sub x
      exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hl).congr_deriv
        (by simp)
    have hci : Continuous fun s : ℝ => fderiv ℝ u (x - s • t) t :=
      (hD.comp (by fun_prop)).clm_apply continuous_const
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hci.neg.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, sub_zero] at h1
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h1
    rw [← h1]
    have hb : ‖∫ s in Set.Icc (0 : ℝ) 1, -(fderiv ℝ u (x - s • t) t)‖ ≤
        ∫ s in Set.Icc (0 : ℝ) 1, (1 : ℝ) * (‖t‖ * ‖fderiv ℝ u (x - s • t)‖) := by
      refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun s => ?_)
      · exact Continuous.integrableOn_Icc (by fun_prop)
      · simpa [mul_comm] using (fderiv ℝ u (x - s • t)).le_opNorm t
    refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
    refine (sq_integral_mul_le (fun _ => zero_le_one) (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop))).trans_eq ?_
    simp [mul_pow]
  have hcp : Continuous fun p : E × ℝ => ‖t‖ ^ 2 * ‖fderiv ℝ u (p.1 - p.2 • t)‖ ^ 2 :=
    continuous_const.mul ((hD.comp (by fun_prop)).norm.pow 2)
  have hint : Integrable (fun p : E × ℝ => ‖t‖ ^ 2 * ‖fderiv ℝ u (p.1 - p.2 • t)‖ ^ 2)
      (μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    set K := (tsupport (fderiv ℝ u)) + closedBall (0 : E) ‖t‖
    have hK : IsCompact K := ((hs.fderiv ℝ).isCompact.add (isCompact_closedBall _ _))
    have hr := hcp.continuousOn.integrableOn_compact (μ := μ.prod volume)
      (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    refine hr.of_forall_sdiff_eq_zero ((MeasurableSet.univ).prod measurableSet_Icc) ?_
    rintro ⟨y, s⟩ ⟨⟨-, hy⟩, hn⟩
    have hy' : y - s • t ∉ tsupport (fderiv ℝ u) := fun hmem => hn
      ⟨⟨_, hmem, s • t, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hy.2, sub_add_cancel _ _⟩, hy⟩
    simp [image_eq_zero_of_notMem_tsupport hy']
  have hL : Integrable (fun x => ‖u (x - t) - u x‖ ^ 2) μ :=
    hint.integral_prod_left.mono'
      ((((hu.continuous.comp (by fun_prop)).sub hu.continuous).norm.pow 2).aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa using hpt x)
  refine (integral_mono hL hint.integral_prod_left hpt).trans_eq ?_
  rw [integral_integral_swap hint]
  simp only [integral_const_mul]
  simp_rw [fun s : ℝ => integral_sub_right_eq_self (μ := μ) (fun x => ‖fderiv ℝ u x‖ ^ 2) (s • t)]
  simp

/-- A function with compact support is `ε`-close in square mean to its mollification, by the
norm of its derivative. -/
theorem integral_norm_sq_mollify_sub_le [CompleteSpace F] (hε : 0 < ε) {u : E → F}
    (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    ∫ x, ‖mollify μ ε u x - u x‖ ^ 2 ∂μ ≤ ε ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  set ρ : E → ℝ := mollifier μ ε
  have hρc : Continuous ρ := (contDiff_mollifier ε).continuous
  have hρi : Integrable ρ μ :=
    hρc.integrable_of_hasCompactSupport (hasCompactSupport_mollifier hε)
  have hex : ∀ x, Integrable (fun t => ρ t • u (x - t)) μ :=
    fun x => (hasCompactSupport_mollifier hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hρc hu.continuous.locallyIntegrable x
  have hpt : ∀ x, ‖mollify μ ε u x - u x‖ ^ 2 ≤
      ∫ t, ρ t * ‖u (x - t) - u x‖ ^ 2 ∂μ := by
    intro x
    have h1 : mollify μ ε u x - u x = ∫ t, ρ t • (u (x - t) - u x) ∂μ := by
      simp_rw [smul_sub]
      rw [integral_sub (hex x) (hρi.smul_const _), integral_smul_const,
        integral_mollifier hε, one_smul]
      rfl
    rw [h1]
    have hc : Continuous fun t => ‖u (x - t) - u x‖ :=
      ((hu.continuous.comp (by fun_prop)).sub continuous_const).norm
    have hsupp : ∀ {g : E → ℝ}, Continuous g → Integrable (fun t => ρ t * g t) μ :=
      fun hg => (hρc.mul hg).integrable_of_hasCompactSupport
        ((hasCompactSupport_mollifier hε).mul_right)
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun t => ?_))) 2).trans
      ((sq_integral_mul_le (mollifier_nonneg hε) hρi (hsupp hc) (hsupp (hc.pow 2))).trans_eq
        (by rw [integral_mollifier hε, one_mul]))
    simp [norm_smul, abs_of_nonneg (mollifier_nonneg (μ := μ) hε t), ρ]
  set K := tsupport u + closedBall (0 : E) ε
  have hK : IsCompact (tsupport u ∪ K) :=
    hs.isCompact.union (hs.isCompact.add (isCompact_closedBall _ _))
  have hint : Integrable (fun p : E × E => ρ p.2 * ‖u (p.1 - p.2) - u p.1‖ ^ 2) (μ.prod μ) := by
    refine ((hρc.comp continuous_snd).mul
      (((hu.continuous.comp (continuous_fst.sub continuous_snd)).sub
        (hu.continuous.comp continuous_fst)).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hK.prod (isCompact_closedBall (0 : E) ε)) ?_)
    rintro ⟨x, t⟩ hn
    by_cases ht : t ∈ closedBall (0 : E) ε
    · have hx : x ∉ tsupport u ∧ x - t ∉ tsupport u :=
        ⟨fun h => hn ⟨Or.inl h, ht⟩,
          fun h => hn ⟨Or.inr ⟨_, h, t, ht, sub_add_cancel _ _⟩, ht⟩⟩
      simp [image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2]
    · simp [ρ, mollifier_eq_zero (μ := μ) hε (le_of_lt (by simpa using ht))]
  have hL : Integrable (fun x => ‖mollify μ ε u x - u x‖ ^ 2) μ :=
    hint.integral_prod_left.mono'
      (((contDiff_mollify hε hu.continuous.locallyIntegrable).continuous.sub
        hu.continuous).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using hpt x)
  refine (integral_mono hL hint.integral_prod_left hpt).trans ?_
  rw [integral_integral_swap hint]
  refine (integral_mono hint.integral_prod_right
    (hρi.mul_const (ε ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ)) fun t => ?_).trans_eq
    (by rw [integral_mul_const, integral_mollifier hε, one_mul])
  dsimp only
  rw [integral_const_mul]
  rcases lt_or_ge ‖t‖ ε with ht | ht
  · refine mul_le_mul_of_nonneg_left ((integral_norm_sq_translate_sub_le hu hs t).trans ?_)
      (mollifier_nonneg hε t)
    gcongr
  · simp [ρ, mollifier_eq_zero (μ := μ) hε ht]

end Mollify

end DiracSystem
