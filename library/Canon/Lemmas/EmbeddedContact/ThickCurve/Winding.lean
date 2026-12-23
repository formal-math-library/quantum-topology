/-
Winding numbers of sections of line bundles.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.EmbeddedContact.ManyValued.Polar
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionForm
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Winding numbers of sections

The winding number of a section of a line bundle along the boundary of a disc is the integral of the
closed two-form of its zeros, by Stokes' theorem for the disc.

## Main results

* `EmbeddedContact.setIntegral_ball_fderiv_sub_eq`: Stokes' theorem for the unit disc.
* `EmbeddedContact.sub_eq_integral_windingForm`: winding numbers.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

/-- The derivative of the unit vectors. -/
private theorem hasFDerivAt_exp (x : ℝ × ℝ) : HasFDerivAt (fun x : ℝ × ℝ => exp (x.2 * I))
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (exp (x.2 * I) * I)) x := by
  have h1 : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (x.2 * I) * I) x.2 := by
    simpa using ((hasDerivAt_id (x.2 : ℂ)).mul_const I).cexp.comp_ofReal
  exact (h1.hasFDerivAt.comp x hasFDerivAt_snd).congr_fderiv (by ext <;> simp)

/-- The derivative of polar coordinates. -/
private theorem hasFDerivAt_mul_exp (x : ℝ × ℝ) : HasFDerivAt (fun x : ℝ × ℝ => x.1 * exp (x.2 * I))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (exp (x.2 * I)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (x.1 * exp (x.2 * I) * I)) x := by
  have h1 := (ofRealCLM.hasFDerivAt (x := x.1)).comp x hasFDerivAt_fst
  exact (h1.mul (hasFDerivAt_exp x)).congr_fderiv (by ext <;> simp [mul_assoc])

/-- A two-form on the plane in another orthogonal basis. -/
private theorem apply_mul_I_sub (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) :
    B z (z * I) - B (z * I) z = ‖z‖ ^ 2 * (B 1 I - B I 1) := by
  have h1 : z = z.re • (1 : ℂ) + z.im • I := by simp [re_add_im]
  have h2 : z * I = -z.im • (1 : ℂ) + z.re • I := by apply Complex.ext <;> simp
  have h3 (a b : ℝ) : B (a • 1 + b • I) (-b • 1 + a • I) - B (-b • 1 + a • I) (a • 1 + b • I) =
      (a * a + b * b) * (B 1 I - B I 1) := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [← normSq_eq_norm_sq, normSq_apply, ← h3, ← h1, ← h2]

/-- **Stokes' theorem** for the unit disc. -/
theorem setIntegral_ball_fderiv_sub_eq {η : ℂ → ℂ →L[ℝ] ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hη : ContDiffOn ℝ ∞ η V) (hVb : closedBall 0 1 ⊆ V) :
    ∫ z in ball 0 1, (fderiv ℝ η z 1 I - fderiv ℝ η z I 1) =
      ∫ t in (-Real.pi)..Real.pi, η (exp (t * I)) (exp (t * I) * I) := by
  have hd (z) (hz : z ∈ V) : HasFDerivAt η (fderiv ℝ η z) z :=
    ((hη.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hc : ContinuousOn (fun z => fderiv ℝ η z 1 I - fderiv ℝ η z I 1) V := by
    have := hη.continuousOn_fderiv_of_isOpen hV (by simp)
    fun_prop
  set f : ℝ × ℝ → ℝ := fun x => η (x.1 * exp (x.2 * I)) (x.1 * exp (x.2 * I) * I) with hf
  set g : ℝ × ℝ → ℝ := fun x => -η (x.1 * exp (x.2 * I)) (exp (x.2 * I)) with hg
  have hf' (x : ℝ × ℝ) (hx : x.1 * exp (x.2 * I) ∈ V) :=
    ((hd _ hx).comp x (hasFDerivAt_mul_exp x)).clm_apply ((hasFDerivAt_mul_exp x).mul_const I)
  have hg' (x : ℝ × ℝ) (hx : x.1 * exp (x.2 * I) ∈ V) :=
    (((hd _ hx).comp x (hasFDerivAt_mul_exp x)).clm_apply (hasFDerivAt_exp x)).neg
  have hfg (x : ℝ × ℝ) (hx : x.1 * exp (x.2 * I) ∈ V) :
      fderiv ℝ f x (1, 0) + fderiv ℝ g x (0, 1) = x.1 * (fderiv ℝ η (x.1 * exp (x.2 * I)) 1 I -
        fderiv ℝ η (x.1 * exp (x.2 * I)) I 1) := by
    rw [show fderiv ℝ f x = _ from (hf' x hx).fderiv, show fderiv ℝ g x = _ from (hg' x hx).fderiv]
    have h1 : (x.1 : ℂ) * exp (x.2 * I) * I = x.1 • (exp (x.2 * I) * I) := by
      rw [mul_assoc, real_smul]
    have h2 := apply_mul_I_sub (fderiv ℝ η (x.1 * exp (x.2 * I))) (exp (x.2 * I))
    rw [norm_exp_ofReal_mul_I, one_pow, one_mul] at h2
    simp [-real_smul, h1, mul_comm I, ← h2]
    ring
  have hP (x : ℝ × ℝ) (hx : x ∈ Set.uIcc 0 1 ×ˢ Set.uIcc (-Real.pi) Real.pi) :
      x.1 * exp (x.2 * I) ∈ V := by
    have h1 := hx.1
    rw [uIcc_of_le zero_le_one] at h1
    refine hVb (mem_closedBall_zero_iff.2 ?_)
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg h1.1]
    exact h1.2
  have hdiv := integral2_divergence_prod_of_hasFDerivAt_off_countable f g (fderiv ℝ f) (fderiv ℝ g)
    0 (-Real.pi) 1 Real.pi ∅ countable_empty
    (fun x hx => (hf' x (hP x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hg' x (hP x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hf' x (hP x (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      hx.1))).differentiableAt.hasFDerivAt)
    (fun x hx => (hg' x (hP x (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      hx.1))).differentiableAt.hasFDerivAt) ?_
  · have h1 (x : ℝ) : g (x, Real.pi) = g (x, -Real.pi) := by
      simp [hg, exp_neg]
    have h2 (y : ℝ) : f (0, y) = 0 := by simp [hf]
    have h3 (y : ℝ) : f (1, y) = η (exp (y * I)) (exp (y * I) * I) := by simp [hf]
    simp only [h1, h2, h3, sub_self, zero_add, intervalIntegral.integral_zero, sub_zero] at hdiv
    rw [← hdiv, setIntegral_ball_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    · refine intervalIntegral.integral_congr fun x hx => ?_
      simp only [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      simp only [hfg (x, y) (hP _ ⟨hx, hy⟩), circleMap, zero_add, smul_eq_mul]
    · exact ((hc.mono hVb).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
  · refine ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc) ?_
    refine ContinuousOn.congr ?_ fun x hx => hfg x (hP x hx)
    exact continuousOn_fst.mul (hc.comp (by fun_prop) hP)

/-- A function without zeros is the exponential of the integral of its logarithmic derivative. -/
theorem eq_mul_exp_integral {W : ℝ → ℂ} (hW : ContDiff ℝ 1 W) (h0 : ∀ t, W t ≠ 0) (a b : ℝ) :
    W b = W a * exp (∫ t in a..b, deriv W t / W t) := by
  have h1 : Continuous fun t => deriv W t / W t :=
    (hW.continuous_deriv le_rfl).div hW.continuous h0
  have h2 (t : ℝ) : HasDerivAt (fun t => W t * exp (-∫ s in a..t, deriv W s / W s)) 0 t := by
    refine ((hW.differentiable one_ne_zero t).hasDerivAt.mul
      (h1.integral_hasStrictDerivAt a t).hasDerivAt.fun_neg.cexp).congr_deriv ?_
    have := h0 t
    field_simp
    ring
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
    (fun t => (h2 t).deriv) b a
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at h3
  rw [← h3, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- Continuous logarithms are integrals of logarithmic derivatives. -/
theorem sub_eq_integral_deriv_div {W ψ : ℝ → ℂ} (hW : ContDiff ℝ 1 W) (hψ : Continuous ψ)
    (h : ∀ t, W t = exp (ψ t)) (a b : ℝ) : ψ b - ψ a = ∫ t in a..b, deriv W t / W t := by
  have h0 (t : ℝ) : W t ≠ 0 := h t ▸ exp_ne_zero _
  have h1 : Continuous fun t => deriv W t / W t :=
    (hW.continuous_deriv le_rfl).div hW.continuous h0
  have h4 : ψ = fun t => ψ a + ∫ s in a..t, deriv W s / W s :=
    eq_of_forall_exp_eq_exp (x₀ := a) hψ (continuous_const.add (continuous_iff_continuousAt.2
      fun t => (h1.integral_hasStrictDerivAt a t).hasDerivAt.continuousAt))
      (fun t => by rw [exp_add, ← h t, ← h a, ← eq_mul_exp_integral hW h0]) (by simp)
  rw [sub_eq_iff_eq_add']
  exact congrFun h4 b

/-- The logarithmic derivative in terms of a covariant derivative. -/
private theorem div_im_eq {c : ℂ} (h : c ≠ 0) (u : ℂ) (a : ℝ) :
    (u / c).im = 1 / ‖c‖ ^ 2 * (conj c * (u + I * a * c)).im - a := by
  have h1 : ‖c‖ ^ 2 ≠ 0 := by positivity
  rw [div_im, normSq_eq_norm_sq, eq_sub_iff_add_eq, ← mul_right_inj' h1]
  field_simp
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- **Winding numbers** of a section are the integrals of its form over discs. -/
theorem sub_eq_integral_windingForm {U : Set (ℂ × ℂ)} (hU : IsOpen U) {w : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U) {D : ℂ → ℂ × ℂ}
    (hD : ContDiff ℝ ∞ D) (hDU : MapsTo D (closedBall 0 1) U) {ψ : ℝ → ℂ} (hψ : Continuous ψ)
    (h : ∀ θ : ℝ, 3 / 4 ≤ ‖w (D (exp (θ * I)))‖ ^ 2 ∧ w (D (exp (θ * I))) = exp (ψ θ)) :
    ψ (2 * Real.pi) - ψ 0 = 2 * Real.pi * I *
      ∫ z in ball 0 1, windingForm w A (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] := by
  have hβ := contDiffOn_sectionForm hU hw hA
  have hD' : ContDiff ℝ ∞ (fderiv ℝ D) := hD.fderiv_right (by simp)
  have hV : IsOpen (D ⁻¹' U) := hU.preimage hD.continuous
  have hη : ContDiffOn ℝ ∞ (fun z => (sectionForm w A (D z)).comp (fderiv ℝ D z)) (D ⁻¹' U) :=
    (hβ.comp hD.contDiffOn fun _ h => h).clm_comp hD'.contDiffOn
  have h1 (z : ℂ) (hz : z ∈ D ⁻¹' U) :
      fderiv ℝ (fun z => (sectionForm w A (D z)).comp (fderiv ℝ D z)) z 1 I -
        fderiv ℝ (fun z => (sectionForm w A (D z)).comp (fderiv ℝ D z)) z I 1 =
      2 * Real.pi * windingForm w A (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] := by
    have h2 := (hβ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have h3 := (h2.hasFDerivAt.comp z (hD.differentiable (by simp) z).hasFDerivAt).clm_comp
      (hD'.differentiable (by simp) z).hasFDerivAt
    have h4 : fderiv ℝ (fderiv ℝ D) z 1 I = fderiv ℝ (fderiv ℝ D) z I 1 :=
      ((hD.contDiffAt.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
        (by simp)).eq 1 I
    rw [windingForm_apply h2, show fderiv ℝ (fun z => (sectionForm w A (D z)).comp
      (fderiv ℝ D z)) z = _ from h3.fderiv]
    simp [h4]
  have h2 := setIntegral_ball_fderiv_sub_eq hV hη hDU
  rw [setIntegral_congr_fun measurableSet_ball fun z hz => h1 z (hDU (ball_subset_closedBall hz)),
    integral_const_mul] at h2
  have he (t : ℝ) : D (exp (t * I)) ∈ U :=
    hDU (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)
  have he' (t : ℝ) : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (t * I) * I) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).cexp.comp_ofReal
  set W : ℝ → ℂ := fun θ => w (D (exp (θ * I))) with hWdef
  have hW : ContDiff ℝ ∞ W := contDiff_iff_contDiffAt.2 fun t =>
    (hw.contDiffAt (hU.mem_nhds (he t))).comp t
      (hD.comp (ofRealCLM.contDiff.mul contDiff_const).cexp).contDiffAt
  have hW0 (t : ℝ) : W t ≠ 0 := (h t).2.trans_ne (exp_ne_zero _)
  have h3 (t : ℝ) : (deriv W t / W t).im =
      (sectionForm w A (D (exp (t * I)))).comp (fderiv ℝ D (exp (t * I))) (exp (t * I) * I) := by
    have h4 : HasDerivAt W _ t :=
      ((hw.contDiffAt (hU.mem_nhds (he t))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t ((hD.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (he' t))
    have h5 := (h t).1
    rw [h4.deriv, ContinuousLinearMap.comp_apply, sectionForm_apply, cutInverse,
      Real.smoothTransition.one_of_one_le (by linarith), covariantDeriv]
    exact div_im_eq (hW0 t) _ _
  have h4 := sub_eq_integral_deriv_div (hW.of_le (by simp)) hψ (fun t => (h t).2) 0 (2 * Real.pi)
  have h5 : Continuous fun t => deriv W t / W t :=
    ((hW.of_le (by simp)).continuous_deriv (n := 1) le_rfl).div hW.continuous hW0
  have h6 : (ψ (2 * Real.pi) - ψ 0).im = 2 * Real.pi *
      ∫ z in ball 0 1, windingForm w A (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] := by
    have h7 := imCLM.intervalIntegral_comp_comm
      (h5.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    rw [h4, h2, ← imCLM_apply, ← h7]
    simp only [imCLM_apply, h3]
    have h8 : Function.Periodic (fun t : ℝ => (sectionForm w A (D (exp (t * I)))).comp
        (fderiv ℝ D (exp (t * I))) (exp (t * I) * I)) (2 * Real.pi) := fun t => by
      simp [add_mul, exp_periodic _]
    have h9 := h8.intervalIntegral_add_eq 0 (-Real.pi)
    rwa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h9
  have h7 : (ψ (2 * Real.pi)).re = (ψ 0).re := by
    refine Real.exp_injective ?_
    rw [← norm_exp, ← norm_exp, ← (h _).2, ← (h _).2]
    simp
  refine Complex.ext ?_ (h6.trans ?_)
  · simp [h7]
  · simp

/-- The phase of a section along the boundary of a disc, if the section is long there. -/
theorem exists_exp_eq_integral_windingForm {U : Set (ℂ × ℂ)} (hU : IsOpen U) {w : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U) {D : ℂ → ℂ × ℂ}
    (hD : ContDiff ℝ ∞ D) (hDU : MapsTo D (closedBall 0 1) U)
    (h : ∀ z : ℂ, ‖z‖ = 1 → 3 / 4 ≤ ‖w (D z)‖ ^ 2) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧ (∀ θ : ℝ, w (D (exp (θ * I))) = exp (ψ θ)) ∧
      ψ (2 * Real.pi) - ψ 0 = 2 * Real.pi * I *
        ∫ z in ball 0 1, windingForm w A (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] := by
  set W : ℝ → ℂ := fun θ => w (D (exp (θ * I)))
  have hW : ContDiff ℝ 1 W := contDiff_iff_contDiffAt.2 fun t =>
    ((hw.of_le (by simp)).contDiffAt (hU.mem_nhds (hDU (mem_closedBall_zero_iff.2
      (norm_exp_ofReal_mul_I t).le)))).comp t ((hD.of_le (by simp)).comp
        (ofRealCLM.contDiff.mul contDiff_const).cexp).contDiffAt
  have h0 (t : ℝ) : 3 / 4 ≤ ‖W t‖ ^ 2 := h _ (norm_exp_ofReal_mul_I t)
  have hW0 (t : ℝ) : W t ≠ 0 := fun h1 => by
    have := h0 t
    norm_num [h1] at this
  have h1 : Continuous fun t => deriv W t / W t :=
    (hW.continuous_deriv le_rfl).div hW.continuous hW0
  set ψ : ℝ → ℂ := fun t => log (W 0) + ∫ s in (0 : ℝ)..t, deriv W s / W s
  have hψ : Continuous ψ := continuous_const.add (continuous_iff_continuousAt.2
    fun t => (h1.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
  have hψW (t : ℝ) : W t = exp (ψ t) := by
    rw [exp_add, exp_log (hW0 0), ← eq_mul_exp_integral hW hW0]
  exact ⟨ψ, hψ, hψW, sub_eq_integral_windingForm hU hw hA hD hDU hψ fun t => ⟨h0 t, hψW t⟩⟩

/-- The integral of the two-form of the zeros over a disc is an integer if the section is long on
the boundary. -/
theorem exists_int_eq_integral_windingForm {U : Set (ℂ × ℂ)} (hU : IsOpen U) {w : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U) {D : ℂ → ℂ × ℂ}
    (hD : ContDiff ℝ ∞ D) (hDU : MapsTo D (closedBall 0 1) U)
    (h : ∀ z : ℂ, ‖z‖ = 1 → 3 / 4 ≤ ‖w (D z)‖ ^ 2) :
    ∃ m : ℤ, ∫ z in ball 0 1, windingForm w A (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m := by
  obtain ⟨ψ, -, hψ, h1⟩ := exists_exp_eq_integral_windingForm hU hw hA hD hDU h
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (show exp (ψ (2 * Real.pi)) = exp (ψ 0) by
    rw [← hψ, ← hψ]
    simp)
  refine ⟨m, ?_⟩
  rw [hm, add_sub_cancel_left, mul_comm] at h1
  exact_mod_cast (mul_left_cancel₀ two_pi_I_ne_zero h1).symm

end EmbeddedContact
