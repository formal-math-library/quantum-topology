/-
Nearly holomorphic functions on cylinders which turn with the fibres.
-/
import Canon.Lemmas.Analysis.HalfCylinder.MeanSquare
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# Nearly holomorphic functions on half-cylinders

A function `f` on a half-plane with `f (b + i τ) = exp (-i φ) f b` is a section of a flat line
bundle over a half-cylinder. If `exp (i φ)` is not one and `f` is bounded and holomorphic it decays
like `exp (-μ b)`, where `μ` is the smallest positive rate with `exp (i μ τ) = exp (i φ)`. If `f` is
nearly holomorphic this is true up to the error.

## Main results

* `SeibergWitten.VortexEnd.exists_norm_le_exp_add`: nearly holomorphic functions on long cylinders.
* `SeibergWitten.VortexEnd.exists_norm_le_exp_of_weight`: nearly holomorphic functions on
  half-cylinders which may grow, if no rate is possible for their growth.
* `SeibergWitten.VortexEnd.exists_norm_le_exp`: bounded functions on half-cylinders decay.
-/

open Complex Filter MeasureTheory Metric Set StableMappingClass.Moduli Topology
open scoped Real ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ x x₀ x₁ μ μ' η : ℝ} {f : ℂ → ℂ} {U : Set ℂ}

/-- **Nearly holomorphic functions** are bounded by their integral. -/
private theorem exists_norm_le_setIntegral {r : ℝ} (hr : 0 < r) : ∃ C, 0 ≤ C ∧
    ∀ {f : ℂ → ℂ} {η : ℝ}, ContDiffOn ℝ 1 f (ball 0 r) →
      (∀ w ∈ ball (0 : ℂ) r, ‖wirtingerBar f w‖ ≤ η) →
        ‖f 0‖ ≤ C * ((∫ w in closedBall 0 (r / 2), ‖f w‖) + η) := by
  let β : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hβ : ContDiff ℝ 1 fun w => (β w : ℂ) := ofRealCLM.contDiff.comp β.contDiff
  have hβc : HasCompactSupport fun w => (β w : ℂ) :=
    β.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  obtain ⟨M, hM⟩ := (continuousOn_univ.1 (continuousOn_wirtinger isOpen_univ
    hβ.contDiffOn).2).bounded_above_of_compact_support (hasCompactSupport_wirtinger hβc).2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set k : ℝ := ∫ w in closedBall (0 : ℂ) (r / 2), ‖w⁻¹‖
  have hk : IntegrableOn (fun w : ℂ => ‖w⁻¹‖) (closedBall 0 (r / 2)) :=
    (locallyIntegrable_inv.integrableOn_isCompact (isCompact_closedBall 0 _)).norm
  have hk0 : 0 ≤ k := integral_nonneg fun _ => norm_nonneg _
  have hsub : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  refine ⟨4 * M / r + k, by positivity, fun {f η} hf hη => ?_⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (mem_ball_self hr))
  have hfi : IntegrableOn (fun w => ‖f w‖) (closedBall 0 (r / 2)) :=
    ((hf.continuousOn.mono hsub).norm).integrableOn_compact (isCompact_closedBall 0 _)
  set F : ℂ → ℂ := fun w => β w * f w
  have hzero {w : ℂ} (hw : w ∉ closedBall (0 : ℂ) (r / 2)) : F =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with y hy
    have h1 : β y = 0 := β.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 hy)).le
    simp [F, h1]
  have hF : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ closedBall (0 : ℂ) (r / 2)
    · exact hβ.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds (hsub hw)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero hw)
  have hFc : HasCompactSupport F := HasCompactSupport.intro (isCompact_closedBall 0 (r / 2))
    fun w hw => (hzero hw).self_of_nhds
  have h1 := congrArg norm (integral_wirtingerBar_div hF hFc)
  have h0 : F 0 = f 0 := by
    have h1 : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self (by positivity))
    simp [F, h1]
  have h2 (w : ℂ) : ‖wirtingerBar F w / w‖ ≤ (closedBall 0 (r / 2)).indicator
      (fun w => 4 * M / r * ‖f w‖ + η * ‖w⁻¹‖) w := by
    by_cases hw : w ∈ closedBall (0 : ℂ) (r / 2)
    · have h3 := (wirtinger_mul (hβ.differentiable one_ne_zero w) ((hf.differentiableOn
        one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hsub hw)))).2
      rw [indicator_of_mem hw, show wirtingerBar F w = _ from h3, add_div]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hw' : w ∈ ball (0 : ℂ) (r / 4)
        · have h4 : (fun w => (β w : ℂ)) =ᶠ[𝓝 w] fun _ => 1 := by
            filter_upwards [isOpen_ball.mem_nhds hw'] with y hy
            rw [β.one_of_mem_closedBall (ball_subset_closedBall hy), ofReal_one]
          rw [(wirtinger_congr h4).2]
          simp only [wirtingerBar, fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero, add_zero,
            zero_div, zero_mul, norm_zero]
          positivity
        · have h4 : r / 4 ≤ ‖w‖ := by simpa using hw'
          rw [norm_div, norm_mul, div_le_iff₀ ((div_pos hr four_pos).trans_le h4)]
          calc _ ≤ M * ‖f w‖ := mul_le_mul_of_nonneg_right (hM w) (norm_nonneg _)
            _ = 4 * M / r * ‖f w‖ * (r / 4) := by field_simp
            _ ≤ _ := by gcongr
      · rw [div_eq_mul_inv, norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Complex.norm_real, Real.norm_of_nonneg β.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans (hη w (hsub hw))
    · rw [indicator_of_notMem hw, (wirtinger_congr (hzero hw)).2]
      simp [wirtingerBar]
  have h3 : ‖∫ w, wirtingerBar F w / w‖ ≤
      4 * M / r * (∫ w in closedBall 0 (r / 2), ‖f w‖) + η * k := by
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2
      ((hfi.const_mul _).add (hk.const_mul _))) (ae_of_all _ h2)).trans_eq ?_
    rw [integral_indicator measurableSet_closedBall,
      integral_add' (hfi.const_mul _) (hk.const_mul _), integral_const_mul, integral_const_mul]
  rw [h0, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg] at h1
  have h4 : ‖f 0‖ ≤ π * ‖f 0‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])
  have h5 : 0 ≤ ∫ w in closedBall 0 (r / 2), ‖f w‖ := integral_nonneg fun _ => norm_nonneg _
  have h6 : 0 ≤ 4 * M / r := by positivity
  nlinarith [mul_nonneg h6 hη0, mul_nonneg hk0 h5]

/-- Integrals over rectangles. -/
private theorem setIntegral_reProdIm {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g : ℂ → ℝ}
    (hg : ContinuousOn g (Icc a b ×ℂ Icc c d)) : ∫ z in Icc a b ×ℂ Icc c d, g z =
      ∫ x in a..b, ∫ y in c..d, g (x + y * I) := by
  have h1 := (volume_preserving_equiv_real_prod.symm _).setIntegral_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding g (Icc a b ×ℂ Icc c d)
  have h2 : measurableEquivRealProd.symm ⁻¹' (Icc a b ×ℂ Icc c d) = Icc a b ×ˢ Icc c d := rfl
  rw [← h1, h2, Measure.volume_eq_prod, setIntegral_prod, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
    simp only [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
  · refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (hg.comp ?_ fun p hp => hp)
    exact equivRealProdCLM.symm.continuous.continuousOn

/-- **The mean** of nearly holomorphic functions on cylinders which turn. -/
private theorem integral_norm_le {A B : ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hxU : ∀ b : ℂ, x₀ ≤ b.re → b.re ≤ x₁ → b ∈ U)
    (hper : ∀ b : ℂ, x₀ ≤ b.re → b.re ≤ x₁ → f (b + τ * I) = exp (-(φ * I)) * f b)
    (hτ : 0 < τ) (hμ : 0 < μ) (hμ' : 0 < μ')
    (h : ∀ ν : ℝ, exp (ν * τ * I) = exp (φ * I) → μ ≤ ν ∨ ν ≤ -μ') (hx : x₀ ≤ x) (hx' : x ≤ x₁)
    (hη : ∀ b : ℂ, x₀ ≤ b.re → b.re ≤ x₁ → ‖wirtingerBar f b‖ ≤ η)
    (hA : ∀ y : ℝ, ‖f (x₀ + y * I)‖ ≤ A) (hB : ∀ y : ℝ, ‖f (x₁ + y * I)‖ ≤ B) :
    ∫ y in (0 : ℝ)..τ, ‖f (x + y * I)‖ ≤ τ * (2 * (Real.exp (-(μ * (x - x₀))) * A) +
      2 * (Real.exp (-(μ' * (x₁ - x))) * B) + 4 * ((μ⁻¹ + μ'⁻¹) * η)) := by
  have hc {x : ℝ} (hx : x₀ ≤ x) (hx' : x ≤ x₁) : Continuous fun y : ℝ => ‖f (x + y * I)‖ :=
    (hf.continuousOn.comp_continuous (by fun_prop) fun y => hxU _ (by simpa) (by simpa)).norm
  have hsq {x D : ℝ} (hx : x₀ ≤ x) (hx' : x ≤ x₁) (hD : ∀ y : ℝ, ‖f (x + y * I)‖ ≤ D) :
      ∫ y in (0 : ℝ)..τ, ‖f (x + y * I)‖ ^ 2 ≤ τ * D ^ 2 := by
    refine (intervalIntegral.integral_mono_on hτ.le (((hc hx hx').pow 2).intervalIntegrable _ _)
      intervalIntegrable_const fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hD y) 2).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h1 := integral_norm_sq_le hU hf hxU hper hτ hμ hμ' h hx hx' hη
  have h2 := mul_le_mul_of_nonneg_left (hsq le_rfl (hx.trans hx') hA)
    (sq_nonneg (Real.exp (-(μ * (x - x₀)))))
  have h3 := mul_le_mul_of_nonneg_left (hsq (hx.trans hx') le_rfl hB)
    (sq_nonneg (Real.exp (-(μ' * (x₁ - x)))))
  have hi {k : ℝ → ℝ} (hk : Continuous k) : Integrable k (volume.restrict (Ioc 0 τ)) :=
    (hk.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h4 := DiracSystem.sq_integral_mul_le (ν := volume.restrict (Ioc 0 τ)) (fun _ => zero_le_one)
    (hi continuous_const) (hi (continuous_const.mul (hc hx hx')))
      (hi (continuous_const.mul ((hc hx hx').pow 2)))
  simp only [← intervalIntegral.integral_of_le hτ.le, one_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one] at h4
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη x₀ (by simp) (by simpa using hx.trans hx'))
  refine le_of_sq_le_sq (h4.trans ((mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left
    (add_le_add (b := 2 * (Real.exp (-(μ * (x - x₀))) ^ 2 * (τ * A ^ 2))) (by linarith)
      (d := 2 * (Real.exp (-(μ' * (x₁ - x))) ^ 2 * (τ * B ^ 2))) (by linarith)) _))
        hτ.le).trans ?_)) (by positivity)
  have h5 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      2 * a ^ 2 + 2 * b ^ 2 + 8 * (c ^ 2 + d ^ 2) ≤ (2 * a + 2 * b + 4 * (c + d)) ^ 2 := by
    have h6 : 0 ≤ 2 * a ^ 2 + 2 * b ^ 2 + 8 * c ^ 2 + 8 * d ^ 2 + 8 * a * b + 16 * a * (c + d) +
      16 * b * (c + d) + 32 * c * d := by positivity
    linarith
  have h6 := mul_le_mul_of_nonneg_left (h5 (Real.exp (-(μ * (x - x₀))) * A)
    (Real.exp (-(μ' * (x₁ - x))) * B) (μ⁻¹ * η) (μ'⁻¹ * η) (by positivity) (by positivity)
      (by positivity) (by positivity)) (sq_nonneg τ)
  linarith

/-- **Nearly holomorphic functions on cylinders** which turn are as small as at the ends. -/
theorem exists_norm_le_exp_add (hτ : 0 < τ) (hμ : 0 < μ) (hμ' : 0 < μ')
    (h : ∀ ν : ℝ, exp (ν * τ * I) = exp (φ * I) → μ ≤ ν ∨ ν ≤ -μ') : ∃ C, 0 ≤ C ∧
    ∀ {x₀ x₁ A B η : ℝ} {f : ℂ → ℂ}, ContDiffOn ℝ 1 f {b | x₀ < b.re ∧ b.re < x₁} →
      (∀ b : ℂ, x₀ < b.re → b.re < x₁ → f (b + τ * I) = exp (-(φ * I)) * f b) →
      (∀ b : ℂ, x₀ < b.re → b.re < x₁ → ‖wirtingerBar f b‖ ≤ η) →
      (∀ b : ℂ, x₀ < b.re → b.re < x₁ → b.re < x₀ + 1 → ‖f b‖ ≤ A) →
      (∀ b : ℂ, x₀ < b.re → b.re < x₁ → x₁ < b.re + 1 → ‖f b‖ ≤ B) →
        ∀ b : ℂ, x₀ < b.re → b.re < x₁ → ‖f b‖ ≤ C * (A * Real.exp (-(μ * (b.re - x₀))) +
          B * Real.exp (-(μ' * (x₁ - b.re))) + η) := by
  obtain ⟨C, hC, hC'⟩ := exists_norm_le_setIntegral (r := min τ (1 / 2)) (by positivity)
  refine ⟨Real.exp μ + Real.exp μ' + C * (τ * (2 * Real.exp μ + 2 * Real.exp μ' +
    4 * (μ⁻¹ + μ'⁻¹)) + 1), by positivity, fun {x₀ x₁ A B η f} hf hper hη hA hB b hb hb' => ?_⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη b hb hb')
  have hA0 : 0 ≤ A := by
    obtain ⟨x, hx, hx'⟩ := exists_between (lt_min (hb.trans hb') (lt_add_one x₀))
    exact (norm_nonneg _).trans (hA x hx (hx'.trans_le (min_le_left _ _))
      (hx'.trans_le (min_le_right _ _)))
  have hB0 : 0 ≤ B := by
    obtain ⟨x, hx, hx'⟩ := exists_between (max_lt (hb.trans hb') (sub_one_lt x₁))
    exact (norm_nonneg _).trans (hB x ((le_max_left _ _).trans_lt hx) hx'
      (sub_lt_iff_lt_add.1 ((le_max_right _ _).trans_lt hx)))
  have hexp {m t : ℝ} (hm : 0 < m) (ht : t ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
      D ≤ Real.exp m * (D * Real.exp (-(m * t))) := by
    rw [mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right hD (Real.one_le_exp (by nlinarith))
  by_cases hb0 : b.re < x₀ + 1
  · refine (hA b hb hb' hb0).trans ((hexp hμ (sub_left_le_of_le_add hb0.le) hA0).trans
      (mul_le_mul ?_ ?_ (by positivity) (by positivity)))
    · rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
  by_cases hb1 : x₁ < b.re + 1
  · refine (hB b hb hb' hb1).trans ((hexp hμ' (sub_left_le_of_le_add hb1.le) hB0).trans
      (mul_le_mul ?_ ?_ (by positivity) (by positivity)))
    · rw [add_right_comm]
      exact le_add_of_nonneg_left (by positivity)
    · rw [add_right_comm]
      exact le_add_of_nonneg_left (by positivity)
  rw [not_lt] at hb0 hb1
  have hU : IsOpen {b : ℂ | x₀ < b.re ∧ b.re < x₁} := by
    simp only [ofPred_and]
    exact (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)
  have htr (g : ℂ → ℂ) (c z : ℂ) :
      wirtingerBar (fun w => g (w + c)) z = wirtingerBar g (z + c) := by
    simp only [wirtingerBar, fderiv_comp_add_right]
  have hball {w : ℂ} (hw : w ∈ ball 0 (min τ (1 / 2))) : x₀ < (w + b).re ∧ (w + b).re < x₁ := by
    have h1 := abs_lt.1 ((abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw))
    have h2 := min_le_right τ (1 / 2)
    rw [add_re]
    constructor <;> linarith
  have h1 := hC' (f := fun w => f (w + b)) (η := η)
    (hf.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw => hball hw) fun w hw => by
      rw [htr]
      exact hη _ (hball hw).1 (hball hw).2
  set c : ℂ := (b.im - τ / 2) * I with hc
  have h2 {x : ℝ} (hx : -(1 / 4) ≤ x) (hx' : x ≤ 1 / 4) :
      ∫ y in -(τ / 2)..τ / 2, ‖f (x + y * I + b)‖ ≤
        τ * (2 * Real.exp μ + 2 * Real.exp μ' + 4 * (μ⁻¹ + μ'⁻¹)) *
          (A * Real.exp (-(μ * (b.re - x₀))) + B * Real.exp (-(μ' * (x₁ - b.re))) + η) := by
    have h3 := intervalIntegral.integral_comp_sub_right (fun y : ℝ => ‖f (x + y * I + b)‖) (τ / 2)
      (a := 0) (b := τ)
    have h4 (y : ℝ) : (x + (y - τ / 2 : ℝ) * I + b : ℂ) = (b.re + x : ℝ) + y * I + c := by
      apply Complex.ext <;> simp [hc] <;> ring
    rw [zero_sub, sub_half] at h3
    simp only [h4] at h3
    rw [← h3]
    have hre (w : ℂ) : (w + c).re = w.re := by simp [hc]
    have h5 {w : ℂ} (hw : x₀ + 1 / 4 ≤ w.re) (hw' : w.re ≤ x₁ - 1 / 4) :
        x₀ < (w + c).re ∧ (w + c).re < x₁ := by
      rw [hre]
      constructor <;> linarith
    have h6 (t y : ℝ) : (t + y * I : ℂ).re = t := by simp
    refine (integral_norm_le (f := fun w => f (w + c)) (x₀ := x₀ + 1 / 4) (x₁ := x₁ - 1 / 4)
      (A := A) (B := B) (η := η) (hU.preimage (continuous_id.add continuous_const))
      (hf.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw => hw)
      (fun w hw hw' => h5 hw hw') (fun w hw hw' => by
        rw [add_right_comm]
        exact hper _ (h5 hw hw').1 (h5 hw hw').2) hτ hμ hμ' h (x := b.re + x) (by linarith)
      (by linarith) (fun w hw hw' => by
        rw [htr]
        exact hη _ (h5 hw hw').1 (h5 hw hw').2)
      (fun y => hA _ ?_ ?_ ?_) fun y => hB _ ?_ ?_ ?_).trans ?_
    iterate 6 rw [hre, h6]; linarith
    have h7 {m s t : ℝ} (hm : 0 < m) (ht : t ≤ s + 1) : Real.exp (-(m * s)) ≤
        Real.exp m * Real.exp (-(m * t)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h8 := mul_le_mul_of_nonneg_right (h7 hμ (s := b.re + x - (x₀ + 1 / 4)) (t := b.re - x₀)
      (by linarith)) hA0
    have h9 := mul_le_mul_of_nonneg_right (h7 hμ' (s := x₁ - 1 / 4 - (b.re + x)) (t := x₁ - b.re)
      (by linarith)) hB0
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hτ.le
    have h10 : 0 ≤ 2 * Real.exp μ * (B * Real.exp (-(μ' * (x₁ - b.re))) + η) +
      2 * Real.exp μ' * (A * Real.exp (-(μ * (b.re - x₀))) + η) + 4 * (μ⁻¹ + μ'⁻¹) *
        (A * Real.exp (-(μ * (b.re - x₀))) + B * Real.exp (-(μ' * (x₁ - b.re)))) := by positivity
    linarith
  set S : ℝ := A * Real.exp (-(μ * (b.re - x₀))) + B * Real.exp (-(μ' * (x₁ - b.re))) + η
  have h3 : ContinuousOn (fun w => ‖f (w + b)‖)
      (Icc (-(1 / 4)) (1 / 4) ×ℂ Icc (-(τ / 2)) (τ / 2)) :=
    (hf.continuousOn.comp (by fun_prop) fun w hw => by
      have h3 := hw.1
      rw [mem_preimage, mem_Icc] at h3
      constructor <;> rw [add_re] <;> linarith).norm
  have h4 : closedBall (0 : ℂ) (min τ (1 / 2) / 2) ⊆
      Icc (-(1 / 4)) (1 / 4) ×ℂ Icc (-(τ / 2)) (τ / 2) := fun w hw => by
    have h5 := mem_closedBall_zero_iff.1 hw
    have h6 := min_le_left τ (1 / 2)
    have h7 := min_le_right τ (1 / 2)
    exact ⟨abs_le.1 ((abs_re_le_norm w).trans (by linarith)),
      abs_le.1 ((abs_im_le_norm w).trans (by linarith))⟩
  have h5 := setIntegral_mono_set (μ := volume) (h3.integrableOn_compact
    (isCompact_Icc.reProdIm isCompact_Icc)) (ae_of_all _ fun _ => norm_nonneg _) h4.eventuallyLE
  rw [setIntegral_reProdIm (by norm_num) (by linarith) h3] at h5
  have h6 := (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => ∫ y in -(τ / 2)..τ / 2, ‖f (x + y * I + b)‖) (a := -(1 / 4)) (b := 1 / 4)
    fun x hx => by
      rw [uIoc_of_le (by norm_num)] at hx
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ => norm_nonneg _)]
      exact h2 hx.1.le hx.2)
  rw [zero_add] at h1
  have h7 : |(1 / 4 - -(1 / 4) : ℝ)| ≤ 1 := by norm_num [abs_le]
  have hS : 0 ≤ S := by positivity
  have hS' : η ≤ S := le_add_of_nonneg_left (by positivity)
  have h8 := h5.trans (h6.trans (mul_le_of_le_one_right (by positivity) h7))
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h8 hS') hC).trans ?_)
  have h9 : 0 ≤ (Real.exp μ + Real.exp μ') * S := by positivity
  linarith

/-- **Nearly holomorphic functions on half-cylinders** that turn decay up to their error, if no rate
is possible between their growth and `μ`. -/
theorem exists_norm_le_exp_of_weight {τ φ w μ μ' : ℝ} (hτ : 0 < τ) (hw : 0 ≤ w) (hμ : 0 < μ)
    (hμ' : 0 < μ') (h : ∀ ν : ℝ, exp (ν * τ * I) = exp (φ * I) → μ ≤ ν ∨ ν ≤ -(w + μ')) :
    ∃ C, 0 ≤ C ∧ ∀ {S δ η : ℝ} {f : ℂ → ℂ}, ContDiffOn ℝ 1 f {b | S < b.re} →
      (∀ b : ℂ, S < b.re → f (b + τ * I) = exp (-(φ * I)) * f b) →
      (∀ b : ℂ, S < b.re → ‖wirtingerBar f b‖ ≤ η * Real.exp (w * b.re)) →
      (∃ B, ∀ b : ℂ, S < b.re → ‖f b‖ ≤ B * Real.exp (w * b.re)) →
      (∀ b : ℂ, S < b.re → b.re < S + 1 → ‖f b‖ ≤ δ) → ∀ b : ℂ, S < b.re →
        ‖f b‖ ≤ C * (δ * Real.exp (-(μ * (b.re - S))) + η * Real.exp (w * b.re)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_exp_add (τ := τ) (φ := φ + w * τ) (μ := w + μ) hτ
    (by positivity) hμ' fun ν hν => by
      have h1 := h (ν - w) (by
        have h2 : ((ν - w : ℝ) * τ * I : ℂ) = ν * τ * I - w * τ * I := by push_cast; ring
        rw [h2, exp_sub, hν, ← exp_sub]
        congr 1
        push_cast
        ring)
      rcases h1 with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  refine ⟨C, hC0, fun {S δ η f} hf hper hη ⟨B, hB⟩ hδ b hb => ?_⟩
  have hU : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have hn (b : ℂ) : ‖exp (-(w * b))‖ = Real.exp (-(w * b.re)) := by simp [norm_exp]
  have he : Differentiable ℂ fun b : ℂ => exp (-(w * b)) := by fun_prop
  have hcancel (x a : ℝ) : Real.exp (-(w * x)) * (a * Real.exp (w * x)) = a := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h1 {x : ℝ} (hx : b.re < x) : ‖exp (-(w * b)) * f b‖ ≤
      C * (Real.exp (-(w * S)) * δ * Real.exp (-((w + μ) * (b.re - S))) +
        B * Real.exp (-(μ' * (x - b.re))) + η) := by
    refine hC (f := fun b => exp (-(w * b)) * f b) (((he.contDiff.restrict_scalars ℝ).contDiffOn.mul
      hf).mono fun b hb => hb.1) (fun b hb _ => ?_) (fun b hb _ => ?_) (fun b hb _ hb' => ?_)
        (fun b hb _ _ => ?_) b hb hx
    · rw [hper b hb, ← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    · rw [(wirtinger_mul (he.restrictScalars ℝ b) ((hf.differentiableOn
        one_ne_zero).differentiableAt (hU.mem_nhds hb))).2,
        (wirtinger_of_differentiableAt he.differentiableAt).2, zero_mul, zero_add, norm_mul, hn]
      exact (mul_le_mul_of_nonneg_left (hη b hb) (Real.exp_pos _).le).trans_eq (hcancel _ _)
    · rw [norm_mul, hn]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (hδ b hb hb') (norm_nonneg _) (Real.exp_pos _).le
      exact neg_le_neg (mul_le_mul_of_nonneg_left (le_of_lt hb) hw)
    · rw [norm_mul, hn]
      exact (mul_le_mul_of_nonneg_left (hB b hb) (Real.exp_pos _).le).trans_eq (hcancel _ _)
  have h2 : Tendsto (fun x => C * (Real.exp (-(w * S)) * δ * Real.exp (-((w + μ) * (b.re - S))) +
      B * Real.exp (-(μ' * (x - b.re))) + η)) atTop
        (𝓝 (C * (Real.exp (-(w * S)) * δ * Real.exp (-((w + μ) * (b.re - S))) + B * 0 + η))) :=
    (((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right _ _
      tendsto_id).const_mul_atTop hμ')).const_mul B).const_add _ |>.add_const η).const_mul C
  have h3 := ge_of_tendsto h2 ((eventually_gt_atTop b.re).mono fun x hx => h1 hx)
  rw [norm_mul, hn, mul_zero, add_zero] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (w * b.re)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
  refine h4.trans_eq ?_
  have h5 : Real.exp (-(μ * (b.re - S))) =
      Real.exp (w * b.re) * (Real.exp (-(w * S)) * Real.exp (-((w + μ) * (b.re - S)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [h5]
  ring

/-- The possible rates of functions that turn are not small. -/
theorem norm_sub_one_div_le_abs {τ ν : ℝ} {z : ℂ} (hτ : 0 < τ) (h : exp (ν * τ * I) = z) :
    ‖z - 1‖ / τ ≤ |ν| := by
  rw [div_le_iff₀ hτ, ← h, ← ofReal_mul, mul_comm _ I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hτ]

/-- **Nearly holomorphic functions on half-cylinders** that turn once decay. -/
theorem exists_norm_le_exp {τ φ : ℝ} (hτ : 0 < τ) (hφ : exp (φ * I) ≠ 1) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ ν : ℝ, 0 < ν → exp (ν * τ * I) = exp (φ * I) → μ ≤ ν) : ∃ C, ∀ (S δ η : ℝ) (f : ℂ → ℂ),
      ContDiffOn ℝ 1 f {b | S < b.re} → (∀ b : ℂ, S < b.re → f (b + τ * I) = exp (-(φ * I)) * f b) →
      (∀ b : ℂ, S < b.re → ‖wirtingerBar f b‖ ≤ η) → (∃ B, ∀ b : ℂ, S < b.re → ‖f b‖ ≤ B) →
      (∀ b : ℂ, S < b.re → b.re < S + 1 → ‖f b‖ ≤ δ) →
        ∀ b : ℂ, S < b.re → ‖f b‖ ≤ C * (δ * Real.exp (-(μ * (b.re - S))) + η) := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_exp_of_weight (φ := φ) hτ le_rfl hμ
    (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hφ)) hτ) fun ν hν => by
      rcases lt_or_ge 0 ν with h0 | h0
      · exact Or.inl (h ν h0 hν)
      · rw [zero_add]
        exact Or.inr (le_neg_of_le_neg ((norm_sub_one_div_le_abs hτ hν).trans_eq
          (abs_of_nonpos h0)))
  refine ⟨C, fun S δ η f hf hper hη hB hδ b hb => ?_⟩
  simpa using hC hf hper (by simpa using hη) (by simpa using hB) hδ b hb

end SeibergWitten.VortexEnd
