/-
The derivative and the dilatation of the barycentric extension.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Jacobian
import Canon.Lemmas.Kleinian.Uniformisation.Basic
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The barycentric extension is a sense-preserving local diffeomorphism

The mean of the centred values is continuously differentiable in the point and the centre
together, the derivative in the centre is invertible as the second moment is inside the disc, so
the extension is `C¹` by the implicit function theorem.  Its Wirtinger derivatives are expressed
by the three moments and the four-sine lemma makes it sense preserving.

## Main definitions

* `BarycentricExtension.dilatationOf`: the dilatation of the extension.

## Main results

* `BarycentricExtension.hasStrictFDerivAt_extension`: differentiability.
* `BarycentricExtension.isDilatationOn_extension`: the Beltrami equation.
* `BarycentricExtension.continuousOn_dilatationOf`: continuity of the dilatation.
-/

open Complex Filter MeasureTheory Set Topology
open Kleinian.Uniformisation (IsDilatationOn)
open StableMappingClass.Moduli
open scoped ComplexConjugate Real

noncomputable section

namespace BarycentricExtension

variable {z w : ℂ}

/-- A combination of the coordinates of a pair and their conjugates. -/
private def combine (c₁ c₂ c₃ c₄ : ℂ) : ℂ × ℂ →L[ℝ] ℂ :=
  c₁ • ContinuousLinearMap.fst ℝ ℂ ℂ +
    c₂ • (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    c₃ • ContinuousLinearMap.snd ℝ ℂ ℂ +
    c₄ • (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private theorem combine_apply (c₁ c₂ c₃ c₄ h k : ℂ) :
    combine c₁ c₂ c₃ c₄ (h, k) = c₁ * h + c₂ * conj h + c₃ * k + c₄ * conj k := by
  simp [combine]

private theorem norm_combine_le (c₁ c₂ c₃ c₄ : ℂ) :
    ‖combine c₁ c₂ c₃ c₄‖ ≤ ‖c₁‖ + ‖c₂‖ + ‖c₃‖ + ‖c₄‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  obtain ⟨h, k⟩ := p
  rw [combine_apply]
  have hh : ‖h‖ ≤ ‖(h, k)‖ := norm_fst_le (h, k)
  have hk : ‖k‖ ≤ ‖(h, k)‖ := norm_snd_le (h, k)
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  simp only [norm_mul, norm_conj, add_mul]
  gcongr

variable (φ : ℝ ≃o ℝ)

/-- The integrand. -/
private def integrand (p : ℂ × ℂ) (x : ℝ) : ℂ :=
  (poisson p.1 x : ℂ) * centredCoord p.2 (φ x)

private def coeff₁ (p : ℂ × ℂ) (x : ℝ) : ℂ :=
  centredCoord p.2 (φ x) / (2 * I * π * ((x : ℂ) - p.1) ^ 2)

private def coeff₂ (p : ℂ × ℂ) (x : ℝ) : ℂ :=
  -(centredCoord p.2 (φ x) / (2 * I * π * ((x : ℂ) - conj p.1) ^ 2))

private def coeff₃ (p : ℂ × ℂ) (x : ℝ) : ℂ :=
  -((poisson p.1 x : ℂ) / ((φ x : ℂ) - conj p.2))

private def coeff₄ (p : ℂ × ℂ) (x : ℝ) : ℂ :=
  (poisson p.1 x : ℂ) * ((φ x : ℂ) - p.2) / ((φ x : ℂ) - conj p.2) ^ 2

private theorem poisson_eq_sub (hz : z.im ≠ 0) (x : ℝ) :
    (poisson z x : ℂ) = (((x : ℂ) - z)⁻¹ - conj (((x : ℂ) - z)⁻¹)) / (2 * I * π) := by
  have h0 := ofReal_sub_ne_zero hz x
  have h1 := ofReal_sub_conj_ne_zero hz x
  have h2 : ((z.im : ℂ)) = (z - conj z) / (2 * I) := by
    rw [sub_conj]; push_cast; field_simp
  rw [poisson, ofReal_div, ofReal_mul, normSq_eq_conj_mul_self, h2, map_inv₀, map_sub, conj_ofReal,
    inv_sub_inv h0 h1]
  field_simp
  ring

private theorem hasFDerivAt_inv_sub {x : ℂ} (h : x - z ≠ 0) :
    HasFDerivAt (fun y : ℂ => (x - y)⁻¹)
      ((1 / (x - z) ^ 2) • ContinuousLinearMap.id ℝ ℂ) z := by
  have hd : HasDerivAt (fun y : ℂ => (x - y)⁻¹) (1 / (x - z) ^ 2) z := by
    refine (((hasDerivAt_id z).const_sub x).fun_inv h).congr_deriv ?_
    simp
  exact (hd.hasFDerivAt.restrictScalars ℝ).congr_fderiv
    (ContinuousLinearMap.ext fun v => by simp [mul_comm])

private theorem hasFDerivAt_integrand {p : ℂ × ℂ} (hz : p.1.im ≠ 0) (hw : p.2.im ≠ 0) (x : ℝ) :
    HasFDerivAt (fun q => integrand φ q x)
      (combine (coeff₁ φ p x) (coeff₂ φ p x) (coeff₃ φ p x) (coeff₄ φ p x)) p := by
  have hR := (hasFDerivAt_inv_sub (ofReal_sub_ne_zero hz x)).comp p (hasFDerivAt_fst (𝕜 := ℝ))
  have hRc := ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).comp p hR
  have hS := (hasFDerivAt_inv_sub (ofReal_sub_ne_zero hw (φ x))).comp p
    (hasFDerivAt_snd (𝕜 := ℝ))
  have hSc := ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).comp p hS
  have hL := (hasFDerivAt_snd (𝕜 := ℝ) (p := p) (E := ℂ) (F := ℂ)).const_sub ((φ x : ℝ) : ℂ)
  have key := ((hR.fun_sub hRc).const_mul ((2 * I * π)⁻¹)).fun_mul (hL.fun_mul hSc)
  have hev : ∀ᶠ q in 𝓝 p, q.1.im ≠ 0 :=
    ((continuous_im.comp continuous_fst).continuousAt (x := p)).eventually_ne hz
  refine (key.congr_of_eventuallyEq ?_).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  · filter_upwards [hev] with q hq
    simp only [integrand, poisson_eq_sub hq, Function.comp_apply, centredCoord,
      ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_inv₀, map_sub, conj_ofReal,
      div_eq_mul_inv]
    ring
  · obtain ⟨h, k⟩ := v
    rw [combine_apply]
    simp only [coeff₁, coeff₂, coeff₃, coeff₄, poisson_eq_sub hz, centredCoord,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_inv₀, map_sub,
      conj_ofReal, add_apply, smul_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply,
      smul_eq_mul, map_mul, map_div₀, map_one, map_pow]
    have h0 := ofReal_sub_ne_zero hz x
    have h1 := ofReal_sub_conj_ne_zero hz x
    have h2 := ofReal_sub_conj_ne_zero hw (φ x)
    field_simp
    ring

/-! ### Domination -/

private theorem poisson_le {z₀ : ℂ} (hz₀ : 0 < z₀.im) (h : ‖z - z₀‖ ≤ z₀.im / 2) (x : ℝ) :
    z₀.im / 2 ≤ z.im ∧ poisson z x ≤ 6 * poisson z₀ x := by
  have him : |z.im - z₀.im| ≤ z₀.im / 2 := by
    refine le_trans ?_ h
    simpa using abs_im_le_norm (z - z₀)
  obtain ⟨him1, him2⟩ := abs_le.1 him
  have hy : 0 < z.im := by linarith
  refine ⟨by linarith, ?_⟩
  have h1 : z₀.im ≤ ‖(x : ℂ) - z₀‖ := by
    simpa [abs_of_pos hz₀] using abs_im_le_norm ((x : ℂ) - z₀)
  have h2 : ‖(x : ℂ) - z₀‖ / 2 ≤ ‖(x : ℂ) - z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) z z₀
    linarith
  have h3 : 0 < ‖(x : ℂ) - z₀‖ := hz₀.trans_le h1
  rw [poisson, poisson, normSq_eq_norm_sq, normSq_eq_norm_sq, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos Real.pi_pos (pow_pos (by linarith) 2))
      (mul_pos Real.pi_pos (pow_pos h3 2))]
  calc z.im * (π * ‖(x : ℂ) - z₀‖ ^ 2) ≤ (3 / 2 * z₀.im) * (π * (2 * ‖(x : ℂ) - z‖) ^ 2) := by
        gcongr
        · linarith
        · linarith
    _ = 6 * z₀.im * (π * ‖(x : ℂ) - z‖ ^ 2) := by ring

private theorem norm_coeff₁₂ {p : ℂ × ℂ} (hz : 0 < p.1.im) (hw : p.2.im ≠ 0) (x : ℝ) :
    ‖coeff₁ φ p x‖ = poisson p.1 x / (2 * p.1.im) ∧
      ‖coeff₂ φ p x‖ = poisson p.1 x / (2 * p.1.im) := by
  have h : ∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℂ, ‖q‖ = ‖(x : ℂ) - p.1‖ →
      ‖u / (2 * I * π * q ^ 2)‖ = poisson p.1 x / (2 * p.1.im) := fun u hu q hq => by
    rw [norm_div, hu, norm_mul, norm_mul, norm_mul, norm_pow, norm_I, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, hq, poisson, normSq_eq_norm_sq]
    simp only [RCLike.norm_ofNat]
    field_simp
  refine ⟨h _ (norm_centredCoord hw _) _ rfl, ?_⟩
  rw [coeff₂, norm_neg]
  refine h _ (norm_centredCoord hw _) _ ?_
  rw [← norm_conj]
  simp

private theorem norm_coeff₃₄ {p : ℂ × ℂ} (hz : 0 < p.1.im) (hw : 0 < p.2.im) (x : ℝ) :
    ‖coeff₃ φ p x‖ ≤ poisson p.1 x / p.2.im ∧ ‖coeff₄ φ p x‖ ≤ poisson p.1 x / p.2.im := by
  have h1 : p.2.im ≤ ‖(φ x : ℂ) - conj p.2‖ := by
    simpa [abs_of_pos hw] using abs_im_le_norm ((φ x : ℂ) - conj p.2)
  have h2 : ‖(φ x : ℂ) - p.2‖ = ‖(φ x : ℂ) - conj p.2‖ := by
    rw [← norm_conj]; simp
  have h3 : (0 : ℝ) < ‖(φ x : ℂ) - conj p.2‖ := hw.trans_le h1
  have hP : 0 ≤ poisson p.1 x := (poisson_pos hz x).le
  have key : poisson p.1 x / ‖(φ x : ℂ) - conj p.2‖ ≤ poisson p.1 x / p.2.im :=
    div_le_div_of_nonneg_left hP hw h1
  constructor
  · rwa [coeff₃, norm_neg, norm_div, norm_real, Real.norm_of_nonneg hP]
  · rw [coeff₄, norm_div, norm_mul, norm_real, Real.norm_of_nonneg hP, norm_pow, h2]
    convert key using 1
    field_simp

/-- The box around a pair on which everything is dominated. -/
private def box (z₀ w₀ : ℂ) : Set (ℂ × ℂ) :=
  Metric.ball z₀ (z₀.im / 2) ×ˢ Metric.ball w₀ (w₀.im / 2)

private theorem box_mem_nhds {z₀ w₀ : ℂ} (hz : 0 < z₀.im) (hw : 0 < w₀.im) :
    box z₀ w₀ ∈ 𝓝 (z₀, w₀) :=
  prod_mem_nhds (Metric.ball_mem_nhds _ (half_pos hz)) (Metric.ball_mem_nhds _ (half_pos hw))

private theorem mem_box {z₀ w₀ : ℂ} (hz : 0 < z₀.im) (hw : 0 < w₀.im) {p : ℂ × ℂ}
    (hp : p ∈ box z₀ w₀) : (0 < p.1.im ∧ 0 < p.2.im) ∧ ∀ x : ℝ,
      ‖coeff₁ φ p x‖ ≤ 6 / z₀.im * poisson z₀ x ∧ ‖coeff₂ φ p x‖ ≤ 6 / z₀.im * poisson z₀ x ∧
      ‖coeff₃ φ p x‖ ≤ 12 / w₀.im * poisson z₀ x ∧
      ‖coeff₄ φ p x‖ ≤ 12 / w₀.im * poisson z₀ x := by
  obtain ⟨h1, h2⟩ := mem_prod.1 hp
  rw [Metric.mem_ball, dist_eq_norm] at h1 h2
  have hv : w₀.im / 2 ≤ p.2.im := by
    have h := (abs_im_le_norm (p.2 - w₀)).trans h2.le
    rw [sub_im] at h
    linarith [(abs_le.1 h).1]
  have hy : z₀.im / 2 ≤ p.1.im := (poisson_le hz h1.le 0).1
  have hy0 : 0 < p.1.im := by linarith
  have hv0 : 0 < p.2.im := by linarith
  refine ⟨⟨hy0, hv0⟩, fun x => ?_⟩
  have hP := (poisson_le hz h1.le x).2
  have hP0 := (poisson_pos hy0 x).le
  have hP1 := (poisson_pos hz x).le
  have e1 : poisson p.1 x / (2 * p.1.im) ≤ 6 / z₀.im * poisson z₀ x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hP hz (by linarith)
  have e3 : poisson p.1 x / p.2.im ≤ 12 / w₀.im * poisson z₀ x := by
    calc poisson p.1 x / p.2.im ≤ 6 * poisson z₀ x / (w₀.im / 2) :=
          div_le_div₀ (by positivity) hP (half_pos hw) hv
      _ = 12 / w₀.im * poisson z₀ x := by field_simp; ring
  obtain ⟨a1, a2⟩ := norm_coeff₁₂ φ hy0 hv0.ne' x
  obtain ⟨a3, a4⟩ := norm_coeff₃₄ φ hy0 hv0 x
  exact ⟨a1.trans_le e1, a2.trans_le e1, a3.trans e3, a4.trans e3⟩

private theorem measurable_parts (p : ℂ × ℂ) :
    Measurable (integrand φ p) ∧ Measurable (coeff₁ φ p) ∧ Measurable (coeff₂ φ p) ∧
      Measurable (coeff₃ φ p) ∧ Measurable (coeff₄ φ p) := by
  have hx : Measurable fun x : ℝ => (x : ℂ) := continuous_ofReal.measurable
  have hp : Measurable fun x : ℝ => (poisson p.1 x : ℂ) := hx.comp (measurable_const.div
    (measurable_const.mul (continuous_normSq.measurable.comp (hx.sub_const p.1))))
  have hf : Measurable fun x : ℝ => (φ x : ℂ) :=
    (continuous_ofReal.comp φ.continuous).measurable
  have hc : Measurable fun x : ℝ => centredCoord p.2 (φ x) :=
    (hf.sub_const _).div (hf.sub_const _)
  exact ⟨hp.mul hc, hc.div (measurable_const.mul ((hx.sub_const _).pow_const 2)),
    (hc.div (measurable_const.mul ((hx.sub_const _).pow_const 2))).neg,
    (hp.div (hf.sub_const _)).neg, (hp.mul (hf.sub_const _)).div ((hf.sub_const _).pow_const 2)⟩

private theorem continuousAt_parts {p : ℂ × ℂ} (hz : p.1.im ≠ 0) (hw : p.2.im ≠ 0) (x : ℝ) :
    ContinuousAt (fun q => coeff₁ φ q x) p ∧ ContinuousAt (fun q => coeff₂ φ q x) p ∧
      ContinuousAt (fun q => coeff₃ φ q x) p ∧ ContinuousAt (fun q => coeff₄ φ q x) p := by
  have h0 := ofReal_sub_ne_zero hz x
  have h1 := ofReal_sub_conj_ne_zero hz x
  have h2 := ofReal_sub_conj_ne_zero hw (φ x)
  have hI : (2 * I * π : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hP : ContinuousAt (fun q : ℂ × ℂ => (poisson q.1 x : ℂ)) p := by
    refine continuous_ofReal.continuousAt.comp ?_
    exact ((continuous_im.comp continuous_fst).continuousAt).div
      (continuous_const.mul (continuous_normSq.comp
        (continuous_const.sub continuous_fst))).continuousAt
      (mul_ne_zero Real.pi_ne_zero fun h => h0 (normSq_eq_zero.1 h))
  have hn : ContinuousAt (fun q : ℂ × ℂ => (φ x : ℂ) - q.2) p :=
    (continuous_const.sub continuous_snd).continuousAt
  have hd : ContinuousAt (fun q : ℂ × ℂ => (φ x : ℂ) - conj q.2) p :=
    (continuous_const.sub (continuous_conj.comp continuous_snd)).continuousAt
  have hc : ContinuousAt (fun q : ℂ × ℂ => centredCoord q.2 (φ x)) p := hn.div hd h2
  refine ⟨hc.div ?_ (mul_ne_zero hI (pow_ne_zero 2 h0)), (hc.div ?_
    (mul_ne_zero hI (pow_ne_zero 2 h1))).neg, (hP.div hd h2).neg,
    (hP.mul hn).div (hd.pow 2) (pow_ne_zero 2 h2)⟩
  · exact (continuous_const.mul ((continuous_const.sub continuous_fst).pow 2)).continuousAt
  · exact (continuous_const.mul
      ((continuous_const.sub (continuous_conj.comp continuous_fst)).pow 2)).continuousAt

/-! ### The mean of the centred values -/

/-- The mean of the centred values, as a function of the point and the centre. -/
private def balance (p : ℂ × ℂ) : ℂ :=
  ∫ x, integrand φ p x

private theorem integrable_parts (hz : 0 < z.im) (hw : 0 < w.im) :
    Integrable (integrand φ (z, w)) ∧ Integrable (coeff₁ φ (z, w)) ∧
      Integrable (coeff₂ φ (z, w)) ∧ Integrable (coeff₃ φ (z, w)) ∧
      Integrable (coeff₄ φ (z, w)) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := measurable_parts φ (z, w)
  have hb := (mem_box φ hz hw (mem_of_mem_nhds (box_mem_nhds hz hw))).2
  have hP := integrable_poisson hz
  exact ⟨hP.mono' m0.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [integrand, norm_mul, norm_centredCoord hw.ne', mul_one, norm_real,
        Real.norm_of_nonneg (poisson_pos hz x).le]),
    (hP.const_mul _).mono' m1.aestronglyMeasurable (ae_of_all _ fun x => (hb x).1),
    (hP.const_mul _).mono' m2.aestronglyMeasurable (ae_of_all _ fun x => (hb x).2.1),
    (hP.const_mul _).mono' m3.aestronglyMeasurable (ae_of_all _ fun x => (hb x).2.2.1),
    (hP.const_mul _).mono' m4.aestronglyMeasurable (ae_of_all _ fun x => (hb x).2.2.2)⟩

private theorem continuousAt_integrals (hz : 0 < z.im) (hw : 0 < w.im) :
    ContinuousAt (fun p => ∫ x, coeff₁ φ p x) (z, w) ∧
      ContinuousAt (fun p => ∫ x, coeff₂ φ p x) (z, w) ∧
      ContinuousAt (fun p => ∫ x, coeff₃ φ p x) (z, w) ∧
      ContinuousAt (fun p => ∫ x, coeff₄ φ p x) (z, w) := by
  have hbox := eventually_of_mem (box_mem_nhds hz hw) fun p hp => (mem_box φ hz hw hp).2
  have hP := integrable_poisson hz
  have hc := continuousAt_parts φ (p := (z, w)) hz.ne' hw.ne'
  have m := measurable_parts φ
  refine ⟨continuousAt_of_dominated (Eventually.of_forall fun p => (m p).2.1.aestronglyMeasurable)
      (hbox.mono fun p hp => ae_of_all _ fun x => (hp x).1) (hP.const_mul _)
      (ae_of_all _ fun x => (hc x).1),
    continuousAt_of_dominated (Eventually.of_forall fun p => (m p).2.2.1.aestronglyMeasurable)
      (hbox.mono fun p hp => ae_of_all _ fun x => (hp x).2.1) (hP.const_mul _)
      (ae_of_all _ fun x => (hc x).2.1),
    continuousAt_of_dominated (Eventually.of_forall fun p => (m p).2.2.2.1.aestronglyMeasurable)
      (hbox.mono fun p hp => ae_of_all _ fun x => (hp x).2.2.1) (hP.const_mul _)
      (ae_of_all _ fun x => (hc x).2.2.1),
    continuousAt_of_dominated (Eventually.of_forall fun p => (m p).2.2.2.2.aestronglyMeasurable)
      (hbox.mono fun p hp => ae_of_all _ fun x => (hp x).2.2.2) (hP.const_mul _)
      (ae_of_all _ fun x => (hc x).2.2.2)⟩

/-- The derivative of the mean. -/
private def balanceDeriv (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ :=
  combine (∫ x, coeff₁ φ p x) (∫ x, coeff₂ φ p x) (∫ x, coeff₃ φ p x) (∫ x, coeff₄ φ p x)

private theorem hasFDerivAt_balance (hz : 0 < z.im) (hw : 0 < w.im) :
    HasFDerivAt (balance φ) (balanceDeriv φ (z, w)) (z, w) := by
  have hP := integrable_poisson hz
  have hi := integrable_parts φ hz hw
  have hmeas : Measurable fun x =>
      combine (coeff₁ φ (z, w) x) (coeff₂ φ (z, w) x) (coeff₃ φ (z, w) x) (coeff₄ φ (z, w) x) := by
    obtain ⟨-, m1, m2, m3, m4⟩ := measurable_parts φ (z, w)
    exact (((m1.smul_const _).add (m2.smul_const _)).add (m3.smul_const _)).add (m4.smul_const _)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (F := integrand φ)
    (F' := fun p x => combine (coeff₁ φ p x) (coeff₂ φ p x) (coeff₃ φ p x) (coeff₄ φ p x))
    (bound := fun x => (12 / z.im + 24 / w.im) * poisson z x) (x₀ := (z, w)) (s := box z w)
    (box_mem_nhds hz hw)
    (Eventually.of_forall fun p => (measurable_parts φ p).1.aestronglyMeasurable) hi.1
    hmeas.aestronglyMeasurable
    (ae_of_all _ fun x p hp => by
      obtain ⟨b1, b2, b3, b4⟩ := (mem_box φ hz hw hp).2 x
      have e : (12 / z.im + 24 / w.im) * poisson z x =
          6 / z.im * poisson z x + 6 / z.im * poisson z x + 12 / w.im * poisson z x +
            12 / w.im * poisson z x := by ring
      rw [e]
      exact (norm_combine_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add b1 b2) b3) b4))
    (hP.const_mul _)
    (ae_of_all _ fun x p hp => hasFDerivAt_integrand φ (mem_box φ hz hw hp).1.1.ne'
      (mem_box φ hz hw hp).1.2.ne' x)
  refine key.congr_fderiv ?_
  obtain ⟨-, i1, i2, i3, i4⟩ := hi
  have j1 := i1.smul_const (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have j2 := i2.smul_const ((conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  have j3 := i3.smul_const (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have j4 := i4.smul_const ((conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  simp only [balanceDeriv, combine]
  rw [integral_add (by exact (j1.add j2).add j3) j4, integral_add (by exact j1.add j2) j3,
    integral_add j1 j2, integral_smul_const, integral_smul_const, integral_smul_const,
    integral_smul_const]

private theorem hasStrictFDerivAt_balance (hz : 0 < z.im) (hw : 0 < w.im) :
    HasStrictFDerivAt (balance φ) (balanceDeriv φ (z, w)) (z, w) := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (eventually_of_mem (box_mem_nhds hz hw) fun p hp =>
      hasFDerivAt_balance φ (z := p.1) (w := p.2) (mem_box φ hz hw hp).1.1
        (mem_box φ hz hw hp).1.2) ?_
  obtain ⟨c1, c2, c3, c4⟩ := continuousAt_integrals φ hz hw
  exact (((c1.smul continuousAt_const).add (c2.smul continuousAt_const)).add
    (c3.smul continuousAt_const)).add (c4.smul continuousAt_const)

private theorem balance_eq (hz : 0 < z.im) (w : ℂ) :
    balance φ (z, w) = ∫ x, centredCoord w (φ x) ∂harmonic z := by
  rw [balance, integral_harmonic hz]
  simp only [integrand, Complex.real_smul]

/-! ### The coefficients in terms of the moments -/

private theorem integral_coeff (hz : 0 < z.im) (hw : 0 < w.im) :
    (∫ x, coeff₁ φ (z, w) x) = firstMoment φ z w / (2 * I * z.im) ∧
    (∫ x, coeff₂ φ (z, w) x) = -(mixedMoment φ z w / (2 * I * z.im)) ∧
    (∫ x, coeff₃ φ (z, w) x) = ((∫ x, centredCoord w (φ x) ∂harmonic z) - 1) / (2 * I * w.im) ∧
    (∫ x, coeff₄ φ (z, w) x) =
      ((∫ x, centredCoord w (φ x) ∂harmonic z) - secondMoment φ z w) / (2 * I * w.im) := by
  have := isProbabilityMeasure_harmonic hz
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
  have hv : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  have hξ : Measurable fun x => centredCoord w (φ x) :=
    ((continuous_centredCoord hw.ne').comp φ.continuous).measurable
  have hint : ∀ n : ℕ, Integrable (fun x => centredCoord w (φ x) ^ n) (harmonic z) := fun n =>
    (integrable_const (1 : ℝ)).mono' (hξ.pow_const n).aestronglyMeasurable
      (ae_of_all _ fun x => by simp [norm_centredCoord hw.ne'])
  have hτ : ∀ x : ℝ, (poisson z x : ℂ) * conj (centredCoord z x) / z.im =
      1 / (π * ((x : ℂ) - z) ^ 2) := fun x => by
    have h0 := ofReal_sub_ne_zero hz.ne' x
    have h1 := ofReal_sub_conj_ne_zero hz.ne' x
    rw [poisson, ofReal_div, ofReal_mul, normSq_eq_conj_mul_self, centredCoord, map_div₀]
    simp only [map_sub, conj_ofReal, conj_conj]
    field_simp
  have hwd : ∀ x : ℝ, 1 - centredCoord w (φ x) = 2 * I * w.im / ((φ x : ℂ) - conj w) := fun x => by
    rw [centredCoord, one_sub_div (ofReal_sub_conj_ne_zero hw.ne' _)]
    congr 1
    rw [show 2 * I * (w.im : ℂ) = w - conj w by rw [sub_conj]; push_cast; ring]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [firstMoment, ← integral_div, integral_harmonic hz]
    congr 1
    funext x
    rw [Complex.real_smul]
    calc coeff₁ φ (z, w) x
        = centredCoord w (φ x) / (2 * I) * (1 / (π * ((x : ℂ) - z) ^ 2)) := by
          simp only [coeff₁]; rw [div_mul_div_comm, mul_one]; congr 1; ring
      _ = _ := by rw [← hτ]; ring
  · rw [mixedMoment, ← integral_div, ← integral_neg, integral_harmonic hz]
    congr 1
    funext x
    rw [Complex.real_smul]
    calc coeff₂ φ (z, w) x
        = -(centredCoord w (φ x) / (2 * I) * conj (1 / (π * ((x : ℂ) - z) ^ 2))) := by
          simp only [coeff₂, map_div₀, map_mul, map_pow, map_sub, conj_ofReal, map_one]
          rw [div_mul_div_comm, mul_one]; congr 2; ring
      _ = _ := by rw [← hτ]; simp; ring
  · rw [show (∫ x, centredCoord w (φ x) ∂harmonic z) - 1 =
        ∫ x, (centredCoord w (φ x) - 1) ∂harmonic z by
      rw [integral_sub (by simpa using hint 1) (integrable_const _)]; simp,
      ← integral_div, integral_harmonic hz]
    congr 1
    funext x
    rw [Complex.real_smul, show centredCoord w (φ x) - 1 = -(1 - centredCoord w (φ x)) by ring,
      hwd]
    simp only [coeff₃]
    field_simp
  · rw [secondMoment, ← integral_sub (by simpa using hint 1) (hint 2), ← integral_div,
      integral_harmonic hz]
    congr 1
    funext x
    rw [Complex.real_smul,
      show centredCoord w (φ x) - centredCoord w (φ x) ^ 2 =
        centredCoord w (φ x) * (1 - centredCoord w (φ x)) by ring, hwd]
    simp only [coeff₄, centredCoord]
    field_simp

/-! ### The extension -/

private theorem isInvertible_snd (hz : 0 < z.im) :
    (balanceDeriv φ (z, extension φ z) ∘L .inr ℝ ℂ ℂ).IsInvertible := by
  set w := extension φ z
  have hw := im_extension_pos φ hz
  obtain ⟨-, -, e3, e4⟩ := integral_coeff φ hz hw
  rw [integral_extension φ hz, zero_sub] at e3 e4
  set L := balanceDeriv φ (z, w) ∘L .inr ℝ ℂ ℂ
  have hL : ∀ k, L k = -(k + secondMoment φ z w * conj k) / (2 * I * w.im) := fun k => by
    show balanceDeriv φ (z, w) (0, k) = _
    rw [balanceDeriv, combine_apply, e3, e4]
    simp only [map_zero, mul_zero, add_zero, zero_add]
    ring
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    rw [hL, div_eq_zero_iff, neg_eq_zero] at hk
    rcases hk with h | h
    · by_contra hk0
      have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h)
      rw [norm_neg, norm_mul, norm_conj] at h1
      nlinarith [norm_pos_iff.2 hk0, norm_secondMoment_lt_one φ hz hw]
    · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, I_ne_zero, ofReal_eq_zero, false_or] at h
      exact absurd h hw.ne'
  exact ⟨(LinearEquiv.ofInjectiveEndo (L : ℂ →ₗ[ℝ] ℂ) hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun k => rfl⟩

/-- The coefficient of the identity in the derivative of the extension. -/
private def derivId (φ : ℝ → ℝ) (z w : ℂ) : ℂ :=
  (w.im / z.im : ℂ) * (firstMoment φ z w + secondMoment φ z w * conj (mixedMoment φ z w)) /
    (1 - normSq (secondMoment φ z w))

/-- The coefficient of the conjugation in the derivative of the extension. -/
private def derivConj (φ : ℝ → ℝ) (z w : ℂ) : ℂ :=
  -((w.im / z.im : ℂ) * (mixedMoment φ z w + secondMoment φ z w * conj (firstMoment φ z w)) /
    (1 - normSq (secondMoment φ z w)))

/-- The dilatation of the extension. -/
def dilatationOf (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  -((mixedMoment φ z (extension φ z) +
        secondMoment φ z (extension φ z) * conj (firstMoment φ z (extension φ z))) /
      (firstMoment φ z (extension φ z) +
        secondMoment φ z (extension φ z) * conj (mixedMoment φ z (extension φ z))))

/-- **The extension is strictly differentiable.** -/
theorem hasStrictFDerivAt_extension (hz : 0 < z.im) :
    ∃ D : ℂ →L[ℝ] ℂ, HasStrictFDerivAt (extension φ) D z ∧ ∀ h, D h =
      (extension φ z).im / z.im * ((firstMoment φ z (extension φ z) + secondMoment φ z (extension φ z)
          * conj (mixedMoment φ z (extension φ z))) * h -
        (mixedMoment φ z (extension φ z) + secondMoment φ z (extension φ z) *
          conj (firstMoment φ z (extension φ z))) * conj h) /
        (1 - normSq (secondMoment φ z (extension φ z))) := by
  set w := extension φ z with hwdef
  have hw : 0 < w.im := im_extension_pos φ hz
  have dfu := hasStrictFDerivAt_balance φ hz hw
  have hinv := isInvertible_snd φ hz
  set ψ := dfu.implicitFunctionOfProdDomain hinv
  have h0 : balance φ (z, w) = 0 := by rw [balance_eq φ hz]; exact integral_extension φ hz
  have hψ := dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hev : extension φ =ᶠ[𝓝 z] ψ := by
    have hsol := dfu.eventually_apply_implicitFunctionOfProdDomain hinv
    have hto := dfu.tendsto_implicitFunctionOfProdDomain hinv
    filter_upwards [hsol, hto.eventually ((isOpen_upper).mem_nhds (show w ∈ upper from hw)),
      isOpen_upper.mem_nhds (show z ∈ upper from hz)] with y hy hy' hy''
    rw [h0, balance_eq φ hy''] at hy
    exact (extension_eq_iff φ hy'' hy').2 hy
  have hE : HasStrictFDerivAt (extension φ) _ z := hψ.congr_of_eventuallyEq hev.symm
  refine ⟨_, hE, fun h => ?_⟩
  generalize hD : (-(balanceDeriv φ (z, w) ∘L .inr ℝ ℂ ℂ).inverse ∘L
    (balanceDeriv φ (z, w) ∘L .inl ℝ ℂ ℂ)) = D at hE ⊢
  have hzero : HasFDerivAt (fun y => balance φ (y, extension φ y)) (0 : ℂ →L[ℝ] ℂ) z := by
    refine (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upper.mem_nhds (show z ∈ upper from hz)] with y hy
    rw [balance_eq φ hy, integral_extension φ hy]
  have hcomp := (hasFDerivAt_balance φ hz hw).comp z ((hasFDerivAt_id z).prodMk hE.hasFDerivAt)
  have key := congrArg (fun L : ℂ →L[ℝ] ℂ => L h) (hcomp.unique hzero)
  obtain ⟨e1, e2, e3, e4⟩ := integral_coeff φ hz hw
  rw [integral_extension φ hz, zero_sub] at e3 e4
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, balanceDeriv, combine_apply, e1, e2, e3, e4,
    zero_apply] at key
  set A := firstMoment φ z w
  set B := mixedMoment φ z w
  set a := secondMoment φ z w
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
  have hv : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  have ha1 : normSq a < 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) (norm_secondMoment_lt_one φ hz hw) two_ne_zero
  have hna : (1 : ℂ) - (normSq a : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ne_eq, ofReal_eq_zero]
    linarith
  have e : D h + a * conj (D h) = (w.im / z.im : ℂ) * (A * h - B * conj h) := by
    field_simp at key
    field_simp
    linear_combination -key
  have e' : conj (D h) + conj a * D h = (w.im / z.im : ℂ) * (conj A * conj h - conj B * h) := by
    have := congrArg conj e
    simpa using this
  rw [eq_div_iff hna, normSq_eq_conj_mul_self]
  linear_combination e - a * e'

/-- The Wirtinger derivatives of the extension. -/
private theorem wirtinger_extension (hz : 0 < z.im) :
    DifferentiableAt ℝ (extension φ) z ∧
      wirtinger (extension φ) z = derivId φ z (extension φ z) ∧
      wirtingerBar (extension φ) z = derivConj φ z (extension φ z) := by
  obtain ⟨D, hD, hDa⟩ := hasStrictFDerivAt_extension φ hz
  refine ⟨hD.hasFDerivAt.differentiableAt, eq_wirtinger_of_fderiv_apply fun v => ?_⟩
  rw [hD.hasFDerivAt.fderiv, hDa, derivId, derivConj]
  ring

private theorem continuousAt_moments (hz : 0 < z.im) :
    ContinuousAt (fun y => firstMoment φ y (extension φ y)) z ∧
      ContinuousAt (fun y => mixedMoment φ y (extension φ y)) z ∧
      ContinuousAt (fun y => secondMoment φ y (extension φ y)) z := by
  have hE : ContinuousAt (extension φ) z :=
    (continuousOn_extension φ).continuousAt (isOpen_upper.mem_nhds hz)
  have hp : ContinuousAt (fun y => (y, extension φ y)) z := continuousAt_id.prodMk hE
  obtain ⟨c1, c2, -, c4⟩ := continuousAt_integrals φ hz (im_extension_pos φ hz)
  have ev := isOpen_upper.mem_nhds (show z ∈ upper from hz)
  have hy : ContinuousAt (fun y : ℂ => (2 * I * y.im : ℂ)) z :=
    (continuous_const.mul (continuous_ofReal.comp continuous_im)).continuousAt
  have hv : ContinuousAt (fun y : ℂ => (2 * I * (extension φ y).im : ℂ)) z :=
    continuousAt_const.mul ((continuous_ofReal.comp continuous_im).continuousAt.comp hE)
  refine ⟨(hy.mul (c1.comp_of_eq hp rfl)).congr ?_, (hy.mul (c2.comp_of_eq hp rfl)).neg.congr ?_,
    (hv.mul (c4.comp_of_eq hp rfl)).neg.congr ?_⟩
  all_goals
    filter_upwards [ev] with y hyu
    obtain ⟨e1, e2, -, e4⟩ := integral_coeff φ (z := y) hyu (im_extension_pos φ hyu)
    have h2 : (2 * I * y.im : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.2 (ne_of_gt hyu))
    have h3 : (2 * I * (extension φ y).im : ℂ) ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.2 (ne_of_gt (im_extension_pos φ hyu)))
    have h2' : (y.im : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hyu)
    have h3' : ((extension φ y).im : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (ne_of_gt (im_extension_pos φ hyu))
    simp only [Function.comp_apply, Pi.neg_apply, Pi.mul_apply, e1, e2, e4,
      integral_extension φ hyu, zero_sub]
    field_simp

private theorem denom_pos (hz : 0 < z.im) :
    ‖mixedMoment φ z (extension φ z) + secondMoment φ z (extension φ z) *
        conj (firstMoment φ z (extension φ z))‖ <
      ‖firstMoment φ z (extension φ z) + secondMoment φ z (extension φ z) *
        conj (mixedMoment φ z (extension φ z))‖ := by
  have hw := im_extension_pos φ hz
  set A := firstMoment φ z (extension φ z)
  set B := mixedMoment φ z (extension φ z)
  set a := secondMoment φ z (extension φ z)
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have h1 : normSq B < normSq A := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact pow_lt_pow_left₀ (norm_mixedMoment_lt φ hz hw) (norm_nonneg _) two_ne_zero
  have h2 : normSq a < 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) (norm_secondMoment_lt_one φ hz hw) two_ne_zero
  have key : normSq (A + a * conj B) - normSq (B + a * conj A) =
      (normSq A - normSq B) * (1 - normSq a) := by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
    ring
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

private theorem derivConj_eq (hz : 0 < z.im) :
    derivConj φ z (extension φ z) = dilatationOf φ z * derivId φ z (extension φ z) := by
  have h := norm_pos_iff.1 ((norm_nonneg _).trans_lt (denom_pos φ hz))
  rw [derivConj, derivId, dilatationOf]
  field_simp

/-- The dilatation has modulus less than one. -/
theorem norm_dilatationOf_lt_one (hz : 0 < z.im) : ‖dilatationOf φ z‖ < 1 := by
  rw [dilatationOf, norm_neg, norm_div,
    div_lt_one ((norm_nonneg _).trans_lt (denom_pos φ hz))]
  exact denom_pos φ hz

/-- The dilatation is continuous. -/
theorem continuousOn_dilatationOf : ContinuousOn (dilatationOf φ) upper := fun z hz => by
  obtain ⟨hA, hB, ha⟩ := continuousAt_moments φ hz
  refine (ContinuousAt.neg ?_).continuousWithinAt
  exact (hB.add (ha.mul (continuous_conj.continuousAt.comp hA))).div
    (hA.add (ha.mul (continuous_conj.continuousAt.comp hB)))
    (norm_pos_iff.1 ((norm_nonneg _).trans_lt (denom_pos φ hz)))

/-- **The extension solves its Beltrami equation.** -/
theorem isDilatationOn_extension : IsDilatationOn (dilatationOf φ) (extension φ) upper where
  equation z hz := by
    rw [(wirtinger_extension φ hz).2.1, (wirtinger_extension φ hz).2.2, derivConj_eq φ hz]
  normSq_lt z hz := by
    obtain ⟨-, h1, h2⟩ := wirtinger_extension φ hz
    have hne : derivId φ z (extension φ z) ≠ 0 := by
      have h := norm_pos_iff.1 ((norm_nonneg _).trans_lt (denom_pos φ hz))
      have ha : normSq (secondMoment φ z (extension φ z)) < 1 := by
        rw [normSq_eq_norm_sq]
        exact pow_lt_one₀ (norm_nonneg _)
          (norm_secondMoment_lt_one φ hz (im_extension_pos φ hz)) two_ne_zero
      rw [derivId]
      refine div_ne_zero (mul_ne_zero (div_ne_zero (ofReal_ne_zero.2
        (im_extension_pos φ hz).ne') (ofReal_ne_zero.2 (ne_of_gt hz))) h) ?_
      rw [← ofReal_one, ← ofReal_sub, ne_eq, ofReal_eq_zero]
      linarith
    rw [h1, h2, derivConj_eq φ hz, normSq_mul]
    refine mul_lt_of_lt_one_left (normSq_pos.2 hne) ?_
    rw [normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) (norm_dilatationOf_lt_one φ hz) two_ne_zero
  contDiffOn := by
    rw [show ((1 : WithTop ℕ∞)) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_upper]
    refine ⟨fun z hz => (wirtinger_extension φ hz).1.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    intro z hz
    have hEq : fderiv ℝ (extension φ) =ᶠ[𝓝 z] fun y =>
        derivId φ y (extension φ y) • ContinuousLinearMap.id ℝ ℂ +
          derivConj φ y (extension φ y) • (conjCLE : ℂ →L[ℝ] ℂ) := by
      filter_upwards [isOpen_upper.mem_nhds hz] with y hy
      refine ContinuousLinearMap.ext fun v => ?_
      rw [fderiv_apply_eq, (wirtinger_extension φ hy).2.1, (wirtinger_extension φ hy).2.2]
      simp
    obtain ⟨hA, hB, ha⟩ := continuousAt_moments φ hz
    have hE : ContinuousAt (extension φ) z :=
      (continuousOn_extension φ).continuousAt (isOpen_upper.mem_nhds hz)
    have hr : ContinuousAt (fun y => ((extension φ y).im : ℂ) / (y.im : ℂ)) z :=
      ((continuous_ofReal.comp continuous_im).continuousAt.comp hE).div
        (continuous_ofReal.comp continuous_im).continuousAt (ofReal_ne_zero.2 (ne_of_gt hz))
    have hn : ContinuousAt (fun y => (1 : ℂ) - normSq (secondMoment φ y (extension φ y))) z :=
      continuousAt_const.sub ((continuous_ofReal.comp continuous_normSq).continuousAt.comp ha)
    have hn0 : (1 : ℂ) - normSq (secondMoment φ z (extension φ z)) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ne_eq, ofReal_eq_zero, normSq_eq_norm_sq, sub_eq_zero]
      exact (pow_lt_one₀ (norm_nonneg _)
        (norm_secondMoment_lt_one φ hz (im_extension_pos φ hz)) two_ne_zero).ne'
    have h1 := (hr.mul (hA.add (ha.mul (continuous_conj.continuousAt.comp hB)))).div hn hn0
    have h2 := ((hr.mul (hB.add (ha.mul (continuous_conj.continuousAt.comp hA)))).div hn hn0).neg
    exact ((((h1.smul continuousAt_const).add (h2.smul continuousAt_const))).congr
      hEq.symm).continuousWithinAt

end BarycentricExtension
