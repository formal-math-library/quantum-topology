/-
Wick's rule is the integral of a polynomial against an oscillating Gaussian weight.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Asymptotics
import Canon.Lemmas.Links3.Algebra.FormalGaussian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Wick's rule for oscillating Gaussian integrals of polynomials

Let `q` be a real symmetric invertible matrix and `ħ > 0`.  The integrals of a polynomial against
the damped weight `exp (i xᵀqx / 2ħ - ε xᵀx)` satisfy, by integration by parts, Wick's recursion for
the inverse of `2ε - i q / ħ`, which tends to `iħ q⁻¹`.  So they converge for `ε → 0`, to the
Gaussian integral times the sum over all contractions by `iħ q⁻¹`.

## Main results

* `integral_value_X_mul`: Wick's recursion for the damped weight.
* `tendsto_integral_eval_mul_exp`: the limit for `ε → 0` is the Gaussian integral times the formal
  Gaussian average for `iħ q⁻¹`.
-/

open MeasureTheory Matrix Filter MvPolynomial BVBFV Published3.Links.FormalGaussian
open scoped Topology

noncomputable section

namespace Supplements.PolynomialWick

section Weight

variable {ι : Type*} [Fintype ι] (q : Matrix ι ι ℝ) (ħ ε : ℝ)

/-- The oscillating weight `exp (i xᵀqx / 2ħ)` with the damping factor `exp (-ε xᵀx)`. -/
def weight (x : ι → ℝ) : ℂ :=
  Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ q *ᵥ x : ℝ) - ε * (x ⬝ᵥ x : ℝ))

/-- The value of a polynomial at a real point. -/
def value (p : MvPolynomial ι ℂ) (x : ι → ℝ) : ℂ := p.eval fun a => (x a : ℂ)

theorem continuous_weight : Continuous (weight q ħ ε) := by
  unfold weight
  fun_prop

/-- Only the damping factor contributes to the absolute value of the weight. -/
theorem norm_weight (x : ι → ℝ) : ‖weight q ħ ε x‖ = ∏ i, Real.exp (-ε * x i ^ 2) := by
  rw [weight, Complex.norm_exp, ← Real.exp_sum, dotProduct, ← Finset.mul_sum]
  congr 1
  simp [dotProduct, pow_two, Complex.div_re, Complex.mul_re]

variable {ε} in
/-- Polynomials are integrable against the damped weight. -/
theorem integrable_value_mul_weight (hε : 0 < ε) (p : MvPolynomial ι ℂ) :
    Integrable fun x => value p x * weight q ħ ε x := by
  have h1 : ∀ d : ι →₀ ℕ, Integrable fun x : ι → ℝ =>
      ∏ i, (x i ^ d i * Real.exp (-ε * x i ^ 2)) := fun d =>
    Integrable.fintype_prod fun i => by
      simpa only [Real.rpow_natCast] using
        integrable_rpow_mul_exp_neg_mul_sq hε (s := d i) (by linarith [(d i).cast_nonneg (α := ℝ)])
  have h2 : (fun x => value p x * weight q ħ ε x) = fun x => ∑ d ∈ p.support,
      p.coeff d * ((∏ i, (x i : ℂ) ^ d i) * weight q ħ ε x) := by
    ext x
    rw [value, eval_eq', Finset.sum_mul]
    simp only [mul_assoc]
  rw [h2]
  refine integrable_finsetSum _ fun d _ => Integrable.const_mul ?_ _
  refine (h1 d).norm.mono' (((by fun_prop : Continuous fun x : ι → ℝ => ∏ i, (x i : ℂ) ^ d i).mul
    (continuous_weight q ħ ε)).aestronglyMeasurable) (Eventually.of_forall fun x => le_of_eq ?_)
  rw [norm_mul, norm_weight, Finset.prod_mul_distrib, norm_mul, norm_prod, norm_prod,
    Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  simp

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The derivative of a polynomial function along a coordinate. -/
theorem hasLineDerivAt_value (p : MvPolynomial ι ℂ) (b : ι) (x : ι → ℝ) :
    HasLineDerivAt ℝ (value p) (value (pderiv b p) x) x (Pi.single b 1) := by
  set v : ι → ℝ := Pi.single b 1 with hv
  have hX : ∀ i, HasDerivAt (fun t : ℝ => ((x i + t * v i : ℝ) : ℂ)) (v i : ℂ) 0 := fun i => by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)).ofReal_comp
  have key : HasDerivAt (fun t : ℝ => p.eval fun i => ((x i + t * v i : ℝ) : ℂ))
      ((pderiv b p).eval fun i => (x i : ℂ)) 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa using hasDerivAt_const (0 : ℝ) a
    | add p r hp hr => simpa only [map_add] using hp.fun_add hr
    | mul_X p i hp =>
      have h := hp.fun_mul (hX i)
      have h2 : (Pi.single b 1 : ι → MvPolynomial ι ℂ) i = C ((v i : ℝ) : ℂ) := by
        by_cases hi : i = b
        · subst hi
          simp [hv]
        · simp [hv, hi]
      simp only [Derivation.leibniz, pderiv_X, map_mul, eval_X, map_add, smul_eq_mul, h2, eval_C]
      refine h.congr_deriv ?_
      simp only [zero_mul, add_zero]
      ring
  exact key

/-- The derivative of the weight along a coordinate. -/
theorem hasLineDerivAt_weight (hq : q.IsSymm) (b : ι) (x : ι → ℝ) :
    HasLineDerivAt ℝ (weight q ħ ε)
      ((Complex.I / ħ * ((q *ᵥ x) b : ℝ) - 2 * ε * x b) * weight q ħ ε x) x (Pi.single b 1) := by
  set v : ι → ℝ := Pi.single b 1 with hv
  have h1 : ∀ A : Matrix ι ι ℝ, A.IsSymm → HasDerivAt
      (fun t : ℝ => ((x + t • v) ⬝ᵥ A *ᵥ (x + t • v) : ℝ)) (2 * (A *ᵥ x) b) 0 := fun A hA => by
    have h2 : (fun t : ℝ => ((x + t • v) ⬝ᵥ A *ᵥ (x + t • v) : ℝ)) = fun t =>
        x ⬝ᵥ A *ᵥ x + t * (2 * (A *ᵥ x) b) + t ^ 2 * (v ⬝ᵥ A *ᵥ v) := by
      ext t
      have h3 : x ⬝ᵥ A *ᵥ v = (A *ᵥ x) b := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, hv, dotProduct_single_one]
      have h4 : v ⬝ᵥ A *ᵥ x = (A *ᵥ x) b := by rw [hv, single_one_dotProduct]
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h3, h4]
      ring
    rw [h2]
    have h5 := (((hasDerivAt_id' (0 : ℝ)).mul_const (2 * (A *ᵥ x) b)).const_add
      (x ⬝ᵥ A *ᵥ x)).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const (v ⬝ᵥ A *ᵥ v))
    simpa using h5
  have h6 := ((h1 q hq).ofReal_comp.const_mul (Complex.I / (2 * ħ))).fun_sub
    ((h1 1 isSymm_one).ofReal_comp.const_mul (ε : ℂ))
  have h7 := h6.cexp
  simp only [one_mulVec, zero_smul, add_zero] at h7
  refine h7.congr_deriv ?_
  rw [weight, mul_comm]
  congr 1
  push_cast
  by_cases hħ : (ħ : ℂ) = 0
  · simp [hħ]
    ring
  · field_simp

/-- The weight is `exp (-½ xᵀHx)` for the matrix `H = 2ε - i q / ħ`. -/
def precision : Matrix ι ι ℂ :=
  (2 * ε : ℂ) • (1 : Matrix ι ι ℂ) - (Complex.I / ħ) • q.map Complex.ofReal

variable {ε} in
/-- Integration by parts against the weight. -/
theorem integral_value_pderiv (hq : q.IsSymm) (hε : 0 < ε) (b : ι) (p : MvPolynomial ι ℂ) :
    ∫ x, value (pderiv b p) x * weight q ħ ε x =
      ∑ c, precision q ħ ε b c * ∫ x, value (X c * p) x * weight q ħ ε x := by
  have hv : ∀ x : ι → ℝ, ∑ c, precision q ħ ε b c * (value (X c * p) x * weight q ħ ε x) =
      -(value p x * ((Complex.I / ħ * ((q *ᵥ x) b : ℝ) - 2 * ε * x b) * weight q ħ ε x)) :=
    fun x => by
    simp only [precision, value, map_mul, eval_X, Matrix.sub_apply, Matrix.smul_apply, map_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mulVec, dotProduct, Complex.ofReal_sum,
      Finset.mul_sum, Finset.sum_mul, mul_sub, neg_sub, one_apply]
    congr 1
    · simp
      ring
    · refine Finset.sum_congr rfl fun c _ => ?_
      push_cast
      ring
  have hi : ∀ c, Integrable fun x => precision q ħ ε b c * (value (X c * p) x * weight q ħ ε x) :=
    fun c => (integrable_value_mul_weight q ħ hε (X c * p)).const_mul _
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (ι → ℝ))) (B := ContinuousLinearMap.mul ℝ ℂ)
    (integrable_value_mul_weight q ħ hε (pderiv b p))
    (((integrable_finsetSum Finset.univ fun c _ => hi c).neg).congr
      (Eventually.of_forall fun x => by simp only [Pi.neg_apply, hv, neg_neg]; rfl))
    (integrable_value_mul_weight q ħ hε p) (fun x _ => hasLineDerivAt_value p b x)
    fun x _ => hasLineDerivAt_weight q ħ ε hq b x
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [← neg_eq_iff_eq_neg.2 h, ← integral_neg]
  simp only [← hv, ← integral_const_mul]
  exact integral_finsetSum _ fun c _ => hi c

variable {ε} in
/-- **Wick's recursion** for the integrals against the damped weight. -/
theorem integral_value_X_mul (hq : q.IsSymm) (hε : 0 < ε) (hdet : (precision q ħ ε).det ≠ 0)
    (a : ι) (p : MvPolynomial ι ℂ) : ∫ x, value (X a * p) x * weight q ħ ε x =
      ∑ b, (precision q ħ ε)⁻¹ a b * ∫ x, value (pderiv b p) x * weight q ħ ε x := by
  have h : (fun b => ∫ x, value (pderiv b p) x * weight q ħ ε x) =
      precision q ħ ε *ᵥ fun c => ∫ x, value (X c * p) x * weight q ħ ε x :=
    funext fun b => integral_value_pderiv q ħ hq hε b p
  have h2 := congrFun (congrArg ((precision q ħ ε)⁻¹ *ᵥ ·) h) a
  simp only [mulVec_mulVec, nonsing_inv_mul _ hdet.isUnit, one_mulVec] at h2
  exact h2.symm

variable {ħ} in
/-- For `ε → 0` the covariance tends to `iħ q⁻¹`. -/
theorem tendsto_inv_precision (hdet : q.det ≠ 0) (hħ : ħ ≠ 0) :
    (∀ᶠ ε in 𝓝[>] 0, (precision q ħ ε).det ≠ 0) ∧ Tendsto (fun ε => (precision q ħ ε)⁻¹) (𝓝[>] 0)
      (𝓝 ((Complex.I * ħ) • q⁻¹.map Complex.ofReal)) := by
  have h1 : (Complex.I * ħ) • q⁻¹.map Complex.ofReal * precision q ħ 0 = 1 := by
    have h2 : q⁻¹.map Complex.ofReal * q.map Complex.ofReal = 1 := by
      have h3 := congrArg (fun A : Matrix ι ι ℝ => A.map Complex.ofRealHom)
        (nonsing_inv_mul q hdet.isUnit)
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h3
    have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    rw [precision, Complex.ofReal_zero, mul_zero, zero_smul, zero_sub, mul_neg, smul_mul_smul_comm,
      h2, ← neg_smul, show -(Complex.I * ħ * (Complex.I / ħ)) = 1 by
        field_simp
        rw [Complex.I_sq, neg_neg], one_smul]
  have h0 : (precision q ħ 0).det ≠ 0 := (isUnit_det_of_left_inverse h1).ne_zero
  have hc : Continuous fun ε => precision q ħ ε := by
    unfold precision
    fun_prop
  have hd : ContinuousAt (fun ε => (precision q ħ ε).det) 0 := hc.matrix_det.continuousAt
  refine ⟨(hd.eventually_ne h0).filter_mono nhdsWithin_le_nhds, ?_⟩
  rw [← inv_eq_left_inv h1]
  simp only [inv_def, Ring.inverse_eq_inv']
  exact ((hd.inv₀ h0).smul hc.matrix_adjugate.continuousAt).mono_left nhdsWithin_le_nhds

/-- **Wick's rule is the integral**: for `ε → 0` the integrals of a polynomial against the damped
weight tend to that of the weight times the formal Gaussian average for `iħ q⁻¹`. -/
theorem tendsto_integral_value_mul_weight (hq : q.IsSymm) (hdet : q.det ≠ 0) (hħ : ħ ≠ 0) {G : ℂ}
    (hG : Tendsto (fun ε => ∫ x, weight q ħ ε x) (𝓝[>] 0) (𝓝 G)) (p : MvPolynomial ι ℂ) :
    Tendsto (fun ε => ∫ x, value p x * weight q ħ ε x) (𝓝[>] 0)
      (𝓝 (G * gaussianAverage ((Complex.I * ħ) • q⁻¹.map Complex.ofReal) p)) := by
  set P : Matrix ι ι ℂ := (Complex.I * ħ) • q⁻¹.map Complex.ofReal with hP
  have hPs : P.IsSymm := ((hq.inv).map _).smul _
  have hsum : ∀ f : ι → MvPolynomial ι ℂ,
      gaussianAverage P (∑ b, f b) = ∑ b, gaussianAverage P (f b) := fun f =>
    map_sum (AddMonoidHom.mk' (gaussianAverage P) (gaussianAverage_add P)) f Finset.univ
  have hsmul : ∀ (c : ℂ) (p : MvPolynomial ι ℂ), Tendsto (fun ε => ∫ x, value p x * weight q ħ ε x)
      (𝓝[>] 0) (𝓝 (G * gaussianAverage P p)) → Tendsto (fun ε => ∫ x, value (c • p) x *
        weight q ħ ε x) (𝓝[>] 0) (𝓝 (G * gaussianAverage P (c • p))) := fun c p h => by
    have h2 := h.const_mul c
    rw [gaussianAverage_smul, mul_left_comm]
    refine h2.congr fun ε => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [value, mul_assoc, smul_eval])
  have hadd : ∀ p r : MvPolynomial ι ℂ, Tendsto (fun ε => ∫ x, value p x * weight q ħ ε x)
      (𝓝[>] 0) (𝓝 (G * gaussianAverage P p)) → Tendsto (fun ε => ∫ x, value r x * weight q ħ ε x)
      (𝓝[>] 0) (𝓝 (G * gaussianAverage P r)) → Tendsto (fun ε => ∫ x, value (p + r) x *
        weight q ħ ε x) (𝓝[>] 0) (𝓝 (G * gaussianAverage P (p + r))) := fun p r hp hr => by
    rw [gaussianAverage_add, mul_add]
    refine (hp.add hr).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← integral_add (integrable_value_mul_weight q ħ hε p)
      (integrable_value_mul_weight q ħ hε r)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [value, add_mul])
  have key : ∀ (n : ℕ) (d : ι →₀ ℕ), d.degree = n →
      Tendsto (fun ε => ∫ x, value (monomial d 1) x * weight q ħ ε x) (𝓝[>] 0)
        (𝓝 (G * gaussianAverage P (monomial d 1))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      by_cases h0 : d = 0
      · have h1 : gaussianAverage P 1 = 1 := by
          rw [gaussianAverage_eq_sum P (N := 1) (by simp)]
          simp
        rw [h0, monomial_zero', C_1, h1, mul_one]
        simpa [value] using hG
      · obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp h0
        obtain ⟨e, rfl⟩ : ∃ e, d = Finsupp.single a 1 + e := ⟨d - Finsupp.single a 1,
          (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))).symm⟩
        rw [map_add, Finsupp.degree_single] at hd
        have hX : monomial (Finsupp.single a 1 + e) (1 : ℂ) = X a * monomial e 1 := by
          rw [X, monomial_mul, one_mul]
        have hb : ∀ b, Tendsto (fun ε => ∫ x, value (pderiv b (monomial e 1)) x * weight q ħ ε x)
            (𝓝[>] 0) (𝓝 (G * gaussianAverage P (pderiv b (monomial e 1)))) := fun b => by
          have h3 := Finsupp.degree_mono (tsub_le_self (a := e) (b := Finsupp.single b 1))
          rw [pderiv_monomial, one_mul, ← mul_one (e b : ℂ), ← smul_eq_mul, ← smul_monomial]
          exact hsmul _ _ (ih _ (by omega) _ rfl)
        obtain ⟨h4, h5⟩ := tendsto_inv_precision q hdet hħ
        rw [hX, gaussianAverage_X_mul P hPs, hsum, Finset.mul_sum]
        simp only [gaussianAverage_smul, mul_left_comm G]
        refine (tendsto_finsetSum Finset.univ fun b _ => ((tendsto_pi_nhds.1
          (tendsto_pi_nhds.1 h5 a) b).mul (hb b))).congr' ?_
        filter_upwards [h4, self_mem_nhdsWithin] with ε hε (hε' : 0 < ε)
        exact (integral_value_X_mul q ħ hq hε' hε a (monomial e 1)).symm
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one]]
    exact hsmul c _ (key _ d rfl)
  | add p r hp hr => exact hadd p r hp hr

end Weight

/-- **Wick's rule is the integral**, in coordinates of even degree: for `ε → 0` the integrals of a
polynomial against the damped weight tend to the Gaussian integral times the formal Gaussian average
for `iħ q⁻¹`. -/
theorem tendsto_integral_eval_mul_exp {m : ℕ} {deg : Fin m → ℤ} (hdeg : ∀ r, Even (deg r))
    {q : Matrix (Fin m) (Fin m) ℝ} (hq : q.IsSymm) (hdet : q.det ≠ 0) {ħ : ℝ} (hħ : 0 < ħ)
    (p : MvPolynomial (Fin m) ℂ) :
    Tendsto (fun ε : ℝ => ∫ x : Fin m → ℝ, p.eval (fun r => (x r : ℂ)) *
      Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ q *ᵥ x : ℝ) - ε * (x ⬝ᵥ x : ℝ))) (𝓝[>] 0)
      (𝓝 (gaussianIntegral deg q ħ *
        gaussianAverage ((Complex.I * ħ) • q⁻¹.map Complex.ofReal) p)) :=
  tendsto_integral_value_mul_weight q ħ hq hdet hħ.ne'
    (FibreIntegral.tendsto_gaussianIntegral hdeg hq hdet hħ) p

end Supplements.PolynomialWick
