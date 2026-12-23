/-
Paths of linear fields to the normal form.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.Analysis.PeriodicPhase
import Canon.Lemmas.EmbeddedContact.Flat.LinearChange
import Canon.Lemmas.EmbeddedContact.Flat.NearLinear
import Canon.Lemmas.EmbeddedContact.Flat.NormalForm
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Paths to the normal form

A periodic linear field without periodic solutions is joined to its normal form by a path of such
fields.  They are the images of the field under a path of loops of linear maps of determinant one.

## Main results

* `EmbeddedContact.Flat.IsNondegenerateLoop.exists_path`: the path.
-/

open Complex Set
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {T : ℝ}

/-- Linear maps of determinant one are invertible. -/
private theorem bijective_of_det_eq_one {A : ℂ →L[ℝ] ℂ} (h : A.det = 1) : Function.Bijective A :=
  (A.toContinuousLinearEquivOfDetNeZero (h ▸ one_ne_zero)).bijective

/-- **Linear changes of coordinates** of linear fields without periodic solutions. -/
private theorem exists_fields {B : ℝ → ℂ →L[ℝ] ℂ} (hB : IsNondegenerateLoop T B)
    {V : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hV : ContDiff ℝ ∞ V) (hp : ∀ τ t, V (τ, t + T) = V (τ, t))
    (hd : ∀ p, (V p).det = 1) : ∃ C : ℝ × ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ C ∧
      (∀ τ, IsNondegenerateLoop T fun t => C (τ, t)) ∧
      ∀ p z, I * B p.2 (V p z) = fderiv ℝ V p (0, 1) z + V p (I * C p z) := by
  let V' (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ := fderiv ℝ V p (0, 1)
  let S (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ := (B p.2).comp (V p) + I • V' p
  let C (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ := ((innerSL ℝ (V p 1)).comp (S p)).smulRight 1 +
    ((innerSL ℝ (V p I)).comp (S p)).smulRight I
  have hV' : ContDiff ℝ ∞ V' := (hV.fderiv_right (by simp)).clm_apply contDiff_const
  have hS : ContDiff ℝ ∞ S := ((hB.contDiff.comp contDiff_snd).clm_comp hV).add (hV'.const_smul I)
  have hC : ContDiff ℝ ∞ C := contDiff_clm_apply_iff.2 fun z =>
    (((hV.clm_apply contDiff_const).inner ℝ (hS.clm_apply contDiff_const)).smul contDiff_const).add
    (((hV.clm_apply contDiff_const).inner ℝ (hS.clm_apply contDiff_const)).smul contDiff_const)
  have hCS (p : ℝ × ℝ) (v w : ℂ) : ⟪C p v, w⟫ = ⟪S p v, V p w⟫ := by
    have h1 : V p w = w.re • V p 1 + w.im • V p I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
    have h2 : C p v = ⟪V p 1, S p v⟫ • (1 : ℂ) + ⟪V p I, S p v⟫ • I := rfl
    rw [h1, h2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (V p 1), real_inner_comm (V p I)]
    simp [Complex.inner]
    ring
  have hVV (p : ℝ × ℝ) (v w : ℂ) : ⟪I * V p v, V p w⟫ = ⟪I * v, w⟫ := by
    rw [inner_I_mul_map, hd, one_mul]
  have hdV (τ t : ℝ) : HasDerivAt (fun t => V (τ, t)) (V' (τ, t)) t :=
    (hV.differentiable (by simp) (τ, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t τ).prodMk (hasDerivAt_id t))
  -- the maps carry the fields to the given one
  have hVC (p : ℝ × ℝ) (v : ℂ) : V p (I * C p v) = I * B p.2 (V p v) - V' p v := by
    obtain ⟨w, hw⟩ := (bijective_of_det_eq_one (hd p)).2
      (I * (V p (I * C p v) - (I * B p.2 (V p v) - V' p v)))
    have h1 : I * (I * B p.2 (V p v) - V' p v) = -S p v := by
      show _ = -(B p.2 (V p v) + I * V' p v)
      linear_combination B p.2 (V p v) * I_mul_I
    have h2 : ⟪I * (V p (I * C p v) - (I * B p.2 (V p v) - V' p v)), V p w⟫ = 0 := by
      rw [mul_sub, h1, inner_sub_left, hVV, ← mul_assoc, I_mul_I, neg_one_mul, inner_neg_left,
        inner_neg_left, hCS, sub_neg_eq_add, neg_add_cancel]
    rw [hw, inner_self_eq_zero, mul_eq_zero, or_iff_right I_ne_zero] at h2
    exact sub_eq_zero.1 h2
  refine ⟨C, hC, fun τ => ⟨hC.comp (contDiff_const.prodMk contDiff_id), fun t => ?_,
    fun t v w => ?_, fun k hk w hw h => ?_⟩, fun p z => by rw [hVC]; simp [V']⟩
  · have h1 : V' (τ, t + T) = V' (τ, t) := by
      have h2 := (hdV τ (t + T)).comp_add_const t T
      simp only [hp] at h2
      exact h2.unique (hdV τ t)
    simp only [C, S, hp, h1, hB.periodic t]
  · have h1 := ((((hdV τ t).clm_apply (hasDerivAt_const t v)).const_mul I).inner ℝ
      ((hdV τ t).clm_apply (hasDerivAt_const t w))).unique
        ((hasDerivAt_const t ⟪I * v, w⟫).congr_of_eventuallyEq (.of_forall fun t => hVV _ v w))
    simp only [map_zero, add_zero] at h1
    have h2 (v w : ℂ) : ⟪S (τ, t) v, V (τ, t) w⟫ =
        ⟪B t (V (τ, t) v), V (τ, t) w⟫ + ⟪I * V' (τ, t) v, V (τ, t) w⟫ := inner_add_left _ _ _
    have h3 (x y : ℂ) : ⟪I * x, y⟫ = -⟪I * y, x⟫ := by
      simp [Complex.inner]
      ring
    rw [h3] at h1
    rw [hCS, real_inner_comm (C (τ, t) w), hCS, h2, h2, hB.inner_right, real_inner_comm _ (V _ v)]
    linarith
  · have h1 (t : ℝ) : HasDerivAt (fun t => V (τ, t) (w t)) (I * B t (V (τ, t) (w t))) t := by
      refine ((hdV τ t).clm_apply (hw t)).congr_deriv ?_
      rw [hVC]
      ring
    have h2 (t : ℝ) : V (τ, t + k * T) = V (τ, t) :=
      (show Function.Periodic (fun t => V (τ, t)) T from hp τ).nat_mul k t
    have h3 := hB.eq_zero k hk _ h1 fun t => by rw [h2, h]
    exact funext fun t => (bijective_of_det_eq_one (hd (τ, t))).1
      ((congrFun h3 t).trans (map_zero _).symm)

/-- The determinant of a linear map by its complex linear and its antilinear part. -/
private theorem det_eq_sub {A : ℂ →L[ℝ] ℂ} {a b : ℂ} (h : ∀ z, A z = a * z + b * conj z) :
    A.det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [det_eq_inner, h, h, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp [Complex.inner]
  ring

private theorem conj_exp_neg (k : ℤ) (t T : ℝ) : conj (exp (-(2 * Real.pi * k * t / T * I))) =
    exp (2 * Real.pi * k * t / T * I) := by
  rw [← exp_conj]
  simp [map_ofNat]

/-- **Loops of linear maps of determinant one** deform to rotations with constant speed. -/
private theorem exists_loops (hT : 0 < T) {U : ℝ → ℂ →L[ℝ] ℂ} (hU : ContDiff ℝ ∞ U)
    (hp : Function.Periodic U T) (hd : ∀ t, (U t).det = 1) :
    ∃ (k : ℤ) (V : ℝ × ℝ → ℂ →L[ℝ] ℂ), ContDiff ℝ ∞ V ∧ (∀ τ t, V (τ, t + T) = V (τ, t)) ∧
      (∀ p, (V p).det = 1) ∧ (∀ t z, V (0, t) z = z) ∧
        ∀ t z, V (1, t) z = U t (exp (-(2 * Real.pi * k * t / T * I)) * z) := by
  let a (t : ℝ) : ℂ := (U t 1 - I * U t I) / 2
  let b (t : ℝ) : ℂ := (U t 1 + I * U t I) / 2
  have ha : ContDiff ℝ ∞ a := by fun_prop
  have hb : ContDiff ℝ ∞ b := by fun_prop
  have hab (t : ℝ) (z : ℂ) : U t z = a t * z + b t * conj z := by
    have h1 : U t z = z.re • U t 1 + z.im • U t I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
    conv_rhs => rw [← re_add_im z]
    rw [h1]
    simp only [a, b, map_add, map_mul, conj_ofReal, conj_I, real_smul]
    linear_combination (z.im : ℂ) * U t I * I_mul_I
  have hn (t : ℝ) : ‖a t‖ ^ 2 = 1 + ‖b t‖ ^ 2 := by
    linarith [det_eq_sub (hab t), hd t]
  have ha0 (t : ℝ) : a t ≠ 0 := fun h => by
    have h1 := hn t
    rw [h, norm_zero] at h1
    nlinarith [sq_nonneg ‖b t‖]
  -- the angle of the complex linear part
  obtain ⟨θ, hθ, hθa, -⟩ := PeriodicPhase.exists_phase isOpen_univ convex_univ
    (h := fun t => ‖a t‖⁻¹ • a t) (((ha.norm ℝ ha0).inv fun t => norm_ne_zero_iff.2 (ha0 t)).smul
      ha).contDiffOn fun t _ => by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (ha0 t))]
  rw [contDiffOn_univ] at hθ
  have haθ (t : ℝ) : a t = ‖a t‖ * exp (θ t * I) := by
    rw [← hθa t (mem_univ t), real_smul, ofReal_inv, mul_inv_cancel_left₀]
    exact ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha0 t))
  obtain ⟨k, hk⟩ := PeriodicPhase.exists_period isPreconnected_univ (l := T)
    hθ.continuous.continuousOn (hθ.continuous.comp (continuous_add_const T)).continuousOn
      fun t _ => by
      rw [← hθa _ (mem_univ _), ← hθa _ (mem_univ _)]
      simp only [a, hp t]
  let φ (t : ℝ) : ℝ := θ t - 2 * Real.pi * k * t / T
  have hφ : ContDiff ℝ ∞ φ := hθ.sub (by fun_prop)
  have hφp (t : ℝ) : φ (t + T) = φ t := by
    simp only [φ, hk t (mem_univ t)]
    field_simp
    ring
  let c (t : ℝ) : ℂ := b t * exp (2 * Real.pi * k * t / T * I) * exp (-(φ t * I))
  have hof : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := ofRealCLM.contDiff
  have hc : ContDiff ℝ ∞ c := (hb.mul (by fun_prop)).mul
    (((ofRealCLM.contDiff.comp hφ).mul contDiff_const).neg.cexp)
  have hcp (t : ℝ) : c (t + T) = c t := by
    have h1 : exp (2 * Real.pi * k * (t + T : ℝ) / T * I) = exp (2 * Real.pi * k * t / T * I) := by
      refine exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
      have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
      push_cast
      field_simp
    simp only [c, h1, hφp, b, hp t]
  have hcb (t : ℝ) : ‖c t‖ = ‖b t‖ := by
    have h1 : ‖exp (2 * Real.pi * k * t / T * I)‖ = 1 := by
      exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * k * t / T)
    have h2 : ‖exp (-(φ t * I))‖ = 1 := by
      rw [exp_neg, norm_inv, norm_exp_ofReal_mul_I, inv_one]
    rw [norm_mul, norm_mul, h1, h2, mul_one, mul_one]
  let χ (τ : ℝ) : ℝ := Real.smoothTransition τ
  let r (p : ℝ × ℝ) : ℝ := √(1 + χ p.1 ^ 2 * ‖c p.2‖ ^ 2)
  let e (p : ℝ × ℝ) : ℂ := exp ((χ p.1 * φ p.2 : ℝ) * I)
  have hχ : ContDiff ℝ ∞ fun p : ℝ × ℝ => χ p.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  have he : ContDiff ℝ ∞ e :=
    ((ofRealCLM.contDiff.comp (hχ.mul (hφ.comp contDiff_snd))).mul contDiff_const).cexp
  have hr : ContDiff ℝ ∞ r := (contDiff_const.add ((hχ.pow 2).mul
    ((hc.comp contDiff_snd).norm_sq ℝ))).sqrt fun p => by positivity
  refine ⟨k, fun p => (e p * r p) • .id ℝ ℂ + (e p * χ p.1 * c p.2) • (conjCLE : ℂ →L[ℝ] ℂ),
    ?_, fun τ t => ?_, fun p => ?_, fun t z => ?_, fun t z => ?_⟩
  · exact ((he.mul (ofRealCLM.contDiff.comp hr)).smul contDiff_const).add
      (((he.mul (ofRealCLM.contDiff.comp hχ)).mul (hc.comp contDiff_snd)).smul contDiff_const)
  · simp only [e, r, hφp, hcp]
  · rw [det_eq_sub (a := e p * r p) (b := e p * χ p.1 * c p.2) fun z => rfl, norm_mul, norm_mul,
      norm_mul, norm_exp_ofReal_mul_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      one_mul, one_mul, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by positivity), add_sub_cancel_right]
  · show e (0, t) * r (0, t) * z + e (0, t) * χ 0 * c t * conj z = z
    simp [e, r, χ]
  · have h1 : χ 1 = 1 := Real.smoothTransition.one
    have h2 : r (1, t) = ‖a t‖ := by
      simp only [r, h1, hcb, one_pow, one_mul]
      rw [← hn, Real.sqrt_sq (norm_nonneg _)]
    have h3 : e (1, t) = exp (θ t * I) * exp (-(2 * Real.pi * k * t / T * I)) := by
      simp only [e, h1, φ, one_mul]
      rw [← exp_add]
      push_cast
      ring_nf
    have h4 : e (1, t) * exp (-(φ t * I)) = 1 := by
      simp only [e, h1, one_mul]
      rw [← exp_add, add_neg_cancel, exp_zero]
    have h5 := haθ t
    show e (1, t) * r (1, t) * z + e (1, t) * χ 1 * c t * conj z = _
    rw [hab, h2, h1, map_mul, conj_exp_neg, ofReal_one]
    simp only [c]
    linear_combination ‖a t‖ * z * h3 + b t * exp (2 * Real.pi * k * t / T * I) * conj z * h4 -
      exp (-(2 * Real.pi * k * t / T * I)) * z * h5

/-- **A path to the normal form** along which all return maps are conjugate. -/
theorem IsNondegenerateLoop.exists_path {T : ℝ} (hT : 0 < T) {B : ℝ → ℂ →L[ℝ] ℂ}
    (hB : IsNondegenerateLoop T B) : ∃ C : ℝ × ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ C ∧
      (∀ τ, IsNondegenerateLoop T fun t => C (τ, t)) ∧ (∀ t, C (0, t) = B t) ∧
      IsNormalForm T fun t => C (1, t) := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := LinearEquationLine.exists_solution (hB.contDiff.continuous.const_smul I)
  have hΦ' (v : ℂ) (t : ℝ) : HasDerivAt (fun t => Φ t v) (I * B t (Φ t v)) t := by
    simpa using (hΦ t).clm_apply (hasDerivAt_const t v)
  obtain ⟨U, hU, hp, hd, B', hB', hUB⟩ := exists_isNormalForm hT hB.contDiff hB.periodic
    hB.inner_right hΦ0 hΦ fun k hk v hv => by
      have h1 := hB.eq_zero_of_apply_eq hT (hΦ' v) hk (by simpa [hΦ0] using hv)
      simpa [hΦ0] using h1
  obtain ⟨k, V, hV, hVp, hVd, hV0, hV1⟩ := exists_loops hT hU hp hd
  obtain ⟨C, hC, hC', h⟩ := exists_fields hB hV hVp hVd
  have hdV (τ t : ℝ) (z : ℂ) : HasDerivAt (fun t => V (τ, t) z) (fderiv ℝ V (τ, t) (0, 1) z) t := by
    have h1 := (hV.differentiable (by simp) (τ, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t τ).prodMk (hasDerivAt_id t))
    simpa using h1.clm_apply (hasDerivAt_const t z)
  refine ⟨C, hC, hC', fun t => ContinuousLinearMap.ext fun z => ?_, ?_⟩
  · have h1 := h (0, t) z
    have h2 := hdV 0 t z
    simp only [hV0] at h1 h2
    rw [h2.unique (hasDerivAt_const t z), zero_add] at h1
    exact (mul_left_cancel₀ I_ne_zero h1).symm
  have h1 (t : ℝ) (z : ℂ) : I * B' t (exp (-(2 * Real.pi * k * t / T * I)) * z) =
      exp (-(2 * Real.pi * k * t / T * I)) * (I * C (1, t) z - 2 * Real.pi * k / T * I * z) := by
    have h2 : HasDerivAt (fun t : ℝ => exp (-(2 * Real.pi * k * t / T * I)) * z)
        (exp (-(2 * Real.pi * k * t / T * I)) * -(2 * Real.pi * k / T * I) * z) t :=
      (((((hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi * k : ℂ)).div_const
        (T : ℂ)).mul_const I).neg.cexp.mul_const z).congr_deriv (by simp)
    have h3 := (hdV 1 t z).unique ((((hU.differentiable (by simp) t).hasDerivAt).clm_apply
      h2).congr_of_eventuallyEq (.of_forall fun t => hV1 t z))
    have h4 := h (1, t) z
    rw [h3, hV1, hV1, hUB, add_assoc, add_right_inj, ← map_add] at h4
    rw [(bijective_of_det_eq_one (hd t)).1 h4]
    ring
  have h2 (t : ℝ) : exp (-(2 * Real.pi * k * t / T * I)) ≠ 0 := exp_ne_zero _
  rcases hB' with ⟨ν, hν⟩ | ⟨k', l, hl, hk'⟩
  · refine .inl ⟨ν + 2 * Real.pi * k / T, fun t z => ?_⟩
    have h3 := h1 t z
    rw [hν] at h3
    refine mul_left_cancel₀ (mul_ne_zero (h2 t) I_ne_zero) ?_
    push_cast
    linear_combination -h3
  · refine .inr ⟨k' + 2 * k, l, hl, fun t z => mul_left_cancel₀ (h2 t) ?_⟩
    have h3 := h1 t z
    have h4 : exp (-(2 * Real.pi * k * t / T * I)) *
        exp (2 * Real.pi * (k' + 2 * k : ℤ) * t / T * I) =
          exp (2 * Real.pi * k' * t / T * I) * exp (2 * Real.pi * k * t / T * I) := by
      rw [← exp_add, ← exp_add]
      push_cast
      ring_nf
    rw [hk', map_mul, conj_exp_neg] at h3
    push_cast at h3 h4 ⊢
    linear_combination -h3 - l * conj z * h4

end EmbeddedContact.Flat
