/-
The equation of many-valued functions and smooth maps of the variable.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Locality
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Smooth maps of the variable

Test functions composed with a smooth map of the variable are test functions. The weak equation of a
many-valued function for them is the equation in the new variable, in which the field that is
carried to a constant one has no divergence.

## Main definitions

* `EmbeddedContact.adjugate`: the adjugate of a linear map of the plane.

## Main results

* `EmbeddedContact.IsManyValued.integral_comp_eq_zero`: the equation.
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r : ℝ} {D : Set ℂ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- The adjugate of a linear map of the plane. -/
def adjugate (L : ℂ →L[ℝ] ℂ) (v : ℂ) : ℂ :=
  ⟨(conj v * L I).im, -(conj v * L 1).im⟩

/-- The image of a vector under a linear map. -/
theorem apply_eq_re_im (L : ℂ →L[ℝ] ℂ) (u : ℂ) : L u = u.re * L 1 + u.im * L I := by
  conv_lhs => rw [← re_add_im u, ← mul_one (u.re : ℂ), ← real_smul, ← real_smul, map_add, map_smul,
    map_smul, real_smul, real_smul]

/-- The determinant of a linear map of the plane. -/
theorem det_eq_re_im (L : ℂ →L[ℝ] ℂ) : L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe]

/-- A linear map after its adjugate. -/
theorem apply_adjugate (L : ℂ →L[ℝ] ℂ) (v : ℂ) : L (adjugate L v) = L.det * v := by
  rw [apply_eq_re_im, det_eq_re_im, adjugate]
  apply Complex.ext <;> simp <;> ring

/-- A measurable family of linear maps at a measurable vector. -/
theorem measurable_linear_apply {A : ℂ → ℂ →L[ℝ] ℂ} (hA : ∀ v, Measurable fun x => A x v)
    {u : ℂ → ℂ} (hu : Measurable u) : Measurable fun x => A x (u x) := by
  simp only [apply_eq_re_im (A _) (u _)]
  have := hA 1
  have := hA I
  fun_prop

/-- The constant of an almost complex structure may grow. -/
theorem IsFibred.mono (h : IsFibred K g a c) {K₁ : ℝ} (hK : K ≤ K₁) : IsFibred K₁ g a c :=
  ⟨h.measurable_left, h.measurable_right, h.apply_apply, h.pos, fun x z => (h.norm_le x z).trans hK,
    fun x z w => (h.norm_sub_le x z w).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)),
    h.norm_sub_le_mul⟩

/-- **The equation in a new variable.** -/
theorem IsManyValued.integral_comp_eq_zero (h : IsManyValued K D g a c y y') (hD : MeasurableSet D)
    {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθD : tsupport θ ⊆ D) (hθf : ∀ w z, fderiv ℝ θ w = 0 ∨ f (F w, z) = 0) (v : ℂ) :
    ∫ w in D, θ w * ∑ i, fderiv ℝ f (F w, y w i) (fderiv ℝ F w (adjugate (fderiv ℝ F w) v),
      y' w i (adjugate (fderiv ℝ F w) v)) = 0 := by
  set u : ℂ → ℂ := fun w => adjugate (fderiv ℝ F w) v
  set S₁ : ℂ → ℝ := fun w => θ w * (conj v * fderiv ℝ F w I).im
  set S₂ : ℂ → ℝ := fun w => θ w * -(conj v * fderiv ℝ F w 1).im
  have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right le_rfl
  have hu₁ : ContDiff ℝ ∞ fun w => (conj v * fderiv ℝ F w I).im :=
    imCLM.contDiff.comp (contDiff_const.mul (hF'.clm_apply contDiff_const))
  have hu₂ : ContDiff ℝ ∞ fun w => -(conj v * fderiv ℝ F w 1).im :=
    (imCLM.contDiff.comp (contDiff_const.mul (hF'.clm_apply contDiff_const))).neg
  have hS₁ : ContDiff ℝ ∞ S₁ := hθ.mul hu₁
  have hS₂ : ContDiff ℝ ∞ S₂ := hθ.mul hu₂
  have hdiv : ∀ w z, ((fderiv ℝ S₁ w 1 + fderiv ℝ S₂ w I : ℝ) : ℂ) * f (F w, z) = 0 := fun w z => by
    have h1 : ∀ e e', fderiv ℝ (fun w => (conj v * fderiv ℝ F w e').im) w e =
        (conj v * fderiv ℝ (fderiv ℝ F) w e e').im := fun e e' => by
      have h2 : HasFDerivAt (fun w => (conj v * fderiv ℝ F w e').im) _ w :=
        imCLM.hasFDerivAt.comp w (((hF'.differentiable (by simp) w).hasFDerivAt.clm_apply
          (hasFDerivAt_const e' w)).const_mul (conj v))
      rw [h2.fderiv]
      simp
    have h2 : fderiv ℝ (fderiv ℝ F) w 1 I = fderiv ℝ (fderiv ℝ F) w I 1 :=
      (((hF.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 F).contDiffAt
        (x := w)).isSymmSndFDerivAt (by simp)).eq 1 I
    have h3 : fderiv ℝ S₁ w 1 + fderiv ℝ S₂ w I = fderiv ℝ θ w 1 * (conj v * fderiv ℝ F w I).im +
        fderiv ℝ θ w I * -(conj v * fderiv ℝ F w 1).im := by
      rw [fderiv_fun_mul (hθ.differentiable (by simp) w) (hu₁.differentiable (by simp) w),
        fderiv_fun_mul (hθ.differentiable (by simp) w) (hu₂.differentiable (by simp) w),
        fderiv_fun_neg]
      simp only [add_apply, smul_apply, neg_apply, h1, h2, smul_eq_mul]
      ring
    rcases hθf w z with h0 | h0
    · simp [h3, h0]
    · rw [h0, mul_zero]
  have hG : ∀ S : ℂ → ℝ, ContDiff ℝ ∞ S → tsupport S ⊆ tsupport θ →
      ContDiff ℝ ∞ (fun p : ℂ × ℂ => (S p.1 : ℂ) * f (F p.1, p.2)) ∧
      HasCompactSupport (fun p : ℂ × ℂ => (S p.1 : ℂ) * f (F p.1, p.2)) ∧
      tsupport (fun p : ℂ × ℂ => (S p.1 : ℂ) * f (F p.1, p.2)) ⊆ D ×ˢ univ := fun S hS hSθ => by
    refine ⟨(ofRealCLM.contDiff.comp (hS.comp contDiff_fst)).mul
      (hf.comp ((hF.comp contDiff_fst).prodMk contDiff_snd)), ?_, ?_⟩
    · refine HasCompactSupport.intro (hθc.isCompact.prod (hc.isCompact.image continuous_snd))
        fun p hp => ?_
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · rw [image_eq_zero_of_notMem_tsupport fun h => hp (hSθ h), ofReal_zero, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport (x := (F p.1, p.2)) fun h => hp ⟨_, h, rfl⟩, mul_zero]
    · have h1 : Function.support (fun p : ℂ × ℂ => (S p.1 : ℂ) * f (F p.1, p.2)) ⊆
          tsupport θ ×ˢ univ := fun p hp => ⟨hSθ (subset_tsupport _ fun h0 => hp (by simp [h0])),
            trivial⟩
      exact (closure_minimal h1 ((isClosed_tsupport θ).prod isClosed_univ)).trans
        (prod_mono hθD subset_rfl)
  have hS₁θ : tsupport S₁ ⊆ tsupport θ := tsupport_mul_subset_left
  have hS₂θ : tsupport S₂ ⊆ tsupport θ := tsupport_mul_subset_left
  obtain ⟨a1, a2, a3⟩ := hG S₁ hS₁ hS₁θ
  obtain ⟨b1, b2, b3⟩ := hG S₂ hS₂ hS₂θ
  have e1 := h.integral_eq_zero _ a1 a2 a3 1
  have e2 := h.integral_eq_zero _ b1 b2 b3 I
  obtain ⟨δ, -, he⟩ := h.exists_integral_le
  have hi : ∀ {G : ℂ × ℂ → ℂ}, ContDiff ℝ ∞ G → HasCompactSupport G → ∀ v,
      IntegrableOn (fun x => ∑ i, fderiv ℝ G (x, y x i) (v, y' x i v)) D := fun hG hGc v =>
    integrableOn_sum_fderiv hD h.measurable h.norm_le h.measurable_bound
      (fun R hR => (he 0 R hR).trans_lt ENNReal.ofReal_lt_top) hG hGc v
  have e3 := integral_add (hi a1 a2 1) (hi b1 b2 I)
  rw [e1, e2, add_zero] at e3
  rw [← e3]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : ∀ {S : ℂ → ℝ}, ContDiff ℝ ∞ S → ∀ e ζ,
      fderiv ℝ (fun p : ℂ × ℂ => (S p.1 : ℂ) * f (F p.1, p.2)) (w, y w i) (e, ζ) =
        S w * fderiv ℝ f (F w, y w i) (fderiv ℝ F w e, ζ) + fderiv ℝ S w e * f (F w, y w i) :=
    fun {S} hS e ζ => by
      have h1 : HasFDerivAt (fun p : ℂ × ℂ => (S p.1 : ℂ)) _ (w, y w i) :=
        ofRealCLM.hasFDerivAt.comp (w, y w i) (HasFDerivAt.comp (g := S) (f := Prod.fst) (w, y w i)
          (hS.differentiable (by simp) w).hasFDerivAt hasFDerivAt_fst)
      have h2 : HasFDerivAt (fun p : ℂ × ℂ => f (F p.1, p.2)) _ (w, y w i) :=
        HasFDerivAt.comp (g := f) (f := fun p : ℂ × ℂ => (F p.1, p.2)) (w, y w i)
          (hf.differentiable (by simp) (F w, y w i)).hasFDerivAt
          ((HasFDerivAt.comp (g := F) (f := Prod.fst) (w, y w i)
            (hF.differentiable (by simp) w).hasFDerivAt hasFDerivAt_fst).prodMk hasFDerivAt_snd)
      rw [(h1.fun_mul h2).fderiv]
      simp [mul_comm]
  rw [hd hS₁, hd hS₂]
  have h1 := hdiv w (y w i)
  have h2 : (fderiv ℝ F w (u w), y' w i (u w)) = (u w).re • (fderiv ℝ F w 1, y' w i 1) +
      (u w).im • (fderiv ℝ F w I, y' w i I) := by
    rw [apply_eq_re_im, apply_eq_re_im (y' w i)]
    simp
  rw [h2, map_add, map_smul, map_smul]
  simp only [u, S₁, S₂, adjugate, real_smul] at h1 ⊢
  push_cast at h1 ⊢
  linear_combination -h1

end EmbeddedContact
