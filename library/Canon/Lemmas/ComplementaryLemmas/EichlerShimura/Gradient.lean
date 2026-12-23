import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The gradient of a real function on the plane as a complex number

For a real function `w` on the plane `grad w = ∂ₓw - i ∂ᵧw`, so that `dw` is the real part of
`grad w · dz`. This is compatible with holomorphic changes of the variable.

## Main results

* `ComplementaryLemmas.EichlerShimura.grad_comp`
* `ComplementaryLemmas.EichlerShimura.integral_im_grad_mul_conj_grad`
-/

open Complex MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

/-- The gradient of a real function on the plane as the complex number `∂ₓw - i ∂ᵧw`. -/
def grad (w : ℂ → ℝ) (z : ℂ) : ℂ := ⟨fderiv ℝ w z 1, -fderiv ℝ w z I⟩

variable {w φ : ℂ → ℝ} {z a : ℂ} {U : Set ℂ}

/-- The derivative is the real part of the product with the gradient. -/
theorem fderiv_apply_eq_re (w : ℂ → ℝ) (z v : ℂ) : fderiv ℝ w z v = (grad w z * v).re := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [grad, mul_re, smul_eq_mul]
  ring

/-- The gradient is determined by the derivative. -/
theorem grad_eq_of_forall (h : ∀ v, fderiv ℝ w z v = (a * v).re) : grad w z = a := by
  apply Complex.ext <;> simp [grad, h]

/-- The chain rule for a holomorphic change of the variable. -/
theorem grad_comp {m : ℂ → ℂ} {m' : ℂ} (hw : DifferentiableAt ℝ w (m z)) (hm : HasDerivAt m m' z) :
    grad (w ∘ m) z = grad w (m z) * m' := by
  refine grad_eq_of_forall fun v ↦ ?_
  have h := hm.hasFDerivAt.restrictScalars ℝ
  rw [(hw.hasFDerivAt.comp z h).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, fderiv_apply_eq_re]
  rw [mul_assoc, mul_comm v]

/-- The gradient of the real part of a holomorphic function is the derivative. -/
theorem grad_re {F : ℂ → ℂ} {F' : ℂ} (hF : HasDerivAt F F' z) :
    grad (fun z ↦ (F z).re) z = F' := by
  refine grad_eq_of_forall fun v ↦ ?_
  have h := hF.hasFDerivAt.restrictScalars ℝ
  have h1 : HasFDerivAt (fun z ↦ (F z).re) _ z := reCLM.hasFDerivAt.comp z h
  rw [h1.fderiv]
  simp [mul_comm]

/-- The gradient of a sum. -/
theorem grad_add (hw : DifferentiableAt ℝ w z) (hφ : DifferentiableAt ℝ φ z) :
    grad (fun z ↦ w z + φ z) z = grad w z + grad φ z := by
  refine grad_eq_of_forall fun v ↦ ?_
  rw [fderiv_fun_add hw hφ, add_apply, fderiv_apply_eq_re, fderiv_apply_eq_re,
    add_mul, add_re]

/-- The gradient of a difference. -/
theorem grad_sub (hw : DifferentiableAt ℝ w z) (hφ : DifferentiableAt ℝ φ z) :
    grad (fun z ↦ w z - φ z) z = grad w z - grad φ z := by
  refine grad_eq_of_forall fun v ↦ ?_
  rw [fderiv_fun_sub hw hφ, sub_apply, fderiv_apply_eq_re, fderiv_apply_eq_re,
    sub_mul, sub_re]

/-- The gradient vanishes outside the support. -/
theorem grad_eq_zero_of_notMem_tsupport (hz : z ∉ tsupport w) : grad w z = 0 := by
  have h : fderiv ℝ w z = 0 := by
    by_contra h0
    exact hz (support_fderiv_subset ℝ h0)
  exact grad_eq_of_forall fun v ↦ by simp [h]

/-- The support of the conjugate of the gradient. -/
theorem tsupport_conj_grad_subset (w : ℂ → ℝ) :
    tsupport (fun z ↦ conj (grad w z)) ⊆ tsupport w := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport w)
  by_contra h
  exact hz (by simp [grad_eq_zero_of_notMem_tsupport h])

/-- The gradient of a smooth function is continuous. -/
theorem continuousOn_grad (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) :
    ContinuousOn (grad w) U := by
  have h := hw.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have h1 : grad w = fun z ↦ ((fderiv ℝ w z 1 : ℝ) : ℂ) - (fderiv ℝ w z I : ℝ) * I := by
    ext z
    apply Complex.ext <;> simp [grad]
  rw [h1]
  exact (continuous_ofReal.comp_continuousOn (h.clm_apply continuousOn_const)).sub
    ((continuous_ofReal.comp_continuousOn (h.clm_apply continuousOn_const)).mul continuousOn_const)

/-- A product of a function that is continuous on an open set and one with compact support in this
set is integrable. -/
theorem integrable_mul_of_tsupport_subset {𝕜 : Type*} [RCLike 𝕜] {f g : ℂ → 𝕜}
    (hf : ContinuousOn f U) (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) :
    Integrable fun z ↦ f z * g z := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport g) fun z hz ↦
    subset_tsupport g (right_ne_zero_of_mul hz)]
  exact ((hf.mono hs).mul hg.continuousOn).integrableOn_compact hc

/-- The derivative `dw` is closed: against the derivative of a function with compact support it has
integral zero. -/
theorem integral_im_grad_mul_conj_grad (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ∫ z, (grad w z * conj (grad φ z)).im = 0 := by
  have hφ' (v : ℂ) : ContDiff ℝ ∞ fun z ↦ fderiv ℝ φ z v :=
    (hφ.fderiv_right le_rfl).clm_apply contDiff_const
  have hc' (v : ℂ) : HasCompactSupport fun z ↦ fderiv ℝ φ z v := hc.fderiv_apply ℝ v
  have hs' (v : ℂ) : tsupport (fun z ↦ fderiv ℝ φ z v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hw' (v : ℂ) : ContinuousOn (fun z ↦ fderiv ℝ w z v) U :=
    (hw.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
  have hwφ (u v : ℂ) : Integrable fun z ↦ fderiv ℝ w z v * fderiv ℝ φ z u :=
    integrable_mul_of_tsupport_subset (hw' v) (hφ' u).continuous (hc' u) (hs' u)
  have key (u v : ℂ) : ∫ z, w z * fderiv ℝ (fun z ↦ fderiv ℝ φ z u) z v =
      -∫ z, fderiv ℝ w z v * fderiv ℝ φ z u := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hwφ u v) ?_ ?_ (fun z hz ↦ ?_)
      fun z _ ↦ (hφ' u).differentiable (by norm_num) z
    · refine integrable_mul_of_tsupport_subset hw.continuousOn
        (((hφ' u).continuous_fderiv (by norm_num)).clm_apply continuous_const)
        ((hc' u).fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans (hs' u))
    · exact integrable_mul_of_tsupport_subset hw.continuousOn (hφ' u).continuous (hc' u) (hs' u)
    · exact (hw.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hs' u hz))
  have hsymm (z : ℂ) : fderiv ℝ (fun z ↦ fderiv ℝ φ z I) z 1 =
      fderiv ℝ (fun z ↦ fderiv ℝ φ z 1) z I := by
    have h (u v : ℂ) : fderiv ℝ (fun z ↦ fderiv ℝ φ z u) z v = fderiv ℝ (fderiv ℝ φ) z v u := by
      have h := ((hφ.fderiv_right (m := ∞) le_rfl).differentiable (by norm_num)
        z).hasFDerivAt.clm_apply (hasFDerivAt_const u z)
      rw [h.fderiv]
      simp
    rw [h, h]
    refine (hφ.contDiffAt.isSymmSndFDerivAt ?_).eq 1 I
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have h1 := key I 1
  have h2 := key 1 I
  simp only [hsymm] at h1
  have h3 : ∀ z, (grad w z * conj (grad φ z)).im =
      fderiv ℝ w z 1 * fderiv ℝ φ z I - fderiv ℝ w z I * fderiv ℝ φ z 1 := fun z ↦ by
    simp only [grad, mul_im, conj_re, conj_im]
    ring
  simp only [h3]
  rw [integral_sub (hwφ I 1) (hwφ 1 I)]
  linarith

end ComplementaryLemmas.EichlerShimura
