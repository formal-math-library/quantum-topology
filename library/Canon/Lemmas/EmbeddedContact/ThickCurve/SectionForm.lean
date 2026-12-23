/-
The closed two-form of the zeros of a section of a line bundle.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.EmbeddedContact.ThickCurve.VortexSection
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The two-form of the zeros of a section

The two-form of the zeros of a section `w` is the curvature with the other sign where `w` is small,
and zero where `w` is long. In between the Jacobian of `w` contributes.

## Main definition

* `EmbeddedContact.sectionForm w A`: the one-form of which it is the exterior derivative.

## Main results

* `EmbeddedContact.windingForm_apply`: the exterior derivative in terms of partial derivatives.
* `EmbeddedContact.two_pi_mul_windingForm`: the explicit formula.
-/

open Complex Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

/-- The product of `t` and the inverse of `t`, cut off. -/
theorem mul_cutInverse (t : ℝ) : t * cutInverse t = Real.smoothTransition (8 * t - 5) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_mul, Real.smoothTransition.zero_of_nonpos (by norm_num)]
  · exact mul_div_cancel₀ _ ht

theorem contDiff_cutInverse : ContDiff ℝ ∞ cutInverse := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge t (5 / 8) with ht | ht
  · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    rw [cutInverse, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]
  · exact ((Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt).div contDiffAt_id
      (by positivity)

variable {U : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- The derivative of the phase of a section where it is long, cut off near the zeros, minus the
connection. -/
def sectionForm (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  cutInverse (‖w p‖ ^ 2) • imCLM.comp (conj (w p) •
    (fderiv ℝ w p + (I * w p) • ofRealCLM.comp (A p))) - A p

theorem sectionForm_apply (x : ℂ × ℂ) : sectionForm w A p x =
    cutInverse (‖w p‖ ^ 2) * (conj (w p) * covariantDeriv A w p x).im - A p x := by
  simp [sectionForm, covariantDeriv]
  ring

theorem contDiffOn_sectionForm (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (sectionForm w A) U := by
  have h1 := hw.fderiv_of_isOpen (m := ∞) hU (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun p => conj (w p)) U := conjCLE.contDiff.comp_contDiffOn hw
  have h3 : ContDiffOn ℝ ∞ (fun p => cutInverse (‖w p‖ ^ 2)) U :=
    contDiff_cutInverse.comp_contDiffOn (ContDiffOn.norm_sq ℝ hw)
  exact (h3.smul (contDiffOn_const.clm_comp (h2.smul (h1.add
    ((contDiffOn_const.mul hw).smul (contDiffOn_const.clm_comp hA)))))).sub hA

/-- The two-form of the zeros is the exterior derivative. -/
theorem windingForm_eq (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) :
    windingForm w A p = (2 * Real.pi)⁻¹ • extDeriv (fun q =>
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ) (0 : Fin 1)
        (sectionForm w A q)) p :=
  rfl

/-- The two-form of the zeros is smooth. -/
theorem contDiffOn_windingForm (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (windingForm w A) U := by
  have h1 := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp_contDiffOn (contDiffOn_sectionForm hU hw hA)
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℂ × ℂ) ℝ).contDiff.comp_contDiffOn
    (h1.fderiv_of_isOpen (m := ∞) hU (by simp))).const_smul (2 * Real.pi)⁻¹

/-- The two-form of the zeros is closed. -/
theorem extDeriv_windingForm (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) (hp : p ∈ U) : extDeriv (windingForm w A) p = 0 := by
  have h1 := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp_contDiffOn (contDiffOn_sectionForm hU hw hA)
  have h2 := extDeriv_extDeriv_apply (r := 2) ((h1.contDiffAt (hU.mem_nhds hp)).of_le
    (WithTop.coe_le_coe.2 le_top)) (by simp)
  exact (extDeriv_smul (2 * Real.pi)⁻¹ _).trans ((congrArg _ h2).trans (smul_zero _))

/-- The two-form of the zeros in terms of partial derivatives. -/
theorem windingForm_apply (h : DifferentiableAt ℝ (sectionForm w A) p) (x y : ℂ × ℂ) :
    2 * Real.pi * windingForm w A p ![x, y] =
      fderiv ℝ (sectionForm w A) p x y - fderiv ℝ (sectionForm w A) p y x := by
  let Λ := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv
  have h1 : HasFDerivAt (fun q => Λ (sectionForm w A q)) _ p := Λ.hasFDerivAt.comp p h.hasFDerivAt
  have h2 (m : Fin 1 → ℂ × ℂ) (v : ℂ × ℂ) : fderiv ℝ (fun q => Λ (sectionForm w A q) m) p v =
      fderiv ℝ (sectionForm w A) p v (m 0) := by
    change fderiv ℝ (fun q => sectionForm w A q (m 0)) p v = _
    rw [fderiv_clm_apply h (differentiableAt_const _)]
    simp
  have h3 : extDeriv (fun q => Λ (sectionForm w A q)) p ![x, y] =
      fderiv ℝ (sectionForm w A) p x y - fderiv ℝ (sectionForm w A) p y x := by
    rw [extDeriv_apply h1.differentiableAt, Fin.sum_univ_two, h2, h2]
    simp [Fin.removeNth, sub_eq_add_neg]
  rw [windingForm_eq]
  change 2 * Real.pi * ((2 * Real.pi)⁻¹ * _) = _
  rw [mul_inv_cancel_left₀ (by positivity)]
  exact h3

theorem deriv_cutInverse (t : ℝ) :
    cutInverse t + t * deriv cutInverse t = 8 * deriv Real.smoothTransition (8 * t - 5) := by
  have h1 := (hasDerivAt_id' t).mul (contDiff_cutInverse.differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun t => Real.smoothTransition (8 * t - 5))
      (8 * deriv Real.smoothTransition (8 * t - 5)) t := by
    have h3 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (8 * t - 5)
    simpa [Function.comp_def, mul_comm] using
      h3.hasDerivAt.comp t (((hasDerivAt_id' t).const_mul 8).sub_const 5)
  simp only [← mul_cutInverse] at h2
  rw [← h1.unique h2, one_mul]

/-- The derivative of a function along a line. -/
private theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ × ℂ → F} (hf : DifferentiableAt ℝ f p) (x : ℂ × ℂ) :
    HasDerivAt (fun t : ℝ => f (p + t • x)) (fderiv ℝ f p x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add p
  exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hf.hasFDerivAt h1 (by simp)

/-- The derivative of the one-form of a section. -/
private theorem fderiv_sectionForm (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) (hp : p ∈ U) (x y : ℂ × ℂ) : fderiv ℝ (sectionForm w A) p x y =
      deriv cutInverse (‖w p‖ ^ 2) * (2 * (conj (w p) * fderiv ℝ w p x).re) *
          (conj (w p) * covariantDeriv A w p y).im +
        cutInverse (‖w p‖ ^ 2) * (conj (fderiv ℝ w p x) * covariantDeriv A w p y +
          conj (w p) * (fderiv ℝ (fderiv ℝ w) p x y +
            I * (fderiv ℝ A p x y * w p + A p y * fderiv ℝ w p x))).im -
        fderiv ℝ A p x y := by
  have hw' := hw.contDiffAt (hU.mem_nhds hp)
  have h1 := hasDerivAt_line (hw'.differentiableAt (by simp)) x
  have h2 := hasDerivAt_line ((hw'.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) x
  have h3 := hasDerivAt_line ((hA.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)) x
  have h4 := hasDerivAt_line (((contDiffOn_sectionForm hU hw hA).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)) x
  replace h2 := h2.clm_apply (hasDerivAt_const 0 y)
  replace h3 := h3.clm_apply (hasDerivAt_const 0 y)
  replace h4 := h4.clm_apply (hasDerivAt_const 0 y)
  simp only [map_zero, add_zero] at h2 h3 h4
  refine h4.unique ?_
  simp only [sectionForm_apply, covariantDeriv]
  have h5 := HasDerivAt.norm_sq h1
  have h6 := ((contDiff_cutInverse.differentiable (by simp) _).hasDerivAt).comp 0 h5
  have h7 := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1
  have h8 := h7.mul (h2.add ((h3.ofReal_comp.const_mul I).mul h1))
  have h9 := (h6.mul (imCLM.hasFDerivAt.comp_hasDerivAt 0 h8)).sub h3
  refine h9.congr_deriv ?_
  simp
  ring

/-- **The two-form of the zeros** of a section: the Jacobian of the section and its curvature. -/
theorem two_pi_mul_windingForm (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U)
    (hp : p ∈ U) (x y : ℂ × ℂ) : 2 * Real.pi * windingForm w A p ![x, y] =
      16 * deriv Real.smoothTransition (8 * ‖w p‖ ^ 2 - 5) *
          (conj (covariantDeriv A w p x) * covariantDeriv A w p y).im -
        (1 - Real.smoothTransition (8 * ‖w p‖ ^ 2 - 5)) * connectionCurvature A p x y := by
  have h1 : fderiv ℝ (fderiv ℝ w) p x y = fderiv ℝ (fderiv ℝ w) p y x :=
    (((hw.contDiffAt (hU.mem_nhds hp)).of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq x y
  have h2 : ‖w p‖ ^ 2 = (w p).re * (w p).re + (w p).im * (w p).im := by
    rw [← normSq_eq_norm_sq, normSq_apply]
  rw [windingForm_apply (((contDiffOn_sectionForm hU hw hA).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)), fderiv_sectionForm hU hw hA hp,
    fderiv_sectionForm hU hw hA hp, h1, ← mul_cutInverse,
    show (16 : ℝ) = 2 * 8 by norm_num, mul_assoc 2, ← deriv_cutInverse, connectionCurvature]
  generalize deriv cutInverse (‖w p‖ ^ 2) = c'
  generalize cutInverse (‖w p‖ ^ 2) = c
  rw [h2]
  simp [covariantDeriv]
  ring

/-- The two-form of the zeros vanishes where the section is long. -/
theorem windingForm_eq_zero (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U)
    (hp : p ∈ U) (h : 3 / 4 ≤ ‖w p‖ ^ 2) : windingForm w A p = 0 := by
  refine ContinuousAlternatingMap.ext fun m => ?_
  have e : m = ![m 0, m 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h2 := two_pi_mul_windingForm hU hw hA hp (m 0) (m 1)
  rw [← e, Real.deriv_smoothTransition_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_zero, zero_mul, sub_self, zero_mul,
    sub_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by positivity)

end EmbeddedContact
