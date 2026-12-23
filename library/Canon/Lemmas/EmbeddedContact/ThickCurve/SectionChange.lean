/-
The two-form of the zeros of a section in other coordinates and for other unit sections.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionForm

/-!
# Changes of coordinates and of unit sections

A section of a line bundle is a complex function once a unit section is chosen. The two-form of its
zeros does not depend on this choice, and it is natural for smooth maps.

## Main results

* `EmbeddedContact.windingForm_mul`: multiplication by a function of length one.
* `EmbeddedContact.windingForm_comp`: composition with a smooth map.
-/

open Complex Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {U : Set (ℂ × ℂ)} {w c : ℂ × ℂ → ℂ} {A A' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- The two-form of the zeros depends on the section near the point. -/
theorem windingForm_congr {w' : ℂ × ℂ → ℂ} (hw : w =ᶠ[𝓝 p] w') (hA : A =ᶠ[𝓝 p] A') :
    windingForm w A p = windingForm w' A' p := by
  rw [windingForm_eq, windingForm_eq]
  refine congrArg _ (Filter.EventuallyEq.extDeriv_eq ?_)
  filter_upwards [hw, hA, hw.fderiv (𝕜 := ℝ)] with q h1 h2 h3
  rw [sectionForm, sectionForm, h1, h2, h3]

/-- The derivative of a function of length one is an imaginary multiple. -/
theorem re_conj_mul_fderiv_eq_zero (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    (hc1 : ∀ p ∈ U, ‖c p‖ = 1) (hp : p ∈ U) (x : ℂ × ℂ) : (conj (c p) * fderiv ℝ c p x).re = 0 := by
  have h1 := ((hc.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun p => ‖c p‖ ^ 2) (0 : ℂ × ℂ →L[ℝ] ℝ) p :=
    (hasFDerivAt_const 1 p).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hp] with q hq
      rw [hc1 q hq, one_pow])
  have h3 := congrArg (fun L => L x) (h1.unique h2)
  simp at h3
  simp
  linarith

/-- The covariant derivative of a multiple of a section by a function of length one. -/
theorem covariantDeriv_mul (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (hc : ContDiffOn ℝ ∞ c U)
    (hc1 : ∀ p ∈ U, ‖c p‖ = 1)
    (hA' : ∀ p ∈ U, ∀ x, A' p x = A p x - (conj (c p) * fderiv ℝ c p x).im) (hp : p ∈ U)
    (x : ℂ × ℂ) :
    covariantDeriv A' (fun p => c p * w p) p x = c p * covariantDeriv A w p x := by
  have h1 : fderiv ℝ (fun p => c p * w p) p x = c p * fderiv ℝ w p x + w p * fderiv ℝ c p x := by
    rw [fderiv_fun_mul ((hc.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
      ((hw.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))]
    simp
  have h2 : c p * (conj (c p) * fderiv ℝ c p x) = fderiv ℝ c p x := by
    rw [← mul_assoc, mul_conj, normSq_eq_norm_sq, hc1 p hp]
    simp
  have h3 : conj (c p) * fderiv ℝ c p x = I * ((conj (c p) * fderiv ℝ c p x).im : ℝ) := by
    apply Complex.ext
    · simpa using re_conj_mul_fderiv_eq_zero hU hc hc1 hp x
    · simp
  rw [covariantDeriv, covariantDeriv, h1, hA' p hp]
  push_cast
  rw [mul_sub, ← h3]
  linear_combination -w p * h2

/-- The curvature does not depend on the unit section. -/
theorem connectionCurvature_sub (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hc : ContDiffOn ℝ ∞ c U) (hc1 : ∀ p ∈ U, ‖c p‖ = 1)
    (hA' : ∀ p ∈ U, ∀ x, A' p x = A p x - (conj (c p) * fderiv ℝ c p x).im) (hp : p ∈ U)
    (x y : ℂ × ℂ) : connectionCurvature A' p x y = connectionCurvature A p x y := by
  have hA'' : A' =ᶠ[𝓝 p] fun q => A q - imCLM.comp (conj (c q) • fderiv ℝ c q) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    ext x <;> simp [hA' q hq]
  have hc' := hc.contDiffAt (hU.mem_nhds hp)
  have h1 : fderiv ℝ (fderiv ℝ c) p x y = fderiv ℝ (fderiv ℝ c) p y x :=
    ((hc'.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq x y
  have h2 := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp p
    (hc'.differentiableAt (by simp)).hasFDerivAt).smul
    ((hc'.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 := ((hA.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.sub
    ((ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℂ ℝ imCLM).hasFDerivAt.comp p h2)
  have h4 (x : ℂ × ℂ) := re_conj_mul_fderiv_eq_zero hU hc hc1 hp x
  have h5 : (c p).re * (c p).re + (c p).im * (c p).im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hc1 p hp, one_pow]
  have h6 := h4 x
  have h7 := h4 y
  rw [connectionCurvature, (h3.congr_of_eventuallyEq hA'').fderiv, connectionCurvature]
  simp [h1] at h6 h7 ⊢
  generalize fderiv ℝ c p x = X at *
  generalize fderiv ℝ c p y = Y at *
  linear_combination 2 * (X.re * Y.im - X.im * Y.re) * h5 -
    2 * ((c p).im * X.re - (c p).re * X.im) * h7 - 2 * ((c p).re * Y.im - (c p).im * Y.re) * h6

/-- **Another unit section** gives the same two-form of the zeros. -/
theorem windingForm_mul (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U)
    (hc : ContDiffOn ℝ ∞ c U) (hc1 : ∀ p ∈ U, ‖c p‖ = 1)
    (hA' : ∀ p ∈ U, ∀ x, A' p x = A p x - (conj (c p) * fderiv ℝ c p x).im) (hp : p ∈ U) :
    windingForm (fun p => c p * w p) A' p = windingForm w A p := by
  have hA'' : ContDiffOn ℝ ∞ A' U := by
    have h1 := hc.fderiv_of_isOpen (m := ∞) hU (by simp)
    have h2 : ContDiffOn ℝ ∞ (fun p => conj (c p)) U := conjCLE.contDiff.comp_contDiffOn hc
    refine (hA.sub (contDiffOn_const.clm_comp (h2.smul h1) :
      ContDiffOn ℝ ∞ (fun q => imCLM.comp (conj (c q) • fderiv ℝ c q)) U)).congr fun q hq => ?_
    ext x <;> simp [hA' q hq]
  have h3 : ‖c p * w p‖ = ‖w p‖ := by rw [norm_mul, hc1 p hp, one_mul]
  have h4 : conj (c p) * c p = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hc1 p hp]
    simp
  ext v
  rw [← mul_right_inj' (show 2 * Real.pi ≠ 0 by positivity), show v = ![v 0, v 1] by
    ext i : 1
    fin_cases i <;> rfl, two_pi_mul_windingForm hU (hc.mul hw) hA'' hp,
    two_pi_mul_windingForm hU hw hA hp, covariantDeriv_mul hU hw hc hc1 hA' hp,
    covariantDeriv_mul hU hw hc hc1 hA' hp, connectionCurvature_sub hU hA hc hc1 hA' hp, h3,
    map_mul, mul_mul_mul_comm, h4, one_mul]

/-- **The two-form of the zeros is natural.** -/
theorem windingForm_comp {Ψ : ℂ × ℂ → ℂ × ℂ} (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) (hΨ : ContDiffAt ℝ ∞ Ψ p) (hp : Ψ p ∈ U) :
    windingForm (fun p => w (Ψ p)) (fun p => (A (Ψ p)).comp (fderiv ℝ Ψ p)) p =
      (windingForm w A (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p) := by
  let Λ := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ) (0 : Fin 1)
  have h1 : (fun q => Λ (sectionForm (fun p => w (Ψ p)) (fun p => (A (Ψ p)).comp (fderiv ℝ Ψ p)) q))
      =ᶠ[𝓝 p] fun q => (Λ (sectionForm w A (Ψ q))).compContinuousLinearMap (fderiv ℝ Ψ q) := by
    have h2 : ∀ᶠ q in 𝓝 p, Ψ q ∈ U := hΨ.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
    filter_upwards [h2, (hΨ.of_le (m := 1) (by simp)).eventually (by simp)] with q h2 h3
    have h4 : fderiv ℝ (fun p => w (Ψ p)) q = (fderiv ℝ w (Ψ q)).comp (fderiv ℝ Ψ q) :=
      fderiv_comp q ((hw.contDiffAt (hU.mem_nhds h2)).differentiableAt (by simp))
        (h3.differentiableAt (by simp))
    ext v
    change sectionForm _ _ q (v 0) = sectionForm w A (Ψ q) (fderiv ℝ Ψ q (v 0))
    rw [sectionForm_apply, sectionForm_apply, covariantDeriv, covariantDeriv, h4]
    rfl
  have h5 := (Λ.contDiff.comp_contDiffOn (contDiffOn_sectionForm hU hw hA)).contDiffAt
    (hU.mem_nhds hp)
  rw [windingForm_eq, windingForm_eq, h1.extDeriv_eq]
  exact congrArg ((2 * Real.pi)⁻¹ • ·) (extDeriv_pullback (r := 2)
    (h5.differentiableAt (by simp)) (hΨ.of_le (WithTop.coe_le_coe.2 le_top)) (by simp))

end EmbeddedContact
