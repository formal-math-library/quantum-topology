import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.CuspDecay
import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.Potential
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.PeriodLattice

/-!
# Every real closed symbol comes from a cusp form

Let `Γ` be a subgroup of finite index in `SL(2, ℤ)`. Every real closed symbol for `Γ` is the sum of
the real part of the periods `P_f(s)` of a cusp form of weight two and of a symbol
`s ↦ h s - h (s S)` for a function `h` on the cusps of `Γ`. This is the surjectivity of the map of
Eichler and Shimura. The proof is by Dirichlet's principle.

## Main results

* `ComplementaryLemmas.EichlerShimura.exists_cuspForm_re_cuspPeriod`
-/

open UpperHalfPlane hiding I
open Complex MeasureTheory Set Filter Topology ModularGroup Matrix.SpecialLinearGroup
open ComplementaryLemmas.Haberland
open scoped ContDiff ComplexConjugate MatrixGroups ENNReal Real ModularForm

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

attribute [local instance] countable_SL measurableConstSMul_SL smulInvariantMeasure_SL
  properlyDiscontinuousSMul_SL

variable {Γ : Subgroup SL(2, ℤ)} {u : SL(2, ℤ) → ℝ} {w : ℂ → ℝ} {ν : Measure ℍ} {F : ℂ → ℂ}

/-- The translate in weight two of the gradient of a function is the gradient of the translate. -/
theorem grad_slash (hw : HasPeriods Γ u w) (g : SL(2, ℤ)) (z : ℍ) :
    ((fun z : ℍ ↦ (2 * π * I)⁻¹ * grad w z) ∣[(2 : ℤ)] g) z =
      (2 * π * I)⁻¹ * grad (translate g w) z := by
  rw [ModularForm.SL_slash_apply, grad_translate (hw.differentiableAt _), ← mul_assoc, zpow_neg]
  rfl

/-- The cusp form given by a holomorphic function whose real part has constant periods and finite
energy. -/
def cuspForm [Γ.FiniteIndex] (hν : IsQuotientMeasure Γ volume ν)
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hw : HasPeriods Γ u fun z ↦ (F z).re)
    (h2 : MemLp (hgrad fun z ↦ (F z).re) 2 ν) : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun z := (2 * π * I)⁻¹ * grad (fun z ↦ (F z).re) z
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := hA
    ext z
    refine (grad_slash hw γ z).trans ?_
    have h1 := hw.hgrad_translate hγ z
    rw [hgrad, hgrad, mul_right_inj' (ofReal_ne_zero.2 z.im_pos.ne')] at h1
    rw [h1]
  holo' := by
    refine UpperHalfPlane.mdifferentiable_iff.2 (DifferentiableOn.congr
      ((hF.deriv isOpen_upperHalfPlaneSet).const_mul (2 * π * I)⁻¹) fun z hz ↦ ?_)
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    exact congrArg ((2 * π * I)⁻¹ * ·) (grad_re (hF.differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt)
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    refine fun γ _ ↦ isZeroAtImInfty_iff.2 fun ε hε ↦ ?_
    obtain ⟨A, hA⟩ := exists_norm_grad_translate_le hν hF hw h2 γ hε
    refine ⟨A, fun z hz ↦ ?_⟩
    have h1 : ‖(2 * π * I)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      refine inv_le_one_of_one_le₀ ?_
      rw [show ‖(2 : ℂ)‖ = 2 by simp]
      linarith [Real.two_le_pi]
    rw [grad_slash hw γ z, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hA z hz)

/-- The integrals of the cusp form are the differences of the given function. -/
theorem exists_eq_primitive_cuspForm [Γ.FiniteIndex] (hν : IsQuotientMeasure Γ volume ν)
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hw : HasPeriods Γ u fun z ↦ (F z).re)
    (h2 : MemLp (hgrad fun z ↦ (F z).re) 2 ν) (s : SL(2, ℤ)) :
    ∃ k, ∀ τ : ℍ, F (s • τ : ℍ) = primitive (cuspForm hν hF hw h2) s τ + k := by
  set f := cuspForm hν hF hw h2 with hf
  let f' (z : ℂ) : ℂ := 2 * π * I * f (ofComplex z)
  have h0 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have h3 (z : ℂ) (hz : 0 < z.im) : HasDerivAt F (f' z) z := by
    have h4 := (hF.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
    refine h4.congr_deriv ((grad_re h4).symm.trans ?_)
    have h5 : f (ofComplex z) = (2 * π * I)⁻¹ * grad (fun z ↦ (F z).re) (ofComplex z) := rfl
    simp only [f']
    rw [h5, mul_inv_cancel_left₀ h0, ofComplex_apply_of_im_pos hz]
  have h4 (z : ℂ) (hz : 0 < z.im) : HasDerivAt
      (fun z ↦ 2 * π * I * verticalIntegral (⇑f ∣[(2 : ℤ)] (1 : SL(2, ℤ))) z) (f' z) z := by
    have h5 := ((hasDecayingPrimitive_slash f 1).hasDerivAt hz).const_mul (2 * π * I)
    simpa only [SlashAction.slash_one] using h5
  obtain ⟨k, hk⟩ := exists_primitive_smul_eq f s 1
  refine ⟨k + (F UpperHalfPlane.I - primitive f 1 UpperHalfPlane.I), fun τ ↦ ?_⟩
  have h5 : F (s • τ : ℍ) - primitive f 1 (s • τ) =
      F UpperHalfPlane.I - primitive f 1 UpperHalfPlane.I :=
    sub_eq_sub_of_hasDerivAt h3 h4 (s • τ).im_pos UpperHalfPlane.I.im_pos
  have h6 := hk τ
  rw [one_mul] at h6
  rw [← add_assoc, ← h6]
  linear_combination h5

/-- **The map of Eichler and Shimura is surjective.** Every real closed symbol is the real part of
the periods of a cusp form of weight two, up to a function on the cusps. -/
theorem exists_cuspForm_re_cuspPeriod [Γ.FiniteIndex] {m : SL(2, ℤ) → ℝ}
    (hm : IsClosedSymbol Γ m) : ∃ (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 2)
      (h : SL(2, ℤ) → ℝ), (∀ γ ∈ Γ, ∀ s, h (γ * s) = h s) ∧ (∀ s, h (s * T) = h s) ∧
        (∀ s, h (-s) = h s) ∧ ∀ s, m s = (cuspPeriod f s).re + (h s - h (s * S)) := by
  obtain ⟨p, hT, hS⟩ := exists_potential hm
  have hneg (s : SL(2, ℤ)) : p (-s) = p s := by
    have h1 := hS (s * S)
    rw [mul_assoc, S_mul_S, mul_neg, mul_one, hS, hm.mul_S] at h1
    rw [h1]
    ring
  have hu : ∀ γ ∈ Γ, ∀ s, p (γ * s) = p s + (p γ - p 1) := fun γ hγ s ↦
    potential_mul_left hm hT hS hγ s
  obtain ⟨ν, hν⟩ := exists_isQuotientMeasure (G := Γ) (volume : Measure ℍ)
  obtain ⟨w, hw, h2⟩ := exists_hasPeriods_memLp hν hT hneg hu
  obtain ⟨F, hF, hwF, h2F⟩ := exists_hasPeriods_re hν hw h2
  set f := cuspForm hν hF hwF h2F with hf
  choose k hk using exists_eq_primitive_cuspForm hν hF hwF h2F
  have hkT (s : SL(2, ℤ)) : k (s * T) = k s := by
    have h3 := hk s (T • UpperHalfPlane.I)
    rw [← mul_smul, hk, primitive_T_smul] at h3
    exact add_left_cancel h3
  have hkS (s : SL(2, ℤ)) : k (s * S) = k s - cuspPeriod f s := by
    have h3 := hk s (S • UpperHalfPlane.I)
    rw [← mul_smul, hk, primitive_S_smul] at h3
    linear_combination h3
  have hkΓ : ∀ γ ∈ Γ, ∀ s, (k (γ * s)).re = (k s).re + (p γ - p 1) := fun γ hγ s ↦ by
    have h3 := hwF.smul γ hγ (s • UpperHalfPlane.I)
    rw [← mul_smul, hk, hk, primitive_mul_left _ (Subgroup.mem_map_of_mem (mapGL ℝ) hγ), add_re,
      add_re] at h3
    linarith
  have hkneg (s : SL(2, ℤ)) : k (-s) = k s := by
    have h1 := hkS (s * S)
    rw [mul_assoc, S_mul_S, mul_neg, mul_one, hkS, cuspPeriod_mul_S] at h1
    rw [h1]
    ring
  refine ⟨f, fun s ↦ p s - (k s).re, fun γ hγ s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · beta_reduce
    rw [hu γ hγ, hkΓ γ hγ]
    ring
  · beta_reduce
    rw [hT, hkT]
  · beta_reduce
    rw [hneg, hkneg]
  · beta_reduce
    rw [hS, hkS, sub_re]
    ring

end ComplementaryLemmas.EichlerShimura
