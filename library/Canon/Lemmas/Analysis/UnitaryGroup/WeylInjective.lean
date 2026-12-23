import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.UnitaryGroup.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Faithfulness of the functional calculus under a Weyl relation

If a unitary group `U t = exp (i t A)` is turned by isometries `V s` through the phases
`exp (i s t)`, then `A` is conjugate to all its translates `A + s`, so its spectrum is the whole
line and `f ↦ f(A)` is injective on bounded continuous functions.

## Main results

* `UnitaryGroup.calculus_weyl`: `f(A) V s = V s f(A + s)`.
* `UnitaryGroup.calculus_injective_of_weyl`: the functional calculus is injective.
* `Schrodinger.nontrivial_L2_pi`: `L²(ℝ^I)` is not zero.
-/

open MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

noncomputable section

namespace UnitaryGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- An operator that turns the group by `exp (i s t)` carries `f(A + s)` to `f(A)`. -/
theorem calculus_weyl (hU : UnitaryGroup U) {S : H →L[ℂ] H} {s : ℝ}
    (hS : ∀ t, U t * S = Complex.exp ((s * t : ℝ) * Complex.I) • (S * U t)) (f : ℝ →ᵇ ℂ) :
    hU.calculus f * S = S * hU.calculus (f.compContinuous ⟨fun x => 1 * x + s, by fun_prop⟩) := by
  ext v
  rw [← hU.calculus_affine 1 s, mul_apply_eq_comp, mul_apply_eq_comp]
  refine ((hU.affine 1 s).intertwine_calculus hU S (fun t w => ?_) f v).symm
  have h := DFunLike.congr_fun (hS t) w
  simp only [mul_apply_eq_comp, smul_apply] at h
  rw [smul_apply, map_smul, one_mul, h]

/-- If isometries turn the group by every phase `exp (i s t)`, the functional calculus is
injective: the spectrum of the generator is the whole line. -/
theorem calculus_injective_of_weyl [Nontrivial H] (hU : UnitaryGroup U) {V : ℝ → H →L[ℂ] H}
    (hV : ∀ s v, ‖V s v‖ = ‖v‖)
    (h : ∀ s t, U t * V s = Complex.exp ((s * t : ℝ) * Complex.I) • (V s * U t)) :
    Function.Injective hU.calculus := by
  refine (injective_iff_map_eq_zero hU.calculus).2 fun f hf => ?_
  by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x, f x ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (BoundedContinuousFunction.ext h0)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  set μ := hU.spectralMeasure v
  have hae : ∀ s : ℝ, ∀ᵐ x ∂μ, f (1 * x + s) = 0 := fun s => by
    set g := f.compContinuous ⟨fun x => 1 * x + s, by fun_prop⟩
    have h1 : hU.calculus g v = 0 := by
      have h2 := DFunLike.congr_fun (hU.calculus_weyl (h s) f) v
      simp only [mul_apply_eq_comp, hf, _root_.zero_apply] at h2
      exact norm_eq_zero.1 (by rw [← hV s, ← h2, norm_zero])
    have h3 := hU.inner_calculus (star g * g) v
    rw [map_mul, mul_apply_eq_comp, h1, _root_.map_zero, inner_zero_right] at h3
    have h4 : ∫ x, ‖f (1 * x + s)‖ ^ 2 ∂μ = 0 := by
      refine Complex.ofReal_eq_zero.1 ?_
      rw [← integral_complex_ofReal, h3]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [g, Complex.conj_mul']
    have hi : Integrable (fun x => ‖f (1 * x + s)‖ ^ 2) μ := by
      refine Integrable.of_bound (by fun_prop) (‖f‖ ^ 2) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) 2
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).1 h4] with x hx
    simpa using hx
  have hall : ∀ᵐ x ∂μ, ∀ q : ℚ, f (1 * x + q) = 0 := ae_all_iff.2 fun q => hae q
  have hμ : μ ≠ 0 := fun h0 => by
    have := hU.measureReal_univ v
    rw [show hU.spectralMeasure v = 0 from h0] at this
    simp [eq_comm, hv] at this
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x, hx⟩ := hall.exists
  have hd : DenseRange fun q : ℚ => 1 * x + (q : ℝ) := by
    have := (Homeomorph.addLeft (1 * x)).surjective.denseRange.comp Rat.denseRange_cast
      (Homeomorph.addLeft (1 * x)).continuous
    exact this
  exact hx₀ (congr_fun (hd.equalizer f.continuous continuous_const (funext hx)) x₀)

end UnitaryGroup

/-- `L²(ℝ^I)` is not zero: the unit cube has measure one. -/
theorem Schrodinger.nontrivial_L2_pi (I : Type*) [Fintype I] : Nontrivial (Schrodinger.L2 I) := by
  set s : Set (I → ℝ) := Set.Icc (fun _ => 0) fun _ => 1
  have hs : volume s = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  refine ⟨indicatorConstLp 2 measurableSet_Icc (hs ▸ ENNReal.one_ne_top) (1 : ℂ), 0, fun h => ?_⟩
  have := congrArg norm h
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def, hs, norm_zero] at this
  simp at this

end
