import Canon.Lemmas.ComplementaryLemmas.FreeField.MassShell
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The wave functions of a real scalar field in momentum space

A test function `f` on Minkowski space has the wave function `p ↦ ∫ e^{i⟨p, x⟩} f(x) dx`, for the
Minkowski pairing `⟨p, x⟩`. It is Mathlib's Fourier transform of `f` after a linear change of
variables, hence a Schwartz function that depends continuously on `f`; translations and Lorentz
transformations of `f` act on it in the expected way.
-/

open MeasureTheory Complex
open scoped SchwartzMap FourierTransform InnerProductSpace

noncomputable section

namespace ComplementaryLemmas.FreeField

variable {n : ℕ}

/-- The linear change of variables between the momentum `p` of Minkowski space and the variable
`(-p₀, p₁, …) / 2π` of Mathlib's Fourier transform. -/
def momentumEquiv (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.piCongrRight fun i : Fin n =>
    LinearEquiv.smulOfNeZero ℝ ℝ (if (i : ℕ) = 0 then -(2 * Real.pi)⁻¹ else (2 * Real.pi)⁻¹)
      (by split_ifs <;> simp [Real.pi_ne_zero])).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin n) ℝ).symm

/-- The wave function `p ↦ ∫ e^{i⟨p, x⟩} f(x) dx` in momentum space of a test function `f`. -/
def wave : 𝓢(Fin n → ℝ, ℝ) →L[ℝ] 𝓢(Fin n → ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (momentumEquiv n) ∘L
    FourierTransform.fourierCLM ℝ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv (Fin n) ℝ) ∘L
    SchwartzMap.postcompCLM ofRealCLM

/-- The wave function of a test function is its Fourier integral for the Minkowski pairing. -/
theorem wave_apply (f : 𝓢(Fin n → ℝ, ℝ)) (p : Fin n → ℝ) :
    wave f p = ∫ x, exp (I * Minkowski.pairing n p x) * f x := by
  have h₁ : wave f p = ∫ v : EuclideanSpace ℝ (Fin n),
      exp (↑(-2 * Real.pi * ⟪v, momentumEquiv n p⟫_ℝ) * I) • ((f v.ofLp : ℝ) : ℂ) :=
    Real.fourier_eq' _ _
  rw [h₁, ← (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have : -2 * Real.pi * ⟪v, momentumEquiv n p⟫_ℝ = Minkowski.pairing n p v.ofLp := by
    rw [pairing_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₂ : (momentumEquiv n p).ofLp i =
      (if (i : ℕ) = 0 then -(2 * Real.pi)⁻¹ else (2 * Real.pi)⁻¹) * p i := rfl
    rw [h₂]
    simp only [RCLike.inner_apply, conj_trivial]
    have := Real.pi_ne_zero
    split_ifs <;> field_simp
  simp only [this, smul_eq_mul, mul_comm I]

/-- Translating a test function by `a` multiplies its wave function by the plane wave
`e^{i⟨p, a⟩}`. -/
theorem wave_compSubConstCLM (a : Fin n → ℝ) (f : 𝓢(Fin n → ℝ, ℝ)) (p : Fin n → ℝ) :
    wave (f.compSubConstCLM ℝ a) p = exp (I * Minkowski.pairing n p a) * wave f p := by
  rw [wave_apply, wave_apply, ← integral_const_mul, ← integral_add_right_eq_self _ a]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, map_add, ofReal_add, mul_add,
    Complex.exp_add]
  ring

/-- Lorentz transformations of a test function act on its wave function by the same change of
variables. -/
theorem wave_map {L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} (hL : L ∈ Lorentz.orthogonalGroup n)
    {f g : 𝓢(Fin n → ℝ, ℝ)} (h : ∀ x, g (L x) = f x) (p : Fin n → ℝ) :
    wave g (L p) = wave f p := by
  rw [wave_apply, wave_apply, ← (measurePreserving hL).integral_comp
    L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding]
  simp only [h, pairing_map hL]

end ComplementaryLemmas.FreeField
