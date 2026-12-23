import Canon.AlgebraicTopology.TQFT.TopologicalOrder.EnergyCurrent.CanonicalForm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Matrix ManyBodyQuantumSystem

noncomputable section

namespace ManyBodyQuantumSystem.CanonicalFormSanity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At `τ = 1` the Matsubara average is the equal-time average of the reversed product:
`⟨A(1)B(0)⟩ = ⟨BA⟩`. -/
theorem matsubaraCorrelator_one (H A B : Matrix n n ℂ) :
    matsubaraCorrelator H A B 1 = thermalAverage H (B * A) := by
  simp only [matsubaraCorrelator, thermalAverage, gibbsState, sub_self, zero_smul, one_smul,
    neg_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    partitionFunction]
  rw [trace_mul_cycle, trace_mul_comm (NormedSpace.exp (-H))]

/-- The identity has no connected correlations: `⟨⟨1(τ)B(0)⟩⟩ = 0` whenever `Z ≠ 0`. -/
theorem truncatedMatsubaraCorrelator_one_left (H B : Matrix n n ℂ)
    (hZ : partitionFunction H ≠ 0) (τ : ℝ) : truncatedMatsubaraCorrelator H 1 B τ = 0 := by
  have hE : NormedSpace.exp (-((1 - τ) • H)) * NormedSpace.exp (-(τ • H)) =
      NormedSpace.exp (-H) := by
    rw [← Matrix.exp_add_of_commute _ _
      (((Commute.refl H).smul_left (1 - τ)).smul_right τ).neg_left.neg_right]
    congr 1
    rw [sub_smul, one_smul]
    abel
  simp only [truncatedMatsubaraCorrelator, matsubaraCorrelator, Matrix.mul_one, hE,
    thermalAverage, gibbsState, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [show trace (NormedSpace.exp (-H)) = partitionFunction H from rfl, inv_mul_cancel₀ hZ,
    one_mul, sub_self]

/-- The identity does not respond: `μ(1, B, C) = 0` whenever `Z ≠ 0`. -/
theorem matsubaraMu_one_left (H B C : Matrix n n ℂ) (hZ : partitionFunction H ≠ 0) :
    matsubaraMu H 1 B C = 0 := by
  simp [matsubaraMu, truncatedMatsubaraCorrelator_one_left H _ hZ]

/-- `μ(0, B, C) = 0`. -/
theorem matsubaraMu_zero_left (H B C : Matrix n n ℂ) : matsubaraMu H 0 B C = 0 := by
  simp [matsubaraMu, truncatedMatsubaraCorrelator, matsubaraCorrelator, thermalAverage]

/-- `μ(A, B, C)` is antisymmetric in `B, C`. -/
theorem matsubaraMu_swap (H A B C : Matrix n n ℂ) :
    matsubaraMu H A C B = -matsubaraMu H A B C := by
  have hW : C * B - B * C = -(B * C - C * B) := (neg_sub _ _).symm
  have hneg : ∀ (W : Matrix n n ℂ) (τ : ℝ),
      truncatedMatsubaraCorrelator H A (-W) τ = -truncatedMatsubaraCorrelator H A W τ := by
    intro W τ
    simp only [truncatedMatsubaraCorrelator, matsubaraCorrelator, thermalAverage,
      Matrix.mul_neg, trace_neg]
    ring
  simp only [matsubaraMu, hW, hneg, intervalIntegral.integral_neg, mul_neg]

/-- `g(A, B, C)` is antisymmetric under exchanging `(B, dB)` and `(C, dC)`. -/
theorem canonicalOneFormTerm_swap (H A B C dA dB dC : Matrix n n ℂ) :
    canonicalOneFormTerm H A C B dA dC dB = -canonicalOneFormTerm H A B C dA dB dC := by
  rw [canonicalOneFormTerm, canonicalOneFormTerm, matsubaraMu_swap H dA B C,
    matsubaraMu_swap H dC A B, matsubaraMu_swap H dB C A]
  ring

/-- `g_{kjl} = -g_{jkl}`. -/
theorem canonicalOneForm_swap_left {ι : Type*} [Fintype ι] (h δh : ι → Matrix n n ℂ)
    (j k l : ι) : canonicalOneForm h δh k j l = -canonicalOneForm h δh j k l := by
  simp only [canonicalOneForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← canonicalOneFormTerm_swap]
  simp only [canonicalOneFormTerm]
  ring

/-- `g_{jlk} = -g_{jkl}`. -/
theorem canonicalOneForm_swap_right {ι : Type*} [Fintype ι] (h δh : ι → Matrix n n ℂ)
    (j k l : ι) : canonicalOneForm h δh j l k = -canonicalOneForm h δh j k l := by
  simp only [canonicalOneForm, LinearMap.coe_mk, AddHom.coe_mk]
  exact canonicalOneFormTerm_swap _ _ _ _ _ _ _

/-- The two-level Hamiltonian `diag(0, log 2)`. -/
def D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, (Real.log 2 : ℂ)]

/-- The matrix unit `e₀₁`. -/
def e01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The matrix unit `e₁₀`. -/
def e10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- `e^{-sD} = diag(1, e^{-s log 2})`. -/
theorem exp_smul_D (s : ℝ) :
    NormedSpace.exp (-(s • D)) = diagonal ![1, Complex.exp (-(Real.log 2 : ℂ) * s)] := by
  rw [D, ← diagonal_smul, diagonal_neg, exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp [← Complex.exp_eq_exp_ℂ, mul_comm]

/-- `e^{log 2} = 2` in `ℂ`. -/
theorem exp_log_two : Complex.exp (Real.log 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_exp, Real.exp_log two_pos]
  norm_num

/-- `e^{-D} = diag(1, 1/2)`. -/
theorem exp_neg_D : NormedSpace.exp (-D) = diagonal ![1, 1 / 2] := by
  have h := exp_smul_D 1
  rw [one_smul] at h
  rw [h]
  simp [Complex.exp_neg, Complex.exp_log two_ne_zero]

/-- `Z = 1 + 1/2 = 3/2` for `D`. -/
theorem partitionFunction_D : partitionFunction D = 3 / 2 := by
  rw [partitionFunction, exp_neg_D, trace_diagonal, Fin.sum_univ_two]
  norm_num

/-- `⟨e₀₁(τ)e₁₀(0)⟩ = (2/3) 2^{-τ}` for `diag(0, log 2)`. -/
theorem matsubaraCorrelator_D (τ : ℝ) :
    matsubaraCorrelator D e01 e10 τ = 2 / 3 * Complex.exp (-(Real.log 2 : ℂ) * τ) := by
  rw [matsubaraCorrelator, partitionFunction_D, exp_smul_D, exp_smul_D]
  simp [e01, e10, trace, mul_apply, Fin.sum_univ_two, diagonal_apply]

/-- The Gibbs state of `D` is `diag(2/3, 1/3)`. -/
theorem thermalAverage_D (X : Matrix (Fin 2) (Fin 2) ℂ) :
    thermalAverage D X = 2 / 3 * X 0 0 + 1 / 3 * X 1 1 := by
  simp [thermalAverage, gibbsState, partitionFunction_D, exp_neg_D, trace, mul_apply,
    Fin.sum_univ_two, diagonal_apply]
  ring

/-- `μ(e₀₁, e₁₀, D) = -i/3 = -i⟨[e₀₁, e₁₀]⟩` for `D = diag(0, log 2)` (the identity
`μ(X, Y, H) = -i⟨[X, Y]⟩` of the source, in this instance). -/
theorem matsubaraMu_D : matsubaraMu D e01 e10 D = -Complex.I / 3 := by
  have hL : (Real.log 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos one_lt_two).ne'
  have hpt : ∀ τ : ℝ, truncatedMatsubaraCorrelator D e01 (e10 * D - D * e10) τ =
      -(Real.log 2 : ℂ) * (2 / 3) * Complex.exp (-(Real.log 2 : ℂ) * τ) := by
    intro τ
    rw [truncatedMatsubaraCorrelator, matsubaraCorrelator, partitionFunction_D, exp_smul_D,
      exp_smul_D, thermalAverage_D]
    simp [e01, e10, D, trace, mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul_diagonal]
    ring
  simp only [matsubaraMu, hpt, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (neg_ne_zero.mpr hL)]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero,
    Complex.exp_neg, exp_log_two]
  field_simp
  ring_nf

/-- `f(e₀₁, e₁₀) = ⟨-i[e₀₁, e₁₀]⟩ = -i/3` for `diag(0, log 2)`. -/
theorem thermalCurrent_D : thermalCurrent D e01 e10 = -Complex.I / 3 := by
  rw [thermalCurrent, thermalAverage_D]
  simp [e01, e10]
  ring

/-- `∂g = df` in an instance: with `H = D` fixed (`dH = 0`), `B = e₀₁` moving with `dB = e₀₁`
and `C = e₁₀` fixed, `g(H, B, C) = f(dB, C)`. -/
theorem canonicalOneFormTerm_D :
    canonicalOneFormTerm D D e01 e10 0 e01 0 = thermalCurrent D e01 e10 := by
  rw [canonicalOneFormTerm, matsubaraMu_zero_left, matsubaraMu_zero_left, matsubaraMu_D,
    thermalCurrent_D]
  ring

/-- For the decomposition `D = D + (-e₁₀) + e₁₀` and the tangent `δh = (0, e₀₁, 0)`,
`g_{201} = μ(e₀₁, e₁₀, D) = -i/3`, the functional being taken in the Gibbs state of the total
Hamiltonian `D`. -/
theorem canonicalOneForm_D :
    canonicalOneForm ![D, -e10, e10] ![0, e01, 0] 2 0 1 = -Complex.I / 3 := by
  have hH : ∑ i, ![D, -e10, e10] i = D := by simp [Fin.sum_univ_three]
  simp only [canonicalOneForm, LinearMap.coe_mk, AddHom.coe_mk, hH, canonicalOneFormTerm]
  simp [matsubaraMu_zero_left, matsubaraMu_D]

/-- The diagonal matrix unit `e₁₁ = diag(0, 1)`, the projection on the excited level of `D`. -/
def e11 : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]

/-- For `D = diag(0, log 2)` the connected correlator of the excited-level projection
with itself is its thermal variance, `⟨⟨e₁₁(τ)e₁₁(0)⟩⟩ = 1/3 - (1/3)² = 2/9` at every `τ`; this
rules out the fallback value `0` (and the untruncated value `1/3`).
Catalogue: qt-def-matsubara-imaginary-time-correlation-function. -/
theorem truncatedMatsubaraCorrelator_D (τ : ℝ) :
    truncatedMatsubaraCorrelator D e11 e11 τ = 2 / 9 := by
  have hprod : Complex.exp (-(Real.log 2 : ℂ) * ((1 - τ : ℝ) : ℂ)) *
      Complex.exp (-(Real.log 2 : ℂ) * (τ : ℂ)) = 1 / 2 := by
    rw [← Complex.exp_add, show -(Real.log 2 : ℂ) * ((1 - τ : ℝ) : ℂ) +
      -(Real.log 2 : ℂ) * (τ : ℂ) = -(Real.log 2 : ℂ) by push_cast; ring, Complex.exp_neg,
      exp_log_two]
    norm_num
  rw [truncatedMatsubaraCorrelator, matsubaraCorrelator, partitionFunction_D, exp_smul_D,
    exp_smul_D, thermalAverage_D]
  generalize Complex.exp (-(Real.log 2 : ℂ) * ((1 - τ : ℝ) : ℂ)) = a at hprod ⊢
  generalize Complex.exp (-(Real.log 2 : ℂ) * (τ : ℂ)) = b at hprod ⊢
  simp [e11, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]
  linear_combination (2 / 3 : ℂ) * hprod

end ManyBodyQuantumSystem.CanonicalFormSanity

end
