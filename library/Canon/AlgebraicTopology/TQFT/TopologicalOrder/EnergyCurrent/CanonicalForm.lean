import Canon.AlgebraicTopology.TQFT.TopologicalOrder.EnergyCurrent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Matrix

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Matsubara (imaginary-time ordered) average `⟨A(τ)B(0)⟩ = Z⁻¹ Tr(e^{-(1-τ)H} A e^{-τH} B)`
in the Gibbs state of `H` at temperature `1`, where `A(τ) = e^{τH} A e^{-τH}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, App. D.1.3, Eqs. (162)-(163), p. 63.
Catalogue: qt-def-matsubara-imaginary-time-correlation-function. -/
def matsubaraCorrelator (H A B : Matrix n n ℂ) (τ : ℝ) : ℂ :=
  (partitionFunction H)⁻¹ *
    trace (NormedSpace.exp (-((1 - τ) • H)) * A * NormedSpace.exp (-(τ • H)) * B)

/-- The truncated (connected) Matsubara average `⟨⟨A(τ)B(0)⟩⟩ = ⟨A(τ)B(0)⟩ - ⟨A⟩⟨B⟩`.
See more: Kitaev, Anyons in an exactly solved model and beyond, App. D.1.3, Eqs. (162)-(163), p. 63.
Catalogue: qt-def-matsubara-imaginary-time-correlation-function. -/
def truncatedMatsubaraCorrelator (H A B : Matrix n n ℂ) (τ : ℝ) : ℂ :=
  matsubaraCorrelator H A B τ - thermalAverage H A * thermalAverage H B

/-- The functional `μ(A, B, C) = i ∫₀¹ ⟨⟨A(τ)[B, C](0)⟩⟩ dτ` of three operators, in the Gibbs
state of `H`.
See more: Kitaev, Anyons in an exactly solved model and beyond, App. D.1.3, Eq. (164), p. 63.
Catalogue: qt-con-the-functional-a-b-c. -/
def matsubaraMu (H A B C : Matrix n n ℂ) : ℂ :=
  Complex.I * ∫ τ in (0 : ℝ)..1, truncatedMatsubaraCorrelator H A (B * C - C * B) τ

/-- The explicit formula `g(A, B, C) = μ(dA, B, C) + μ(dB, C, A) + μ(dC, A, B)` for operators
`A, B, C` with differentials (tangent vectors) `dA, dB, dC`, in the Gibbs state of `H`.
In the source, `dA, dB, dC` are differentials. Here they are three further matrix arguments,
independent of `A, B, C`, and no dependence on parameters is declared; `H, A, B, C` are any
complex square matrices (see the module header).
See more: Kitaev, Anyons in an exactly solved model and beyond, App. D.1.3, Eq. (165), p. 63.
Catalogue: qt-con-explicit-formula-for-the-canonical-1-form-g-and-verification. -/
def canonicalOneFormTerm (H A B C dA dB dC : Matrix n n ℂ) : ℂ :=
  matsubaraMu H dA B C + matsubaraMu H dB C A + matsubaraMu H dC A B

end Matrix

namespace ManyBodyQuantumSystem

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- The canonical 1-form `g` on the space of decompositions `H = ∑_j H_j` into terms `h j`: at the
point `h` it is the `ℂ`-linear map sending a tangent vector `δh` to the function of three sites
`g_{jkl} = g(H_j, H_k, H_l)` of the explicit formula, in the Gibbs state of `∑_j H_j`.
See more: Kitaev, Anyons in an exactly solved model and beyond, App. D.1.3, Eq. (161), p. 62.
Catalogue: qt-con-canonical-1-form-g-on-the-space-of-local-hamiltonians. -/
def canonicalOneForm (h : ι → Matrix n n ℂ) : (ι → Matrix n n ℂ) →ₗ[ℂ] ι → ι → ι → ℂ where
  toFun δh j k l := canonicalOneFormTerm (∑ i, h i) (h j) (h k) (h l) (δh j) (δh k) (δh l)
  map_add' δ δ' := by
    have hpt : ∀ (H X Y W : Matrix n n ℂ) (τ : ℝ), truncatedMatsubaraCorrelator H (X + Y) W τ =
        truncatedMatsubaraCorrelator H X W τ + truncatedMatsubaraCorrelator H Y W τ := by
      intro H X Y W τ
      simp only [truncatedMatsubaraCorrelator, matsubaraCorrelator, thermalAverage,
        Matrix.mul_add, Matrix.add_mul, trace_add]
      ring
    have hcont : ∀ (H X W : Matrix n n ℂ),
        Continuous fun τ : ℝ => truncatedMatsubaraCorrelator H X W τ := by
      intro H X W
      have he : ∀ f : ℝ → ℝ, Continuous f → Continuous fun τ => NormedSpace.exp (-(f τ • H)) := by
        intro f hf
        open scoped Matrix.Norms.Operator in
        exact NormedSpace.exp_continuous.comp (hf.smul continuous_const).neg
      exact (continuous_const.mul ((((he _ (continuous_const.sub continuous_id)).mul
        continuous_const).mul (he _ continuous_id)).mul continuous_const).matrix_trace).sub
        continuous_const
    have hadd : ∀ (H X Y W : Matrix n n ℂ),
        (∫ τ in (0 : ℝ)..1, truncatedMatsubaraCorrelator H (X + Y) W τ) =
          (∫ τ in (0 : ℝ)..1, truncatedMatsubaraCorrelator H X W τ) +
            ∫ τ in (0 : ℝ)..1, truncatedMatsubaraCorrelator H Y W τ := by
      intro H X Y W
      simp only [hpt]
      exact intervalIntegral.integral_add ((hcont H X W).intervalIntegrable _ _)
        ((hcont H Y W).intervalIntegrable _ _)
    funext j k l
    simp only [Pi.add_apply, canonicalOneFormTerm, matsubaraMu, hadd]
    ring
  map_smul' c δ := by
    have hsmul : ∀ (H X W : Matrix n n ℂ),
        (∫ τ in (0 : ℝ)..1, truncatedMatsubaraCorrelator H (c • X) W τ) =
          c * ∫ τ in (0 : ℝ)..1, truncatedMatsubaraCorrelator H X W τ := by
      intro H X W
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext τ
      simp only [truncatedMatsubaraCorrelator, matsubaraCorrelator, thermalAverage,
        Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
      ring
    funext j k l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, canonicalOneFormTerm, matsubaraMu,
      hsmul]
    ring

end ManyBodyQuantumSystem

end
