/-
Functional calculus of the generator of a one-parameter unitary group.
-/
import Canon.Analysis.UnitaryGroup
import Canon.Lemmas.Analysis.UnitaryGroup.Calculus

/-!
# Bounded functional calculus

For a one-parameter unitary group `U` and a vector `v` the function `t ↦ ⟪v, U t v⟫` is the
Fourier transform of a unique finite measure on the line, the spectral measure of `v`. The operator
`f(A)` is the one whose quadratic form is the integral of `f` against these measures.

## Main definitions

* `UnitaryGroup.functionalCalculus`: `f ↦ f(A)` for the generator `A` of a group.

## Main results

* `UnitaryGroup.existsUnique_spectralIntegral`: the operator with that quadratic form is unique.
* `UnitaryGroup.functionalCalculus_eq_calculus`: it is the strong limit of trigonometric
  polynomials in `A`.
-/

open MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

noncomputable section

namespace UnitaryGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- The Fourier transform `t ↦ ⟪v, U t v⟫` determines the measure, so `⟪v, f(A) v⟫` is the
integral of `f` against any finite measure with that transform. -/
theorem inner_calculus_of_charFun (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) {v : H} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ t, charFun μ t = ⟪v, U t v⟫_ℂ) :
    ⟪v, hU.calculus f v⟫_ℂ = ∫ x, f x ∂μ := by
  rw [hU.inner_calculus, Measure.ext_of_charFun (μ := hU.spectralMeasure v) (ν := μ)
    (funext fun t => ((hU.exists_spectralMeasure v).choose_spec.2 t).trans (hμ t).symm)]

/-- Exactly one operator has, at every vector `v`, the integral of `f` against the spectral
measure of `v` as its matrix coefficient. -/
theorem existsUnique_spectralIntegral (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) :
    ∃! T : H →L[ℂ] H, ∀ (v : H) (μ : Measure ℝ), IsFiniteMeasure μ →
      (∀ t, charFun μ t = ⟪v, U t v⟫_ℂ) → ⟪v, T v⟫_ℂ = ∫ x, f x ∂μ :=
  ⟨hU.calculus f, fun _ _ _ hμ => hU.inner_calculus_of_charFun f hμ, fun _ hT =>
    hU.eq_calculus_of_inner fun v =>
      hT v _ inferInstance (hU.exists_spectralMeasure v).choose_spec.2⟩

/-- The unique operator of `existsUnique_spectralIntegral` is the limit of trigonometric
polynomials in the generator. -/
theorem choose_spectralIntegral (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) :
    (hU.existsUnique_spectralIntegral f).choose = hU.calculus f :=
  hU.eq_calculus_of_inner fun v =>
    (hU.existsUnique_spectralIntegral f).choose_spec.1 v _ inferInstance
      (hU.exists_spectralMeasure v).choose_spec.2

/-- The functional calculus `f ↦ f(A)` of the self-adjoint generator `A` of the group
`U t = exp (i t A)`, for bounded continuous functions `f` on the line: `f(A)` is the operator `T`
for which `⟪v, T v⟫` is the integral of `f` against the finite measure with Fourier transform
`t ↦ ⟪v, U t v⟫`, for every vector `v`. This is a homomorphism of `*`-algebras and takes
`x ↦ exp (i t x)` to `U t`.

Original citation: Reed, Simon, Methods of Modern Mathematical Physics I.
See more: standard notion (Genoud, Spectral Theory (TU Delft lecture notes, 2017), Theorem 3.6.5; Theorems
3.7.3, 4.1.3; Naaijkens, Quantum Spin Systems on Infinite Lattices, arXiv:1311.2717, Remark 2.3.20;
Jones, Von Neumann Algebras (2009 notes), Remark 12.2.7)
Convention: only bounded continuous functions are taken, on which the Borel calculus is this one. -/
def functionalCalculus (hU : UnitaryGroup U) : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun f := (hU.existsUnique_spectralIntegral f).choose
  map_one' := (hU.choose_spectralIntegral 1).trans (map_one hU.calculus)
  map_mul' f g := by
    simpa only [hU.choose_spectralIntegral] using map_mul hU.calculus f g
  map_zero' := (hU.choose_spectralIntegral 0).trans (_root_.map_zero hU.calculus)
  map_add' f g := by
    simpa only [hU.choose_spectralIntegral] using _root_.map_add hU.calculus f g
  commutes' a := (hU.choose_spectralIntegral _).trans (AlgHomClass.commutes hU.calculus a)
  map_star' f := by
    simpa only [hU.choose_spectralIntegral] using map_star hU.calculus f

/-- `f(A)` is the strong limit of trigonometric polynomials in `A` tending to `f`. -/
theorem functionalCalculus_eq_calculus (hU : UnitaryGroup U) : hU.functionalCalculus = hU.calculus :=
  DFunLike.ext _ _ fun f => hU.choose_spectralIntegral f

end UnitaryGroup
