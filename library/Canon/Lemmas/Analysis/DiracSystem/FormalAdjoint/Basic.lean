/-
First lemmas: the formal adjoint of a first order system.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The formal adjoint of a first order system: first lemmas

## Main results

* `DiracSystem.contDiff_adjoint`: the adjoint of an operator depends smoothly on it.
-/

open MeasureTheory Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

noncomputable section

namespace DiracSystem

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]

/-- Taking adjoints of operators between real spaces is smooth. -/
theorem contDiff_adjoint {n : WithTop ℕ∞} :
    ContDiff ℝ n fun A : F₁ →L[ℝ] F₂ => adjoint A :=
  (adjoint : (F₁ →L[ℝ] F₂) ≃ₗᵢ[ℝ] (F₂ →L[ℝ] F₁)).contDiff

end DiracSystem
