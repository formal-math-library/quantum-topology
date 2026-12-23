/-
The unitary operators of position and momentum on L²(ℝ^n).
-/
import Canon.Lemmas.MeasureTheory.L2Operators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Position and momentum in the Schrödinger representation

On `L²(ℝ^I)` the self-adjoint operator `q i` is multiplication by `x i` and
`p i = (2 π i)⁻¹ ∂/∂x i`.

## Main definitions

* `Schrodinger.positionGroup i`: the group `exp (i t q_i)`.
* `Schrodinger.momentumGroup i`: the group `exp (i t p_i)`.
-/

noncomputable section

open MeasureTheory

namespace Schrodinger

variable {I : Type*} [Fintype I]

/-- The Hilbert space `L²(ℝ^I)` of the Lebesgue measure, on which the operators of position and
momentum act.

See more: andersen-kashaev-tqft-quantum-teichmuller p.15
See more: standard textbooks -/
abbrev L2 (I : Type*) [Fintype I] : Type _ :=
  Lp ℂ 2 (volume : Measure (I → ℝ))

/-- Multiplication by `exp (i g)` for a real continuous function `g`. -/
def phase (g : C(I → ℝ, ℝ)) : L2 I →L[ℂ] L2 I :=
  (Lp.circleMul (Circle.exp.comp g)).toLinearIsometry.toContinuousLinearMap

/-- The translation `f ↦ f (· + v)`. -/
def translation (v : I → ℝ) : L2 I →L[ℂ] L2 I :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : I → ℝ => x + v)
    (measurePreserving_add_right volume v)).toContinuousLinearMap

/-- The unitary group `t ↦ exp (i t q_i)` of the position operator: multiplication by
`exp (i t x_i)` on `L²(ℝ^I)`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.15
See more: standard textbooks -/
def positionGroup (i : I) (t : ℝ) : L2 I →L[ℂ] L2 I :=
  phase ⟨fun x => t * x i, by fun_prop⟩

variable [DecidableEq I]

/-- The unitary group `t ↦ exp (i t p_i)` of the momentum operator `p_i = (2πi)⁻¹ ∂/∂x_i`: the
translation of the variable `x_i` by `t / 2π`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.15
See more: standard textbooks
Convention: [p_i, q_i] = 1/(2πi), so that exp(it p_i) f(x) is f(x + t e_i/2π). -/
def momentumGroup (i : I) (t : ℝ) : L2 I →L[ℂ] L2 I :=
  translation (Pi.single i (t / (2 * Real.pi)))

end Schrodinger
