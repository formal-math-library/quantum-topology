import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

open Filter Bornology
open scoped ENNReal NNReal

namespace Complex

/-- The *order* (order of growth) of a function `f : ℂ → ℂ`. It is the infimum, in `[0, ∞]`, of
the exponents `α ≥ 0` such that `‖f z‖ ≤ exp (‖z‖ ^ α)` for all sufficiently large `‖z‖`. It is
`∞` when no exponent is admissible. The sources define it for entire `f`. Here it is defined for
every `f`, and it depends only on the values of `f` near `∞`. Constants have order `0`, and
`exp` has order `1`.
See more: …, §8.2 (…).
See more: …, §5.3.2 (…).
Catalogue: nt-def-entire-function-of-order-one. -/
noncomputable def growthOrder (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨅ (α : ℝ≥0) (_ : ∀ᶠ z in cobounded ℂ, ‖f z‖ ≤ Real.exp (‖z‖ ^ (α : ℝ))), (α : ℝ≥0∞)

/-- An *entire function of order one*: `f : ℂ → ℂ` is complex differentiable on all of `ℂ`
(entire) and its order of growth `Complex.growthOrder f` is exactly `1`. Functions of order
strictly less than one (constants, polynomials) and of order greater than one (`exp (z ^ 2)`,
`exp ∘ exp`) are excluded, and so is a function of order one that is not entire.
See more: …, §8.2 (…).
See more: …, §5.3.2 (…).
Catalogue: nt-def-entire-function-of-order-one. -/
def IsEntireOfOrderOne (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ growthOrder f = 1

end Complex
