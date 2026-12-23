/-
The renormalised holonomy of the reduced KZ equation at nilpotent arguments.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The KZ holonomy at nilpotent arguments

For nilpotent elements `a`, `b` of a complex algebra the equation
`G' = (a / t + b / (t - 1)) G` on `0 < t < 1` has solutions behaving like `t ^ a` at `0` and like
`(1 - t) ^ b` at `1`; the factor that takes the second to the first is the renormalised holonomy
from `0` to `1`, the value `Φ(a, b)` of the Knizhnik–Zamolodchikov associator.

The algebra carries no topology: a function with values in it is differentiated, and has a limit,
after applying each linear functional, that is coordinate by coordinate.

## Main definitions

* `Export.IsKZHolonomy a b Φ`: `Φ` is that renormalised holonomy.
-/

noncomputable section

open Filter Set

open scoped Topology

namespace Export

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `t ^ a = exp (log t • a)` for a nilpotent `a`: the finite exponential series. -/
def logPower (a : A) (t : ℝ) : A :=
  ∑ k ∈ Finset.range (nilpotencyClass a), ((Real.log t : ℂ) ^ k / (k.factorial : ℂ)) • a ^ k

/-- `G` satisfies `G' = (a / t + b / (t - 1)) G` on `0 < t < 1` in every linear coordinate. -/
def IsKZSolutionOnUnitInterval (a b : A) (G : ℝ → A) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ℓ : Module.Dual ℂ A,
    HasDerivAt (fun s => ℓ (G s)) (ℓ (((t : ℂ)⁻¹ • a + ((t : ℂ) - 1)⁻¹ • b) * G t)) t

/-- `Φ` is the renormalised holonomy from `0` to `1` of the reduced KZ equation
`G'(z) = (a / z + b / (z - 1)) G(z)` for nilpotent `a` and `b`, that is the value `Φ(a, b)` of
the Drinfeld–Knizhnik–Zamolodchikov associator: on `0 < t < 1` there are solutions `G₀`, `G₁`
with `t ^ (-a) G₀(t) → 1` as `t → 0` and `(1 - t) ^ (-b) G₁(t) → 1` as `t → 1`, and
`G₀ = G₁ Φ`.

See more: standard textbooks
Convention: the algebra has no topology, so derivatives and limits are those of each linear functional; `a` and `b` must be nilpotent, the case in which `t ^ a` is a finite sum; there is no factor `1 / (2 π i)` in the equation. -/
def IsKZHolonomy (a b Φ : A) : Prop :=
  IsNilpotent a ∧ IsNilpotent b ∧
    ∃ G₀ G₁ : ℝ → A, IsKZSolutionOnUnitInterval a b G₀ ∧ IsKZSolutionOnUnitInterval a b G₁ ∧
      (∀ ℓ : Module.Dual ℂ A,
        Tendsto (fun t => ℓ (logPower (-a) t * G₀ t)) (𝓝[>] 0) (𝓝 (ℓ 1))) ∧
      (∀ ℓ : Module.Dual ℂ A,
        Tendsto (fun t => ℓ (logPower (-b) (1 - t) * G₁ t)) (𝓝[<] 1) (𝓝 (ℓ 1))) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, G₀ t = G₁ t * Φ

end Export

end
