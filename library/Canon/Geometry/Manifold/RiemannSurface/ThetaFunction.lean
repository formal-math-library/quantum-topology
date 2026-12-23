/-
Theta functions with characteristics of a symmetric matrix.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Theta functions with characteristics

For a `g × g` matrix `τ` and vectors `μ`, `ν` the theta function with characteristic is a series
over the lattice `ℤ^g`; for symmetric `τ` with positive definite imaginary part, as period
matrices are, it converges for every argument.

## Main definition

* `RiemannSurface.thetaWithCharacteristic τ μ ν w`: the function `ϑ[μ, ν](w | τ)`.
-/

noncomputable section

open scoped Real

namespace RiemannSurface

open Complex Matrix

variable {g : ℕ}

/-- The term of the series at the lattice point `p`, with `x = p + μ`:
`exp (π i x ⬝ τ x + 2 π i (w + ν) ⬝ x)`. -/
def thetaTerm (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν w : Fin g → ℂ) (p : Fin g → ℤ) : ℂ :=
  let x : Fin g → ℂ := fun i => p i + μ i
  cexp (π * I * (x ⬝ᵥ (τ *ᵥ x)) + 2 * π * I * ((w + ν) ⬝ᵥ x))

/-- The theta function `ϑ[μ, ν](w | τ)`: the sum over `p ∈ ℤ^g` of
`exp (π i (p + μ) ⬝ τ (p + μ) + 2 π i (w + ν) ⬝ (p + μ))`.  With `μ = ν = 0` it is Riemann's
theta function `θ(w | τ)`.

See more: borot-eynard-all-order-asymptotics p.16
See more: borot-eynard-all-order-asymptotics p.17
Convention: meant for symmetric `τ` with positive definite imaginary part, as on the page; `μ`, `ν` are arbitrary complex vectors; where the family is not summable the value is `0`, Lean's value of such a sum. -/
def thetaWithCharacteristic (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν w : Fin g → ℂ) : ℂ :=
  ∑' p : Fin g → ℤ, thetaTerm τ μ ν w p

end RiemannSurface

end
