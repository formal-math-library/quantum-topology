import Canon.GukovManolescu.Zhat
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# The q-series of a plumbing as a function on the upper half plane

## Main definitions

* `Plumbing.Graph.zhatFunction Γ a τ`: the sum of the q-series `Ẑ_a` at `q = exp (2πiτ)`.
-/

namespace Plumbing

/-- The value at `q = exp (2πiτ)` of the q-series `Ẑ_a(q)` of the plumbing graph `Γ` and the
label `a`: the sum over the rational exponents `e` of the coefficient of `q ^ e` times
`exp (2πi e τ)`.

See more: gppv-bps-spectra-3 p.56; murakami-proof-conjecture-gukov p.5
Convention: a fractional power `q ^ e` is `exp (2πi e τ)`; meant for negative definite trees and `τ` in the upper half plane, where the series converges absolutely; a family that is not summable has the sum `0`. -/
noncomputable def Graph.zhatFunction {s : ℕ} (Γ : Graph s) (a : Fin s → ℤ) (τ : ℂ) : ℂ :=
  ∑' e : ℚ, (Γ.zhatCoeff a e : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (e : ℂ) * τ)

end Plumbing
