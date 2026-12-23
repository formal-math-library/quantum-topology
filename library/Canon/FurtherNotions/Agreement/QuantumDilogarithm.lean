/-
Faddeev's quantum dilogarithm as a quotient of infinite products.
-/
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Faddeev's quantum dilogarithm as a quotient of infinite products

For `Im b² > 0` Faddeev's quantum dilogarithm `Φ_b(x)` is a quotient of two infinite products.  It
extends to all `b` for which `b²` is not a real number `≤ 0`.  The library's `Complex.faddeevPhi`,
for real `b`, and `Complex.faddeevPhiC` are given by an integral.  They are the extension of this
function: `FurtherNotions.tendsto_quantumDilogarithm`, `FurtherNotions.quantumDilogarithm_eq_faddeevPhiC`.

## Main definitions

* `FurtherNotions.quantumDilogarithm`: the quantum dilogarithm.
-/

noncomputable section

open Complex

open scoped Real

namespace FurtherNotions

/-- The infinite product `(a; q)_∞` of the factors `1 - a q ^ n` over `n ≥ 0`. -/
def infinitePochhammer (a q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - a * q ^ n)

/-- The point `c_b = i (b + b⁻¹) / 2`, the first pole of the quantum dilogarithm. -/
def dilogPole (b : ℂ) : ℂ :=
  I / 2 * (b + b⁻¹)

/-- The parameters `b` with `Im b² > 0`. -/
def dilogParameters : Set ℂ :=
  {b | 0 < (b ^ 2).im}

/-- **Faddeev's quantum dilogarithm** `Φ_b(x)` for `Im b² > 0`: the meromorphic function of `x` that
is the quotient of `(exp (2 π b (x + c_b)); q)_∞` by `(exp (2 π b⁻¹ (x - c_b)); q̃)_∞`, where
`q = exp (2 π i b²)`, `q̃ = exp (-2 π i b⁻²)` and `c_b = i (b + b⁻¹) / 2`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.14
Convention: the value at a pole is `0`. -/
def quantumDilogarithm (b : dilogParameters) : ℂ → ℂ :=
  toMeromorphicNFOn (fun x =>
    infinitePochhammer (exp (2 * π * b * (x + dilogPole b))) (exp (2 * π * I * b ^ 2)) /
      infinitePochhammer (exp (2 * π * (b : ℂ)⁻¹ * (x - dilogPole b)))
        (exp (-(2 * π * I) / b ^ 2))) Set.univ

end FurtherNotions

end
