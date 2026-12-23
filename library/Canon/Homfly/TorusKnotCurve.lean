/-
The spectral curve of a torus knot.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# The spectral curve of a torus knot

On the mirror curve of the resolved conifold, `U = s` and `V = (1 - λ s) / (1 - s)` with `λ = l²`,
the torus knot `T(P, Q)` selects the coordinate `X = λ^((P - Q) / 2) U^P V^Q` and a conjugate
one `U^c V^(-d)`, the exponents completing `(P, Q)` to a unimodular matrix.  The exponents are
integers: a negative `Q` is a mirror image or, at `P = 1`, a negative framing of the unknot.

## Main definitions

* `Homfly.TorusKnot.conifoldV`: the function `V` on the mirror curve of the resolved conifold.
* `Homfly.TorusKnot.spectralX`: the function `X`.
* `Homfly.TorusKnot.spectralDx`: the differential of `x = log X`.
* `Homfly.TorusKnot.spectralDy`: the differential of `y = log (U^c (V⁻¹)^d)`.
* `Homfly.TorusKnot.IsLocalCoordinate`: a `P`-th root `ξ` of `X` as a coordinate at `s = 0`.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter
open scoped Topology

/-- The coordinate `V` of the point with `U = s` on the mirror curve of the resolved conifold:
`V = (1 - λ s) / (1 - s)` with `λ = l²`.

See more: bem-torus-knots-mirror p.9
See more: bem-torus-knots-mirror p.10
Convention: the page's `c = e^(t/2)` is `l`, and `s` is its `U` times a constant: `U / c` on p.9, `c^(Q/P - 1) U` with p.10's labels exchanged; both turn its `V` into this one. At the pole the value is Lean's. -/
def conifoldV (l : ℂˣ) (s : ℂ) : ℂ :=
  (1 - (l : ℂ) ^ 2 * s) / (1 - s)

/-- The function `X = λ^((P - Q) / 2) U^P V^Q` at `U = s`, `V = (1 - λ s) / (1 - s)`, `λ = l²`.

See more: bem-torus-knots-mirror p.10
Convention: the page's labels `Q`, `P` are exchanged and its `U` is rescaled, so that `U = s`; at the poles the value is Lean's. -/
def spectralX (P Q : ℤ) (l : ℂˣ) (s : ℂ) : ℂ :=
  (l : ℂ) ^ (P - Q) * s ^ P * conifoldV l s ^ Q

/-- The derivative in `s` of `x = log X` for the function `X` of the curve.

See more: bem-torus-knots-mirror p.10
Convention: a logarithmic derivative, so that no branch of the logarithm is chosen; it is Lean's value `0` at the zeros and poles `0`, `1`, `λ⁻¹` of `X`. -/
def spectralDx (P Q : ℤ) (l : ℂˣ) (s : ℂ) : ℂ :=
  logDeriv (spectralX P Q l) s

/-- The derivative in `s` of `y = log (U^c V^d)` at `U = s`, for `V = (1 - s) / (1 - λ s)`, the
inverse of `conifoldV l s`.

See more: bem-torus-knots-mirror p.9
See more: bem-torus-knots-mirror p.10
Convention: the page's `V` is `conifoldV l s`, so its `Y = U^γ V^δ` is `(c, d) = (γ, -δ)`, `P δ - Q γ = 1` in the labels of `spectralX`; any exponents are allowed, those with `P d + Q c = 1` give `-log Y`. A logarithmic derivative: no branch, constants drop; Lean's value at `0`, `1`, `λ⁻¹`. -/
def spectralDy (c d : ℤ) (l : ℂˣ) (s : ℂ) : ℂ :=
  logDeriv (fun t => t ^ c * (conifoldV l t)⁻¹ ^ d) s

/-- The function `S` expresses `s` near `0` in a coordinate `ξ = X^(1/P)`, `P ≥ 1`: it is
holomorphic, fixes `0`, has non-zero derivative there and satisfies `X (S ξ) = ξ^P`.

See more: bem-torus-knots-mirror p.10
Convention: any of the `P` branches of the root may be taken; they differ by a root of unity in `ξ`. For `P = 0` there is none, as the page has no such root. -/
def IsLocalCoordinate (P : ℕ) (Q : ℤ) (l : ℂˣ) (S : ℂ → ℂ) : Prop :=
  0 < P ∧ AnalyticAt ℂ S 0 ∧ S 0 = 0 ∧ deriv S 0 ≠ 0 ∧
    ∀ᶠ z in 𝓝 0, spectralX P Q l (S z) = z ^ P

end Homfly.TorusKnot
