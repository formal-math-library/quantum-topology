/-
The mirror curve of a torus-knot brane in the resolved conifold.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Potential
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# The mirror curve of a torus-knot brane

The mirror of the resolved conifold is the rational curve `1 + U + V + q U V = 0`, parametrised
here by `U`.  A pair `(P, Q)` selects the functions `X = U^Q V^P` and `Y = U^γ V^δ` with
`Q δ - P γ = 1`.  Near `(U, V) = (0, -1)` a root `η = X^(1/Q)` is a coordinate, and the potentials
of the B-model are integrals in `η` from `0`.

## Main definitions

* `GromovWitten.TorusKnotBrane.mirrorV`: the coordinate `V` of the point with coordinate `U`.
* `GromovWitten.TorusKnotBrane.mirrorX`: the function `X`.
* `GromovWitten.TorusKnotBrane.mirrorDy`: the differential of `y = -log Y`.
* `GromovWitten.TorusKnotBrane.IsMirrorCoordinate`: `U` as a function of `η = X^(1/Q)`.
* `GromovWitten.TorusKnotBrane.diskPotential`: the disc potential of the B-model.
* `GromovWitten.TorusKnotBrane.annulusPotential`: the annulus potential of the B-model.
* `GromovWitten.TorusKnotBrane.HasDivisiblePart`: the monomials with exponents divisible by `Q`.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open Filter TopologicalRecursion
open scoped Topology

/-- The coordinate `V = -(1 + U) / (1 + q U)` of the point of `1 + U + V + q U V = 0` over `U`.

See more: fang-zong-topological-recursion-conifold p.23
Convention: the curve is parametrised by `U`; at the pole the value is Lean's. -/
def mirrorV (q U : ℂ) : ℂ :=
  -(1 + U) / (1 + q * U)

/-- The function `X = U^Q V^P` on the curve, as a function of `U`, for integers `P` and `Q`.

See more: fang-zong-topological-recursion-conifold p.23
See more: fang-zong-topological-recursion-conifold p.4
Convention: defined for any two integers, coprimality being assumed where it is used; Lean's value `0` where a negative power of `0` occurs. -/
def mirrorX (P Q : ℤ) (q U : ℂ) : ℂ :=
  U ^ Q * mirrorV q U ^ P

/-- The derivative in `U` of `y = -log Y` for `Y = U^γ V^δ`.

See more: fang-zong-topological-recursion-conifold p.23
See more: fang-zong-topological-recursion-conifold p.24
See more: fang-zong-topological-recursion-conifold p.25
Convention: `y` is the page's in `y dX/X`, so `Y = e^(-y)`; with `log Y`, as we read its printed kernel, our formal reading of the page's signs does not hold in Lean for an odd number of boundaries. A logarithmic derivative, so no branch is chosen; Lean's values at the zeros and poles of `U` and `V`. -/
def mirrorDy (γ δ : ℤ) (q U : ℂ) : ℂ :=
  -logDeriv (fun t => t ^ γ * mirrorV q t ^ δ) U

/-- The function `ρ` expresses the point of the curve near `(U, V) = (0, -1)` in a coordinate
`η = X^(1/Q)`: it is holomorphic at `0`, vanishes there with non-zero derivative and satisfies
`X (ρ η) = η^Q` nearby.

See more: fang-zong-topological-recursion-conifold p.24
See more: fang-zong-topological-recursion-conifold p.4
Convention: any of the `Q` branches of the root may be taken; `Q ≥ 1`, and `P` is any integer. -/
def IsMirrorCoordinate (P : ℤ) (Q : ℕ) (q : ℂ) (ρ : ℂ → ℂ) : Prop :=
  0 < Q ∧ AnalyticAt ℂ ρ 0 ∧ ρ 0 = 0 ∧ deriv ρ 0 ≠ 0 ∧
    ∀ᶠ η in 𝓝 0, mirrorX P Q q (ρ η) = η ^ Q

/-- The disc potential `W₀,₁ (η) = -∫₀^η (v (η') - v 0) dη' / η'` for `v = -log V`, where
`v (η) - v 0` is the integral from `0` of the logarithmic differential of `V` along `ρ`, with a
minus sign.

See more: fang-zong-topological-recursion-conifold p.24
Convention: the difference `v (η) - v 0` is taken as an integral along the segment, so no branch of the logarithm is chosen; meant near `η = 0`. -/
def diskPotential (q : ℂ) (ρ : ℂ → ℂ) (η : Fin 1 → ℂ) : ℂ :=
  -potential (fun s : Fin 1 → ℂ =>
    -potential (fun t : Fin 1 → ℂ => logDeriv (mirrorV q) (ρ (t 0)) * deriv ρ (t 0)) s / s 0) η

/-- The integral from `0`, in both variables, of the bidifferential `du dv / (u - v)²` in a
coordinate `ρ`, its double pole `dη₁ dη₂ / (η₁ - η₂)²` taken away. -/
def bidifferentialPotential (ρ : ℂ → ℂ) (η : Fin 2 → ℂ) : ℂ :=
  potential (fun t : Fin 2 → ℂ =>
    deriv ρ (t 0) * deriv ρ (t 1) / (ρ (t 0) - ρ (t 1)) ^ 2 - 1 / (t 0 - t 1) ^ 2) η

/-- The annulus potential `W₀,₂ (η₁, η₂)` of the mirror curve of the `(P, Q)` brane, the curve
`1 + U + V + q U V = 0` with the function `X = U^Q V^P`.  Like every `W_(g,n)`, it is the integral
of `ω_(g,n)` from `0` in each variable, in the coordinate `η = X^(1/Q)`; the map `ρ` from the
coordinate to the curve is the page's `ρ_q`.  Here `ω₀,₂` is the Bergman kernel
`dU₁ dU₂ / (U₁ - U₂)²`, and its double pole `dη₁ dη₂ / (η₁ - η₂)²` is taken away; near `0` the
difference is holomorphic.

The potential is the solution of `(η₁ ∂₁ + η₂ ∂₂) W₀,₂ = Q ∫∫ C` that vanishes at the origin.  So
its coefficient at `η₁^a η₂^b` is that of `∫∫ C` divided by `(a + b) / Q`, the sum of the exponents
of `X₁` and `X₂`.

See more: bem-torus-knots-mirror p.14
See more: fang-zong-topological-recursion-conifold p.4
See more: fang-zong-topological-recursion-conifold p.25
See more: fang-zong-topological-recursion-conifold p.24
Convention: sources differ: as on Fang and Zong's p.4, this integrates, near `0`, the expansion of `ω₀,₂` in `η = X^(1/Q)`, less its double pole as in Brini, Eynard and Mariño. P.25 has `∫∫ C`, which we read as a likely misprint: we take it as an x-derivative, and with this reading our formalisation of the theorem fails in Lean for `(0,2)`; on p.29 they have `(η₁ ∂₁ + η₂ ∂₂) W₀,₂ = Q ∫∫ C`, true here. In full: this is the kernel less its double pole of Brini, Eynard and Mariño, in `η = X^(1/Q)`, integrated near `0`. Fang and Zong have `∫∫ C` on p.25, which we read as a likely misprint: we take it as an x-derivative of it, and with this reading our formalisation of the theorem fails in Lean for `(0,2)`; on p.29 they have `(η₁ ∂₁ + η₂ ∂₂) W₀,₂ = Q ∫∫ C`, which is true here. -/
def annulusPotential {P : ℤ} {Q : ℕ} {q : ℂ} (ρ : {ρ : ℂ → ℂ // IsMirrorCoordinate P Q q ρ})
    (η : Fin 2 → ℂ) : ℂ :=
  bidifferentialPotential ρ η

/-- The numbers `a` are the coefficients of the part of the power series of `W` at `0` in which
the degree of every variable is divisible by `Q`: `a μ` is the coefficient of `∏ η_i^(Q μ_i)`,
the monomial that becomes `∏ X_i^(μ_i)` under `X_i = η_i^Q`.

See more: fang-zong-topological-recursion-conifold p.4
See more: fang-zong-topological-recursion-conifold p.25
Convention: meant for `Q ≥ 1` and `W` holomorphic at `0`. -/
def HasDivisiblePart {n : ℕ} (Q : ℕ) (W : (Fin n → ℂ) → ℂ) (a : (Fin n → ℕ) → ℂ) : Prop :=
  ∃ cf : (Fin n → ℕ) → ℂ,
    (∀ᶠ η in 𝓝 (0 : Fin n → ℂ), HasSum (fun e => cf e * ∏ i, η i ^ e i) (W η)) ∧
      ∀ μ, a μ = cf fun i => Q * μ i

end GromovWitten.TorusKnotBrane
