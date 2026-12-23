/-
The partition function of U(N) Chern–Simons theory on the 3-sphere, the eigenvalue integral of
squared hyperbolic sines, and the Stieltjes–Wigert ensemble.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Chern–Simons matrix model of the 3-sphere

The Chern–Simons partition function of the 3-sphere with group `U(N)` has a presentation as an
integral over `N` eigenvalues with a Gaussian weight and the Haar-type factor
`∏ i<j (2 sinh ((βᵢ - βⱼ) / 2))²`. In the variables `xᵢ = exp βᵢ` this is the unitary ensemble of
the log-normal weight, whose orthogonal polynomials are those of Stieltjes and Wigert.

## Main definitions

* `ChernSimons.unitaryVacuumEntry N k`: the entry `S₀₀` of the modular data of `U(N)` at
  level `k`.
* `ChernSimons.unitaryPartitionFunctionS3 N k`: the partition function of the 3-sphere at level
  `k`, the phase `exp (iπN²/4)` times the entry `S₀₀` of the modular data.
* `ChernSimons.sinhGaussianIntegrand` and `ChernSimons.sinhGaussianIntegral`: the integrand and
  the value `Z_sinh` of the eigenvalue integral over `ℝ^N`, for the measure `du / 2π`.
* `ChernSimons.stieltjesWigertIntegrand` and `ChernSimons.stieltjesWigertPartitionFunction`: the
  unnormalised integrand and the value `Z_sw` of the ensemble of the normalised weight on the
  positive orthant.
-/

open Finset MeasureTheory
open scoped Real

namespace ChernSimons

/-- The partition function `Z_{N,k}(S³)` of `U(N)` Chern–Simons theory at level `k` on the
3-sphere, `exp (iπN²/4) (k + N)^(-N/2) ∏ i<j 2 sin (π (j - i) / (k + N))`: the real entry `S₀₀` of
the modular data times a framing phase.

See more: tierz-soft-matrix-models p.5
See more: ooguri-vafa-knot-invariants-topological p.3
Convention: Tierz's normalisation and phase, grouping his product over `1 ≤ j < N` of the `(N - j)`-th powers by pairs; sources differ, Ooguri–Vafa's `SU(N)` having the phase `exp (iπN(N-1)/8)` and a further factor `√((k + N) / N)`; at `N = 0` the value is `1`, outside the domain `N ≥ 1`. -/
noncomputable def unitaryPartitionFunctionS3 (N k : ℕ) : ℂ :=
  Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4) *
    ((((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) *
      ∏ i : Fin N, ∏ j ∈ Ioi i,
        2 * Real.sin (π * ((j : ℝ) - (i : ℝ)) / ((k + N : ℕ) : ℝ)) : ℝ) : ℂ)

/-- The integrand `exp (-(β₁² + ⋯ + β_N²) / (2 g)) ∏ i<j (2 sinh ((βᵢ - βⱼ) / 2))²` of the
Chern–Simons matrix model of the 3-sphere, for a complex coupling `g`.

See more: tierz-soft-matrix-models p.5
Convention: the measure factor `(2π)^(-N)` of the page is not included; at `g = 0`, outside the domain `0 < Re g`, division by zero makes the Gaussian factor `1`. -/
noncomputable def sinhGaussianIntegrand {N : ℕ} (g : ℂ) (β : Fin N → ℝ) : ℂ :=
  Complex.exp (-(∑ i, (β i : ℂ) ^ 2) / (2 * g)) *
    ∏ i, ∏ j ∈ Ioi i, (2 * Complex.sinh (((β i : ℂ) - (β j : ℂ)) / 2)) ^ 2

/-- The eigenvalue integral `Z_sinh`: the integral of `sinhGaussianIntegrand g` over `ℝ^N` for
the product of the measures `du / 2π`. It converges absolutely for `0 < Re g`.

See more: tierz-soft-matrix-models p.5
See more: bem-torus-knots-mirror p.15
Convention: Tierz's measure `du / 2π`, so this is `(2π)^(-N)` times the Lebesgue integral, which is `Z_{Q,P}` of Brini–Eynard–Mariño at `P = Q = 1` for `U(N)`; where the integrand is not integrable the value is `0`, a default outside the domain `0 < Re g`. -/
noncomputable def sinhGaussianIntegral (N : ℕ) (g : ℂ) : ℂ :=
  ((2 * π : ℂ) ^ N)⁻¹ * ∫ β : Fin N → ℝ, sinhGaussianIntegrand g β

/-- The density of the unitary ensemble of Stieltjes and Wigert: the squared Vandermonde product
`∏ i<j (xᵢ - xⱼ)²` times the product of the log-normal weights `exp (-(log xᵢ)² / (2 g))`.

See more: tierz-soft-matrix-models p.5
See more: tierz-soft-matrix-models p.4
Convention: the weight is not divided by its total mass; it is meant at points with positive coordinates and `0 < Re g`, elsewhere Mathlib's logarithm and division supply defaults. -/
noncomputable def stieltjesWigertIntegrand {N : ℕ} (g : ℂ) (x : Fin N → ℝ) : ℂ :=
  (∏ i, ∏ j ∈ Ioi i, ((x i : ℂ) - (x j : ℂ)) ^ 2) *
    ∏ i, Complex.exp (-(Real.log (x i) : ℂ) ^ 2 / (2 * g))

/-- The partition function `Z_sw` of the Stieltjes–Wigert ensemble with `N` points: the integral
over the positive orthant `(0, ∞)^N` of the squared Vandermonde product times the weights
`k π^(-1/2) exp (-k² (log x)²)`, `k² = 1 / (2 g)`, that is, `(2πg)^(-N/2)` times the integral of
`stieltjesWigertIntegrand g`.

See more: tierz-soft-matrix-models p.5
See more: tierz-soft-matrix-models p.4
Convention: `(2πg)^(1/2)` is the principal root, positive for real `g > 0`; where the integrand is not integrable the value is `0`, a default outside the domain `0 < Re g`. -/
noncomputable def stieltjesWigertPartitionFunction (N : ℕ) (g : ℂ) : ℂ :=
  (((2 * π * g) ^ (1 / 2 : ℂ)) ^ N)⁻¹ *
    ∫ x in Set.univ.pi fun _ : Fin N => Set.Ioi (0 : ℝ), stieltjesWigertIntegrand g x

/-- The entry `S₀₀` of the modular `S`-matrix of `U(N)` at level `k`, a positive real number:
`(k + N)^(-N/2) ∏ i<j 2 sin (π (j - i) / (k + N))`, the partition function of the 3-sphere in the
canonical framing, with no phase.

See more: standard textbooks
Convention: the level `k` is shifted to `k + N` and the `U(1)` factor is that of `U(N)`, so `U(N)` at level `0` has the value `1`; at `N = 0`, outside the domain `N ≥ 1`, the value is `1`. -/
noncomputable def unitaryVacuumEntry (N k : ℕ) : ℝ :=
  ((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) *
    ∏ i : Fin N, ∏ j ∈ Ioi i, 2 * Real.sin (π * ((j : ℝ) - (i : ℝ)) / ((k + N : ℕ) : ℝ))

end ChernSimons
