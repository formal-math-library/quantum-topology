/-
The motivic generating series of a symmetric quiver.
-/
import Mathlib.Data.Finsupp.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The motivic generating series of a symmetric quiver

A symmetric quiver is given by the symmetric matrix of the numbers of its arrows; integer entries
of either sign are allowed, which amounts to a shift of the framing.

* `KnotsQuivers.quadraticForm C d`: the number `d · C · d`.
* `KnotsQuivers.eulerForm C d`: the value `∑ d i ² - d · C · d` of the Euler form at `(d, d)`.
* `KnotsQuivers.motivicSeries C`: the series
  `∑ (-q) ^ (-⟨d, d⟩) x ^ d ∏_i ∏_{k ≤ d i} 1 / (1 - q ^ (-2 k))`.
-/

noncomputable section

namespace KnotsQuivers

open Matrix

variable {σ : Type*} [Fintype σ]

/-- The value `d · C · d = ∑ C i j d i d j` of the quadratic form of a matrix at a dimension
vector. -/
def quadraticForm (C : Matrix σ σ ℤ) (d : σ →₀ ℕ) : ℤ :=
  (fun i => (d i : ℤ)) ⬝ᵥ C *ᵥ fun i => (d i : ℤ)

/-- The Euler form of the quiver with matrix of arrows `C` at `(d, d)`:
`⟨d, d⟩ = ∑ (δ i j - C i j) d i d j`. -/
def eulerForm (C : Matrix σ σ ℤ) (d : σ →₀ ℕ) : ℤ :=
  (∑ i, (d i : ℤ) ^ 2) - quadraticForm C d

/-- The motivic generating series `P_C` of a symmetric quiver with matrix of arrows `C`: the
power series in one variable for each vertex whose coefficient at the dimension vector `d` is
`(-q) ^ (-⟨d, d⟩) ∏_i ∏_{1 ≤ k ≤ d i} 1 / (1 - q ^ (-2 k))`, an element of `ℚ(q)`, with
`⟨d, d⟩` the Euler form of the quiver.

See more: krss-knots-quivers-correspondence p.11
See more: krss-knots-quivers-correspondence p.12
See more: stosic-wedrich-rational-links-dt p.2
Convention: any square integer matrix is admitted, a symmetric one with nonnegative entries being a quiver. The same series is `∑ (-q) ^ (d · C · d) (q x) ^ d / ∏ (q²; q²)_{d i}`. -/
def motivicSeries (C : Matrix σ σ ℤ) : MvPowerSeries σ (RatFunc ℚ) := fun d =>
  (-RatFunc.X) ^ (-eulerForm C d) *
    ∏ i, ∏ k ∈ Finset.Icc 1 (d i), (1 - RatFunc.X ^ (-2 * (k : ℤ)))⁻¹

end KnotsQuivers
