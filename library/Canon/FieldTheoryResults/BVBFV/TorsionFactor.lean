/-
The torsion half-density as a monomial in `ħ`.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.FieldTheory.BVBFV.TorsionHalfDensity
import Mathlib.RingTheory.LaurentSeries

/-!
# The torsion factor of a state

In the coordinates of dual bases the half-density `T_M = ξ τ (M, ∂₁M)` is a number times an
integral power of `ħ`, since the two exponents in the phase add up to
`∑ j (-1) ^ (j + 1) β j`.  So it is a Laurent monomial, and for a coefficient space of dimension
`N` the torsion factor of a state is its `N`th power.

## Main definitions

* `FieldTheoryResults.BVBFV.torsionOrder`: the power of `ħ` in the phase.
* `FieldTheoryResults.BVBFV.IsTorsionFactor`: the monomial `T_M ^ N` in given coordinates.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}

/-- The power of `ħ` in the phase of abelian BF theory in dimension `d`: `∑ j (-1) ^ (j + 1) β j`
over `j ≤ d`. -/
def torsionOrder (d : ℕ) (β : ℕ → ℕ) : ℤ :=
  ∑ j ∈ Finset.range (d + 1), (j : ℤ) * (-1) ^ (j + 1) * (β j : ℤ)

/-- The Laurent monomial `κ` is the **torsion factor of the state** of a theory with `N` field
components, `∏ i ≤ N, T_M^(kᵢ)` with every shift `kᵢ = 1`, so `T_M ^ N`, in the coordinates `c`:
for the torsion `t` of `(M, ∂₁M)` in the bases of `c` it is the `N`th power of the phase at
`ħ = 1` times `t`, times `ħ` to `N` times the order of the phase. It is the `N`th power of the
Laurent monomial whose value at every `ħ > 0` is the source's `T_M = ξ τ(M, ∂₁M)` in these
coordinates (`FieldTheoryResults.BVBFV.isTorsionFactor_iff`).

See more: cmr-perturbative-quantum-gauge p.50
See more: cmr-perturbative-quantum-gauge p.38
Convention: all shifts `kᵢ` are one, so the product over components of p.50 is the `N`th power and `N = 1` gives `T_M` of p.38 (test isTorsionFactor_one_value); evaluated in the coordinates of dual bases, up to sign, here without one; `ħ` is formal, the phase being a monomial in it. -/
def IsTorsionFactor (c : ResidualBases gf) (N : ℕ) (κ : LaurentSeries ℂ) : Prop :=
  ∃ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)) (t : ℝ),
    (∀ p : Fin (n + 2), ∃ e : k p = c.rank p, ∀ j, h p j = c.basisA p (Fin.cast e j)) ∧
    IsRelativeTorsion P h t ∧
    κ = HahnSeries.single ((N : ℤ) * torsionOrder (n + 1) k) ((phase (n + 1) 1 k * (t : ℂ)) ^ N)

end FieldTheoryResults.BVBFV
