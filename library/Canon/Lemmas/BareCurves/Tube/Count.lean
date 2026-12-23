/-
Lemmas only: the count of the curves in the standard tube.
-/
import Canon.Homfly.IdempotentClosure
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.BareCurves.Tube.Basic
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.LowDimensionalTopology.OoguriVafa.HalfPowerSeries

/-!
# The count of the curves in the standard tube

The curves in the standard tube that wind `k` times around it bound pairs of closed braids on `k`
strands.  Their count is a combination of pairs of closed idempotents `W μ`, `W ν`, with
coefficients `Ψ μ ν` that are series in `z`.

## Main definitions

* `BareCurves.IsBraidCharacter k χ`: the coefficients `χ β μ` of the closure of a braid `β`.
* `BareCurves.IsTubeCount closes Ψ`: the count of the curves in the tube has the coefficients `Ψ`.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Manifold Set SkeinCount
open Braid (BraidGroup)
open Homfly hiding thickening
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- The closure of each braid `β` on `k` strands is the combination of the closed idempotents `W μ`,
`|μ| = k`, with the coefficients `χ β μ`, which are power series in `z = s - s⁻¹`. -/
def IsBraidCharacter (k : ℕ) (χ : BraidGroup k → YoungDiagram → ℚ⟦X⟧) : Prop :=
  ∀ (R : Type) [CommRing R] (σ : ℚ⟦X⟧ →+* R) (v s : Rˣ),
    s = Units.map σ.toMonoidHom (LowDimensionalTopology.OoguriVafa.halfPowerSeries ℚ) →
    ∀ W : YoungDiagram → ClosedSkein Annulus.region 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)),
      (∀ μ, Annulus.IsIdempotentClosure 1 v s μ (W μ)) → ∀ β,
        Annulus.braidClosure 1 v _ β = ∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = k}, σ (χ β μ) • W μ

/-- A combination of the pairs of braids `β`, `β'` on `k` strands, each with an Euler characteristic
`e`, as a series in `z`: the coefficient of the closed idempotents `W μ`, `W ν` in the sum of the
terms `z ^ (-e) ⟨β⟩ ⟨β'⟩`. -/
def pairCoeff {k : ℕ} (χ : BraidGroup k → YoungDiagram → ℚ⟦X⟧)
    (w : ℤ × BraidGroup k × BraidGroup k →₀ ℚ) (μ ν : YoungDiagram) : ℚ⸨X⸩ :=
  w.sum fun p r => HahnSeries.single (-p.1) r * (χ p.2.1 μ * χ p.2.2 ν : ℚ⟦X⟧)

/-- **The count** of the curves in the standard tube has the coefficients `Ψ`.  That is, let `f` be
a function of curves which has a value for the curves that wind `k` times around the tube, and whose
value at a curve with closed braids as its boundary is a function `G` of these braids and of the
Euler characteristic.  Then the value of `f` is a combination of values of `G` with the coefficients
`Ψ μ ν`, up to a high power of `z`. -/
def IsTubeCount (closes : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop)
    (Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩) : Prop :=
  ∀ (k : ℕ) (N : ℤ), ∃ n₀ : ℤ, ∀ n ≤ n₀, ∀ (l c c' : ℝ)
    (σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube), 0 < l → IsProductForm c c' σ →
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (f : BareMap (range tubeBrane) → V) (y : V),
      IsValue closes (areaClass σ (k * (2 * Real.pi * Real.log 2 * c))) n σ (productStructure l 1) f
        y →
      ∀ G : ℤ → BraidGroup k → BraidGroup k → V,
        (∀ u β β', IsClean (Fin 3 → ℂ) u → IsEdgeHolomorphic (productStructure l 1) u.toFun →
          n ≤ eulerCharacteristic u.carrier → HasBraids u β β' →
            f u = G (eulerCharacteristic u.carrier) β β') →
        ∃ w : ℤ × BraidGroup k × BraidGroup k →₀ ℚ,
          y = (w.sum fun p r => r • G p.1 p.2.1 p.2.2) ∧ (∀ p ∈ w.support, n ≤ p.1) ∧
            ∀ χ, IsBraidCharacter k χ → ∀ μ ν : YoungDiagram, μ.card = k → ν.card = k →
              ∀ m < N, (pairCoeff χ w μ ν - Ψ μ ν).coeff m = 0

end BareCurves
