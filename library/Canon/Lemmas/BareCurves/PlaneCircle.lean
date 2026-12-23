/-
Lemmas only: curves with boundary on the conormal of a plane circle.
-/
import Canon.Homfly.AnnulusSkein
import Canon.Lemmas.BareCurves.ScaledTube
import Canon.Lemmas.BareCurves.Tube.Count
import Canon.Lemmas.BareCurves.Value.HookContent
import Canon.Lemmas.KnotContact.Oval
import Canon.Lemmas.Young.Covers

/-!
# The conormal of a plane circle

The curves with boundary on the shifted conormal of a plane circle determine the diagonal
coefficients of the count in the standard tube.

## Main definitions

* `BareCurves.planeCircle`, `BareCurves.circleNormal`, `BareCurves.circleRadius`: the circle and its
  normal frame.
* `BareCurves.circleBrane β`: the zero section and the shifted conormal.
* `BareCurves.RingSkein a`: the skein of the solid torus over the series in `z`.
* `BareCurves.IsSplitCount`: the count of the tube consists of products.

This file contains definitions for lemmas only.
-/

open LowDimensionalTopology.OoguriVafa (halfPower)
open Homfly hiding thickening
open KnotContact SkeinCount
open scoped LaurentSeries

noncomputable section

namespace BareCurves

/-- The unit circle in the plane `x₂ = 0`. -/
def planeCircle : SpaceKnot :=
  ovalKnot 1 0 one_pos le_rfl

/-- The downward normal of the plane. -/
def circleNormal (_ : ℝ) : Space :=
  !₂[0, 0, -1]

/-- The outward normal of the circle in the plane. -/
def circleRadius (t : ℝ) : Space :=
  !₂[Real.cos t, Real.sin t, 0]

/-- The zero section and the conormal of the circle, shifted by `β`. -/
def circleBrane (β : ℝ) : thickening phaseRegion → Phase :=
  phaseBrane planeCircle (fun _ => β) 1 circleNormal circleRadius

/-- The skein of the solid torus with series in `z` as coefficients, for the framing variable
`a`. -/
abbrev RingSkein (a : ℚ⸨X⸩ˣ) : Type :=
  ClosedSkein Annulus.region 1 a⁻¹ ((halfPower ℚ : ℚ⸨X⸩) - ((halfPower ℚ)⁻¹ : ℚ⸨X⸩ˣ))

/-- The orders in `z` of the values of the functional `g` at framed links are bounded below. -/
def IsBounded {a : ℚ⸨X⸩ˣ} (g : RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩) : Prop :=
  ∃ N : ℤ, ∀ D, ∀ m < N, (g (ClosedSkein.mk 1 a⁻¹ _ D)).coeff m = 0

/-- The value of the unknot with the diagram `μ`, for the framing variable `s ^ M`. -/
def unknotValue (M : ℤ) (μ : YoungDiagram) : ℚ⸨X⸩ :=
  LaurentPolynomial.eval₂ (RingHom.id _) (halfPower ℚ ^ M) (hookContent (halfPower ℚ) μ)

/-- The functions `X p` and `Y q` of functionals **split the count** `Ψ` of the tube, up to `k₀`
windings: the combination of the values of the unknot and of a functional `g` with the coefficients
`Ψ μ ν`, for `k` windings, is the sum of the products of `X p` and `Y q`, `p + q = k`, each with the
power `p - q` of the framing variable of the unknot or of its inverse. -/
structure IsSplitCount (Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩) (a : ℚ⸨X⸩ˣ) (k₀ : ℕ) (ε : ℤˣ)
    (X Y : ℕ → (RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩) → ℚ⸨X⸩) : Prop where
  apply_zero : ∀ g, IsBounded g → X 0 g = g (ClosedSkein.mk 1 a⁻¹ _ (ClosedLink.empty _)) ∧
    Y 0 g = g (ClosedSkein.mk 1 a⁻¹ _ (ClosedLink.empty _))
  exists_partial : ∀ g, IsBounded g → ∃ h : ℕ → RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩,
    (∀ q ≤ k₀, IsBounded (h q) ∧ ∀ x, h q x = Y q (g ∘ₗ Annulus.mul 1 a⁻¹ _ x)) ∧
    ∀ k ≤ k₀, ∀ M : ℤ, ∀ W : YoungDiagram → RingSkein a,
      (∀ μ, Annulus.IsIdempotentClosure 1 a⁻¹ (halfPower ℚ) μ (W μ)) →
        ∑ μ ∈ YoungDiagram.ofCard k, ∑ ν ∈ YoungDiagram.ofCard k,
            Ψ μ ν * unknotValue M μ * g (W ν) =
          ∑ p ∈ Finset.range (k + 1),
            ((halfPower ℚ ^ (ε * M * (2 * p - k)) : ℚ⸨X⸩ˣ) : ℚ⸨X⸩) * X p (h (k - p))

end BareCurves
