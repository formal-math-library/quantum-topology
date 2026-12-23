/-
Cobordisms between knots of the three-sphere, their genus and the local maxima of their height.
-/
import Canon.Knot.Cobordism
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.LocalExtr

/-!
# Knot cobordisms in the 3-sphere times an interval

A knot cobordism from a knot `K₀` to a knot `K₁` of the 3-sphere is a compact oriented surface in
`S³ × [0, 1]`, properly embedded, whose oriented boundary is `-K₀ × {0}` and `K₁ × {1}`.  As for
link cobordisms in `ℝ³ × [0, 1]`, the surface is recorded with two half-infinite cylinders beyond
its ends and its orientation is presented by a coframe; here the 3-sphere is the unit sphere of
`ℝ⁴`, so the surface is a subset of `ℝ⁴ × ℝ`.

## Main definitions

* `Knot.SphereCobordism K₀ K₁`: oriented knot cobordisms from `K₀` to `K₁`.
* `Knot.SphereCobordism.HasGenus S g`: `S` is connected, of genus `g`.
* `Knot.SphereCobordism.IsMorse S f`: `f`, by default the height, is a Morse function on the
  bordism `S`.
* `Knot.SphereCobordism.maxima S`: the local maxima of the height on `S`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- An oriented knot cobordism from the knot `K₀` to the knot `K₁` of the 3-sphere: a compact
oriented smooth surface properly embedded in `S³ × [0, 1]` with oriented boundary
`-(K₀ × {0}) ⊔ K₁ × {1}`.

* `carrier` is the surface together with the cylinders `K₀ × (-∞, 0]` and `K₁ × [1, ∞)`, a subset
  of `S³ × ℝ` inside `ℝ⁴ × ℝ`.
* `coframe` is a pair of fields of linear forms whose exterior product orients the surface; only
  its sign on the tangent planes of the surface counts.
* Every point of `carrier` lies in a smooth parametrized piece of `carrier` on which `coframe` is
  positive, so `carrier` is a smoothly embedded oriented surface.
* The part of `carrier` over `[0, 1]` is compact.
* Below some positive height `carrier` is the cylinder over `K₀`, and above some height less than
  `1` it is the cylinder over `K₁`; there (upward vector, velocity of the knot) is a positive
  frame.  With boundaries oriented outward normal first this says that the boundary over `0` is
  `-K₀` and that over `1` is `K₁`.

The surface may be disconnected and may have closed components.

See more: jmz-knot-cobordisms-bridge p.5
Convention: the surface is a product near its two ends, prolonged by cylinders beyond them, the collared form of a proper embedding; its orientation is presented by a coframe; the outward normal comes first; connectedness is left to `Knot.SphereCobordism.HasGenus`. -/
structure SphereCobordism
    (K₀ K₁ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) where
  /-- The surface, prolonged by cylinders below height `0` and above height `1`. -/
  carrier : Set (EuclideanSpace ℝ (Fin 4) × ℝ)
  /-- Two fields of linear forms whose exterior product orients the surface. -/
  coframe :
    EuclideanSpace ℝ (Fin 4) × ℝ →
      ((EuclideanSpace ℝ (Fin 4) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 4) × ℝ) →L[ℝ] ℝ)
  /-- The surface lies in the product of the unit sphere and the line. -/
  norm_eq_one' : ∀ p ∈ carrier, ‖p.1‖ = 1
  /-- Every point lies in a parametrized piece of the surface on which `coframe` is positive. -/
  exists_chart' : ∀ p ∈ carrier, ∃ V φ, IsPositiveChart carrier coframe V φ ∧ p ∈ φ '' V
  /-- The part of the surface between heights `0` and `1` is compact. -/
  isCompact' : IsCompact (carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})
  /-- Near and below height `0` the surface is the cylinder over `K₀`, oriented so that the upward
  vector followed by the velocity of `K₀` is positive. -/
  bottom' : ∃ ε > 0, ∀ t < ε, (∀ x, (x, t) ∈ carrier ↔ x ∈ Subtype.val '' K₀.carrier) ∧
    ∀ s, 0 < wedge (coframe ((K₀ 0 s : EuclideanSpace ℝ (Fin 4)), t)) (0, 1)
      (deriv (fun r => (K₀ 0 r : EuclideanSpace ℝ (Fin 4))) s, 0)
  /-- Near and above height `1` the surface is the cylinder over `K₁`, oriented so that the upward
  vector followed by the velocity of `K₁` is positive. -/
  top' : ∃ ε > 0, ∀ t > 1 - ε, (∀ x, (x, t) ∈ carrier ↔ x ∈ Subtype.val '' K₁.carrier) ∧
    ∀ s, 0 < wedge (coframe ((K₁ 0 s : EuclideanSpace ℝ (Fin 4)), t)) (0, 1)
      (deriv (fun r => (K₁ 0 r : EuclideanSpace ℝ (Fin 4))) s, 0)

namespace SphereCobordism

variable {K₀ K₁ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The compact surface of a knot cobordism: the part of its carrier in `S³ × [0, 1]`. -/
def surface (S : SphereCobordism K₀ K₁) : Set (EuclideanSpace ℝ (Fin 4) × ℝ) :=
  S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- The knot cobordism `S` is connected of genus `g`: its surface is a connected orientable
surface of genus `g` with two boundary circles.

See more: jmz-knot-cobordisms-bridge p.5
Convention: the genus of a knot cobordism is that of its surface, read only for connected surfaces; a disconnected cobordism has no genus. -/
def HasGenus (S : SphereCobordism K₀ K₁) (g : ℕ) : Prop :=
  Surface.IsOfType S.surface g 2 0

/-- The point `p` is a critical point of `f` on the knot cobordism `S`: in some positive
parametrized piece of the surface around `p` the differential of `f` vanishes at `p`. -/
def IsCriticalPoint (S : SphereCobordism K₀ K₁) (f : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × ℝ) : Prop :=
  ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧
    ∃ q ∈ V, φ q = p ∧ fderiv ℝ (fun r => f (φ r)) q = 0

/-- The function `f` is a Morse function on the knot cobordism `S`, a bordism from `K₀` to `K₁`.

* `f` is smooth in every positive parametrized piece of the surface.
* `f` is compatible with the bordism: for some `t₀ < t₁`, both regular values, it takes the
  surface into `[t₀, t₁]`, and its level sets at `t₀` and `t₁` are `K₀ × {0}` and `K₁ × {1}`.
* `f` has only finitely many critical points on the surface, and at each of them its second
  derivative is non-degenerate.

When `f` is left out it is the height `(x, t) ↦ t`.

See more: jmz-knot-cobordisms-bridge p.5
See more: freed-cobordism-hypothesis p.7
See more: juhasz-tqft-via-surgery p.11
Convention: `f` is given on the ambient space and is smooth along the surface prolonged by its collars, as every smooth function on the compact surface extends to such an `f`; it defaults to the height, the function whose maxima the source counts; critical values may coincide. -/
structure IsMorse (S : SphereCobordism K₀ K₁)
    (f : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ := Prod.snd) : Prop where
  /-- The function is smooth along the surface. -/
  contDiffOn' : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
    ContDiffOn ℝ ∞ (fun r => f (φ r)) V
  /-- The function runs between two regular values whose level sets are the two ends. -/
  exists_levels' : ∃ t₀ t₁, t₀ < t₁ ∧ Set.MapsTo f S.surface (Set.Icc t₀ t₁) ∧
    S.surface ∩ f ⁻¹' {t₀} = (Subtype.val '' K₀.carrier) ×ˢ {0} ∧
    S.surface ∩ f ⁻¹' {t₁} = (Subtype.val '' K₁.carrier) ×ˢ {1} ∧
    ∀ p ∈ S.surface, f p = t₀ ∨ f p = t₁ → ¬ S.IsCriticalPoint f p
  /-- The function has finitely many critical points on the surface. -/
  finite' : {p ∈ S.surface | S.IsCriticalPoint f p}.Finite
  /-- Every critical point of the function on the surface is non-degenerate. -/
  nondegenerate' : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V, φ q ∈ S.surface →
    fderiv ℝ (fun r => f (φ r)) q = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun r => f (φ r)) q)

/-- The local maxima of the height on the knot cobordism `S`: the points of the surface strictly
between the heights `0` and `1` at which the height restricted to the surface has a local
maximum.  For a Morse height these are the critical points of index `2`.

See more: jmz-knot-cobordisms-bridge p.5
Convention: interior local maxima only, the boundary circle over `1` not counted. -/
def maxima (S : SphereCobordism K₀ K₁) : Set (EuclideanSpace ℝ (Fin 4) × ℝ) :=
  {p ∈ S.carrier | 0 < p.2 ∧ p.2 < 1 ∧ IsLocalMaxOn Prod.snd S.carrier p}

end SphereCobordism

end Knot
