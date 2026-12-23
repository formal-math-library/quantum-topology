/-
Tangles with straight ends in a collar, and squares between an arc and the wall.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Strip
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra

/-!
# Straight ends and null squares

A tangle of the punctured surface is straightened in a collar of a boundary circle when it meets
the collar only in radial segments at its ends.  A null square of one of its arcs joins that arc
to the wall over the circle in the complement of the other components.

## Main definitions

* `Skein.MarkedBridge.wallMap`: coordinates of the thickened collar, depth first.
* `Skein.MarkedBridge.depthVelocity`: the inward velocity of a collar on the boundary.
* `Skein.MarkedBridge.arcCurve`: an arc of a tangle as a curve in the thickened surface.
* `Skein.MarkedBridge.IsStraightened`, `Skein.MarkedBridge.IsNullSquare`.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}

/-- The point at depth `r` over the point `x` of the covering plane of the wall. -/
def wallMap (π : ℝ × ℝ → S.carrier) (r : ℝ) (x : ℝ × ℝ) : S.carrier × ℝ :=
  (π (x.1, r), x.2)

/-- The velocity in depth of a collar at a point of the boundary circle. -/
def depthVelocity (π : ℝ × ℝ → S.carrier) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0) ((0 : ℝ), (1 : ℝ))

/-- An arc of a tangle of the punctured surface as a curve in the thickened surface. -/
def arcCurve (α : Canon.Skein.StatedTangle S.punctured) (i : Fin α.numArcs) (t : ℝ) : S.carrier × ℝ
    :=
  inclMap S.punctured (α.arc i t).proj

/-- The ends of a tangle over the boundary circle of a collar. -/
def collarEnds (π : ℝ × ℝ → S.carrier) (α : Canon.Skein.StatedTangle S.punctured) : Set α.End :=
  {p | ((α.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}

/-- All components but the arc `i`, and the heights outside the thickening. -/
def otherSet (α : Canon.Skein.StatedTangle S.punctured) (i : Fin α.numArcs) : Set (S.carrier × ℝ) :=
  (⋃ j, range fun t => inclMap S.punctured (α.loop j t).proj) ∪
    (⋃ (j) (_ : j ≠ i), arcCurve α j '' Icc 0 1) ∪ univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ

/-- The tangle meets the closed collar only in radial segments at its ends over the outer circle:
near the end `p` it runs at speed `δ⁻¹` in depth over the point `x p`. -/
structure IsStraightened (π : ℝ × ℝ → S.carrier) (α : Canon.Skein.StatedTangle S.punctured) (δ : ℝ)
    (x : α.End → ℝ × ℝ) : Prop where
  strip : IsBoundaryStrip S π
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π stripDomain
  inward : ∀ θ, depthVelocity π θ 0 ≠ 0
  immersive : ∀ θ : ℝ, Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0))
  pos : 0 < δ
  lt_quarter : δ < 1 / 4
  straight : ∀ p ∈ collarEnds π α, ∀ τ ∈ Ico 0 (2 * δ),
    arcCurve α p.1 (cond p.2 (1 - τ) τ) = wallMap π (τ / δ) (x p)
  arc_collar : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arcCurve α j t).1 ∈ closedCollar π →
    ∃ b, (j, b) ∈ collarEnds π α ∧ cond b (1 - t) t ≤ δ
  loop_collar : ∀ j t, ((α.loop j t).proj.1 : S.carrier) ∉ closedCollar π

/-- A square whose bottom is the arc `i`, whose three other sides lie in the wall over one circle
along an arc `w` which is horizontal near its ends, and which meets the arc only in the bottom
and misses everything else. -/
structure IsNullSquare (π : ℝ × ℝ → S.carrier) (α : Canon.Skein.StatedTangle S.punctured)
    (i : Fin α.numArcs) (x : α.End → ℝ × ℝ) (w : ℝ → ℝ × ℝ)
    (Q : ℝ × ℝ → S.carrier × ℝ) : Prop where
  mem_collarEnds : ∀ b, (i, b) ∈ collarEnds π α
  continuousOn_side : ContinuousOn w (Icc 0 3)
  side_injective : ∀ s ∈ Icc (0 : ℝ) 3, ∀ s' ∈ Icc (0 : ℝ) 3, ∀ k : ℤ,
    w s = w s' + ((k : ℝ), 0) → s = s'
  side_first : w 0 = x (i, true)
  side_last : ∃ k : ℤ, w 3 = x (i, false) + ((k : ℝ), 0)
  horizontal_first : ∃ d, ∀ s ∈ Icc (0 : ℝ) 1, w s = w 0 + (s * d, 0)
  horizontal_last : ∃ d, ∀ s ∈ Icc (0 : ℝ) 1, w (3 - s) = w 3 + (s * d, 0)
  side_height : ∀ s ∈ Icc (0 : ℝ) 3, (w s).2 ∈ Ioo (0 : ℝ) 1
  side_avoid : ∀ s ∈ Icc (0 : ℝ) 3, ∀ p ∈ collarEnds π α, p.1 ≠ i → ∀ k : ℤ,
    w s ≠ x p + ((k : ℝ), 0)
  continuousOn : ContinuousOn Q (Icc 0 1 ×ˢ Icc 0 1)
  bottom : ∀ t ∈ Icc (0 : ℝ) 1, Q (t, 0) = arcCurve α i t
  right : ∀ s ∈ Icc (0 : ℝ) 1, Q (1, s) = wallMap π 0 (w s)
  top : ∀ s ∈ Icc (0 : ℝ) 1, Q (1 - s, 1) = wallMap π 0 (w (1 + s))
  left : ∀ s ∈ Icc (0 : ℝ) 1, Q (0, 1 - s) = wallMap π 0 (w (2 + s))
  off_arc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < p.2 → Q p ∉ arcCurve α i '' Icc 0 1
  off : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Q p ∉ otherSet α i

end Skein.MarkedBridge
