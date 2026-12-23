/-
Figures cut along a separating sphere in models over space.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.FigureCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.Gluing

/-!
# Graphs cut along a separating sphere, figure by figure

A graph in a sum of two manifolds along a sphere has the elements of the graphs of the pieces
outside the unit balls, no coupon of a piece meets the closed collar of its ball, and the two
balls show given figures, the second one in coordinates turned about the first axis.

## Main definitions

* `DGGPR.SphereSum.IsSumFigureCut`: a graph cut along a separating sphere.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open scoped Manifold ContDiff

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph `TX` is cut along a separating sphere into the graphs `T₁` and `T₂`, whose balls
show the figures `F₁` and `F₂`. -/
structure IsSumFigureCut (M N₁ N₂ : BordismB.ClosedOrientedManifold 3) (φ₁ : E3 → N₁.carrier)
    (φ₂ : E3 → N₂.carrier) (e₁ : N₁.carrier → M.carrier) (e₂ : N₂.carrier → M.carrier)
    (TX : InManifold C M.orientation) (T₁ : InManifold C N₁.orientation)
    (T₂ : InManifold C N₂.orientation) (F₁ F₂ : Figure C) : Prop where
  /-- The manifold is cut. -/
  cut : IsJoinedSum M.toOther N₁.toOther N₂.toOther φ₁ φ₂ e₁ e₂
  /-- The chart of the first ball is a positive local diffeomorphism. -/
  chart₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₁ ∧ Canon.IsOrientationPreserving
    (Canon.standardOrientation 3) N₁.toOther.orientation φ₁
  /-- The chart of the second ball is a positive local diffeomorphism. -/
  chart₂ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₂ ∧ Canon.IsOrientationPreserving
    (Canon.standardOrientation 3) N₂.toOther.orientation φ₂
  /-- Outside the balls the ribbons of the pieces go onto those of the graph. -/
  strands : TX.strands =
    pushStrand e₁ '' {z ∈ T₁.strands | z.1 ∉ φ₁ '' closedBall 0 1} ∪
      pushStrand e₂ '' {z ∈ T₂.strands | z.1 ∉ φ₂ '' closedBall 0 1}
  /-- Outside the balls the coupons of the pieces go onto those of the graph. -/
  coupons : TX.coupons =
    {w | ∃ w₀ ∈ T₁.coupons, (∀ q, w₀.1 q ∉ φ₁ '' closedBall 0 1) ∧ w.2 = w₀.2 ∧
      IsSameCoupon (e₁ ∘ w₀.1) w.1} ∪
    {w | ∃ w₀ ∈ T₂.coupons, (∀ q, w₀.1 q ∉ φ₂ '' closedBall 0 1) ∧ w.2 = w₀.2 ∧
      IsSameCoupon (e₂ ∘ w₀.1) w.1}
  /-- No coupon of the first piece meets the closed collar. -/
  collar₁ : ∀ w ∈ T₁.coupons, ∀ q, w.1 q ∉ φ₁ '' (closedBall 0 4 \ ball 0 1)
  /-- No coupon of the second piece meets the closed collar. -/
  collar₂ : ∀ w ∈ T₂.coupons, ∀ q, w.1 q ∉ φ₂ '' (closedBall 0 4 \ ball 0 1)
  /-- What the first ball shows. -/
  ball₁ : ({z ∈ T₁.strands | z.1 ∈ φ₁ '' closedBall 0 4},
      {w ∈ T₁.coupons | ∀ q, w.1 q ∈ φ₁ '' closedBall 0 4}) =
    Figure.image (𝓡 3) (φ₁ ∘ Skein.ofCoords3) F₁
  /-- What the second ball shows. -/
  ball₂ : ({z ∈ T₂.strands | z.1 ∈ φ₂ '' closedBall 0 4},
      {w ∈ T₂.coupons | ∀ q, w.1 q ∈ φ₂ '' closedBall 0 4}) =
    Figure.image (𝓡 3) (φ₂ ∘ turnedPoint) F₂

end DGGPR.SphereSum

end
