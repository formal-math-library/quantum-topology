/-
The pictures in space of the two halves of a graph cut along a separating sphere.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PicturedAlong
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumBox
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# The halves of a flat reading of a cut graph

A graph in space that pictures a graph cut along a separating sphere runs along straight lanes
where the coordinates are carried into the collar.  It splits at two depths of the lanes: the far
half ends at a coupon just below the cube, the near half at one three units lower.

## Main definitions

* `DGGPR.SphereSum.IsFlatPicture`: a graph pictured across a collar by straight lanes.
* `DGGPR.SphereSum.IsFarHalf`, `DGGPR.SphereSum.IsNearHalf`: the two halves.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter Function RibbonGraphB
open DGGPR.Spanning
open Canon (ClosedEmbeddedRibbonGraph CouponColour collarShell)
open Canon.Skein (RibbonPicture IsStraightRow columnBox flatCoupon)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Along `FX` the graph `G` pictures `TX`, and `b` carries space onto the reading: on a ball of
radius ten it is the box, the ribbons at distances between those of the depths five and one half
are the lanes of the row, framed in the plane, what is nearer lies in the cube and what is
further off it, and on each side of the collar the map is a glued reading of that piece. -/
structure IsFlatPicture {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} (φ₁ : E3 → N₁.carrier)
    (φ₂ : E3 → N₂.carrier) (e₁ : N₁.carrier → M.carrier) (e₂ : N₂.carrier → M.carrier)
    (TX : InManifold C M.orientation) (row : List (C × Bool)) (w k : ℝ → ℝ) (b : E3 → E3)
    (FX : E3 → M.carrier) (F₁ : E3 → N₁.carrier) (F₂ : E3 → N₂.carrier)
    (G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3) : Prop where
  /-- The graph is pictured. -/
  pictured : IsPicturedAlong FX G TX
  /-- The map does not identify points of the graph. -/
  injOn : InjOn FX G.1.image
  /-- The map is differentiable at the points of the graph. -/
  mdifferentiableAt : ∀ u ∈ G.1.image, MDifferentiableAt (𝓡 3) (𝓡 3) FX u
  /-- Near the cube the coordinates are the box. -/
  coordinates : EqOn b (sumBox w k) (closedBall 0 10)
  /-- The coordinates are injective and continuous. -/
  injective : Injective b ∧ Continuous b
  /-- In the range of the lanes the ribbons are the lanes, framed in the plane. -/
  lane : ∀ d ∈ (RibbonPicture.ofGraph G.1).ribbons,
    ‖b d.framed.proj‖ ∈ Icc (11 / 10 : ℝ) (99 / 25) →
      ∃ (j : Fin row.length) (y c : ℝ), y ∈ Icc (-5) (-(1 / 2)) ∧ 0 < c ∧
        d.framed.proj = !₂[legPlace row.length j - 1 / 2, y, 0] ∧
        (d.framed.2 : E3) = Canon.Skein.RibbonLevel.lineFraming (row.get j).2 ∧
        (d.direction.2 : E3) = c • !₂[0, Canon.Skein.rowSign (row.get j), 0] ∧
        d.colour = (row.get j).1
  /-- The lanes are covered. -/
  covered : ∀ (j : Fin row.length), ∀ y ∈ Icc (-5 : ℝ) (-(1 / 2)),
    (!₂[legPlace row.length j - 1 / 2, y, 0] : E3) ∈ (RibbonPicture.ofGraph G.1).ribbonSet
  /-- Just below the cube the graph runs straight. -/
  straight : IsStraightRow (RibbonPicture.ofGraph G.1) row
    (fun j => legPlace row.length j - 1 / 2) (-(16 / 15)) (-(11 / 20))
  /-- Every coupon is nearer or further than the lanes. -/
  coupons : ∀ c, (∀ q ∈ Icc (0 : ℝ × ℝ) 1, ‖b (G.1.coupon c q)‖ < 11 / 10) ∨
    ∀ q ∈ Icc (0 : ℝ × ℝ) 1, 99 / 25 < ‖b (G.1.coupon c q)‖
  /-- What is nearer is in the cube. -/
  near : ∀ u ∈ G.1.image, ‖b u‖ < 11 / 10 → u ∈ Canon.Skein.modelBox
  /-- What is further is off the cube and its collar. -/
  far : ∀ u ∈ G.1.image, 99 / 25 < ‖b u‖ → u ∉ columnBox (-(16 / 15)) (16 / 15)
  /-- In the ball of radius four the first reading is the first chart. -/
  chart₁ : ∀ u, b u ∈ ball 0 4 → F₁ =ᶠ[𝓝 u] fun x => φ₁ (b x)
  /-- Off the unit ball the second reading is the second chart, turned. -/
  chart₂ : ∀ u, 1 < ‖b u‖ → F₂ =ᶠ[𝓝 u] fun x => φ₂ (Canon.sphereTurn (b x))
  /-- Off the unit ball the map is the first reading, glued. -/
  exterior₁ : ∀ u ∈ G.1.image, 1 < ‖b u‖ → F₁ u ∉ φ₁ '' closedBall 0 1 ∧
    FX =ᶠ[𝓝 u] (fun x => e₁ (F₁ x)) ∧ ContinuousAt F₁ u ∧
      ∀ v ∈ closedBall (0 : E3) 4, F₁ u = φ₁ v → b u = v
  /-- In the ball of radius four the map is the second reading, glued. -/
  exterior₂ : ∀ u ∈ G.1.image, ‖b u‖ < 4 → F₂ u ∉ φ₂ '' closedBall 0 1 ∧
    FX =ᶠ[𝓝 u] (fun x => e₂ (F₂ x)) ∧ ContinuousAt F₂ u ∧
      ∀ v ∈ collarShell, F₂ u = φ₂ v → b u = Canon.sphereTurn v

/-- The graph `H` is the part of `G` not nearer than the depth nine tenths, closed by a square
with the colour `f` there. -/
structure IsFarHalf (b : E3 → E3) (G H : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3)
    (row : List (C × Bool)) (f : CouponColour C row []) : Prop where
  /-- The ribbons are the far ones. -/
  ribbons : (RibbonPicture.ofGraph H.1).ribbons =
    {d ∈ (RibbonPicture.ofGraph G.1).ribbons | 99 / 50 ≤ ‖b d.framed.proj‖}
  /-- The coupons are the far ones and the square. -/
  coupons : (RibbonPicture.ofGraph H.1).coupons =
    {q ∈ (RibbonPicture.ofGraph G.1).coupons | ∀ p, 99 / 25 < ‖b (q.1 p)‖} ∪
      {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(1 / 2), -(9 / 10), 0] 1 (1 / 5) p,
        (⟨row, [], f⟩ : Canon.CouponLabel C (CouponColour C)))}

/-- The graph `K` is the part of `G` not further than the depth fourteen fifths, closed by a square
with the colour `g` there. -/
structure IsNearHalf (b : E3 → E3) (G K : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3)
    (row : List (C × Bool)) (g : CouponColour C [] row) : Prop where
  /-- The ribbons are the near ones. -/
  ribbons : (RibbonPicture.ofGraph K.1).ribbons =
    {d ∈ (RibbonPicture.ofGraph G.1).ribbons | ‖b d.framed.proj‖ ≤ 77 / 25}
  /-- The coupons are the near ones and the square. -/
  coupons : (RibbonPicture.ofGraph K.1).coupons =
    {q ∈ (RibbonPicture.ofGraph G.1).coupons | ∀ p, ‖b (q.1 p)‖ < 11 / 10} ∪
      {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(1 / 2), -(16 / 5), 0] 1 (2 / 5) p,
        (⟨[], row, g⟩ : Canon.CouponLabel C (CouponColour C)))}

end DGGPR.SphereSum

end
