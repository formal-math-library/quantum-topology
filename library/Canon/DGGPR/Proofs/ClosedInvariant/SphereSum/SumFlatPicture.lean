/-
A reading of a separating cut moved onto the box is flat.
-/
import Canon.Bridge.Proofs.CGP.SphereSum.StagedLinks
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumHalves
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumRead

/-!
# Flat pictures from readings of separating cuts

Two separated links read a cut and a motion of space is the box near the cube.  A graph that the
moved reading pictures, with straight lanes at the depths of the collar, is a flat picture of the
graph of the sum: everything else that a flat picture asks for is a property of the reading.

## Main results

* `DGGPR.SphereSum.IsSumRead.isFlatPicture`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter Function RibbonGraphB
open DGGPR.Spanning
open Canon (ClosedEmbeddedRibbonGraph CouponColour SpatialFramedLink SphereThree toSphereThree)
open Canon.Skein (RibbonPicture IsStraightRow columnBox)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier} {φ₂ : E3 → N₂.carrier}
  {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier} {TX : InManifold C M.orientation}
  {L₁ L₂ : SpatialFramedLink} {τ₁ : Fin L₁.numComponents → ℝ × ℂ → E3}
  {τ₂ : Fin L₂.numComponents → ℝ × ℂ → E3} {ψ₁ : SphereThree → N₁.toOther.carrier}
  {ψ₂ : SphereThree → N₂.toOther.carrier}
  {σ₁ : Fin L₁.numComponents → ℝ × ℂ → N₁.toOther.carrier}
  {σ₂ : Fin L₂.numComponents → ℝ × ℂ → N₂.toOther.carrier} {hap : L₁.IsApart L₂}
  {ψ : SphereThree → M.toOther.carrier}
  {σ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → M.toOther.carrier}
  {row : List (C × Bool)} {w k : ℝ → ℝ} {B : Canon.AmbientIsotopy}
  {G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}

/-- **A moved reading is flat.**  The graph is pictured beside the moved links, the motion is the
box near the cube and the ribbons run along straight lanes at the depths of the collar; then the
reading pictures it flatly, in the coordinates given by the motion. -/
theorem IsSumRead.isFlatPicture
    (R : IsSumRead φ₁ φ₂ e₁ e₂ TX L₁ L₂ τ₁ τ₂ ψ₁ ψ₂ σ₁ σ₂ hap ψ σ)
    (hB : EqOn (B.toFun 1) (sumBox w k) (closedBall 0 10))
    (hdG : Disjoint ((L₁.join L₂ hap).stage B.symm 1).toFramedLink.image G.1.image)
    (hpic : IsPicturedAlong (ψ ∘ toSphereThree ∘ B.toFun 1 : E3 → M.carrier) G TX)
    (hlane : ∀ d ∈ (RibbonPicture.ofGraph G.1).ribbons,
      ‖B.toFun 1 d.framed.proj‖ ∈ Icc (11 / 10 : ℝ) (99 / 25) →
        ∃ (j : Fin row.length) (y c : ℝ), y ∈ Icc (-5) (-(1 / 2)) ∧ 0 < c ∧
          d.framed.proj = !₂[legPlace row.length j - 1 / 2, y, 0] ∧
          (d.framed.2 : E3) = Canon.Skein.RibbonLevel.lineFraming (row.get j).2 ∧
          (d.direction.2 : E3) = c • !₂[0, Canon.Skein.rowSign (row.get j), 0] ∧
          d.colour = (row.get j).1)
    (hcovered : ∀ (j : Fin row.length), ∀ y ∈ Icc (-5 : ℝ) (-(1 / 2)),
      (!₂[legPlace row.length j - 1 / 2, y, 0] : E3) ∈ (RibbonPicture.ofGraph G.1).ribbonSet)
    (hstraight : IsStraightRow (RibbonPicture.ofGraph G.1) row
      (fun j => legPlace row.length j - 1 / 2) (-(16 / 15)) (-(11 / 20)))
    (hcoupons : ∀ c, (∀ q ∈ Icc (0 : ℝ × ℝ) 1, ‖B.toFun 1 (G.1.coupon c q)‖ < 11 / 10) ∨
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, 99 / 25 < ‖B.toFun 1 (G.1.coupon c q)‖)
    (hnear : ∀ u ∈ G.1.image, ‖B.toFun 1 u‖ < 11 / 10 → u ∈ Canon.Skein.modelBox)
    (hfar : ∀ u ∈ G.1.image, 99 / 25 < ‖B.toFun 1 u‖ → u ∉ columnBox (-(16 / 15)) (16 / 15)) :
    IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k (B.toFun 1)
      (ψ ∘ toSphereThree ∘ B.toFun 1 : E3 → M.carrier)
      (ψ₁ ∘ toSphereThree ∘ B.toFun 1 : E3 → N₁.carrier)
      (ψ₂ ∘ toSphereThree ∘ B.toFun 1 : E3 → N₂.carrier) G := by
  set b := B.toFun 1
  have hb : Continuous b := (B.smooth_at 1).continuous
  have hoff : ∀ u ∈ G.1.image, b u ∉ (L₁.join L₂ hap).toLink.image := fun u hu hm =>
    disjoint_left.1 hdG ((SpatialFramedLink.image_stage_one _ B.symm).ge
      ⟨b u, hm, B.left_inv 1 u⟩) hu
  exact
    { pictured := hpic
      injOn := fun x hx y hy e => B.injective_at 1
        (R.gluing.injOn_comp_toSphereThree (hoff x hx) (hoff y hy) e)
      mdifferentiableAt := fun u hu =>
        ((R.gluing.isLocalDiffeomorphAt_comp_toSphereThree (hoff u hu)).mdifferentiableAt
          (by simp)).comp u ((B.smooth_at 1).contMDiff.mdifferentiableAt (by simp))
      coordinates := hB
      injective := ⟨B.injective_at 1, hb⟩
      lane := hlane
      covered := hcovered
      straight := hstraight
      coupons := hcoupons
      near := hnear
      far := hfar
      chart₁ := fun u hu => (R.eventuallyEq_chart₁ hu).comp_tendsto hb.continuousAt
      chart₂ := fun u hu => (R.eventuallyEq_chart₂ hu).comp_tendsto hb.continuousAt
      exterior₁ := fun u hu h1 => by
        obtain ⟨hm, hev, hc, huniq⟩ := R.exterior₁ (hoff u hu) h1
        exact ⟨hm, hev.comp_tendsto hb.continuousAt, hc.comp hb.continuousAt, huniq⟩
      exterior₂ := fun u hu h4 => by
        obtain ⟨hm, hev, hc, huniq⟩ := R.exterior₂ (hoff u hu) h4
        exact ⟨hm, hev.comp_tendsto hb.continuousAt, hc.comp hb.continuousAt, huniq⟩ }

end DGGPR.SphereSum

end
