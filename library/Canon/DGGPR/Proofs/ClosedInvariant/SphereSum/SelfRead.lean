/-
The reading of the piece of a graph cut along a non-separating sphere.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.BallReading
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfFigureGraph

/-!
# The piece of a non-separating cut read in the period

The coupons of the piece lie inside the two balls of radius four or avoid them, so do those of an
embedded graph that it pictures, and the centre of the second ball is off the graph.  A connected
piece is therefore surgery on a link that sees the two balls in the standard chart and in the
scaled chart of the pole, the new cores and the pole off the graph.

## Main results

* `DGGPR.SphereSum.IsSelfFigureCut.coupon_cases_of_isPictureOf`: the coupons of the embedded graph.
* `DGGPR.SphereSum.IsSelfFigureCut.exists_periodRead`: the presentation.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric RibbonGraphB DGGPR.Spanning
open RibbonSkein.OtherBridge (IsPictureOf labelArrow)
open scoped Manifold ContDiff

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N : BordismB.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → N.carrier}
  {e : N.carrier → M.carrier} {TX : InManifold C M.orientation} {T : InManifold C N.orientation}

/-- The coupons of an embedded graph pictured as the graph of the piece lie inside the balls of
radius four or avoid them. -/
theorem IsSelfFigureCut.coupon_cases_of_isPictureOf {F₁ F₂ : Figure C}
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T F₁ F₂)
    {G : Canon.ClosedEmbeddedRibbonGraph C (Canon.CouponColour C) (𝓡 3) N.carrier}
    (hG : IsPictureOf G T) (c : Fin G.1.numCoupons) :
    G.1.coupon c '' Icc 0 1 ⊆ φ₁ '' ball 0 4 ∨ G.1.coupon c '' Icc 0 1 ⊆ φ₂ '' ball 0 4 ∨
      Disjoint (G.1.coupon c '' Icc 0 1) (φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4) := by
  have hw : ((fun q : unitSquare => G.1.coupon c q), labelArrow (G.1.label c)) ∈ T.coupons := by
    rw [hG.coupons_eq]
    exact ⟨c, rfl, IsSameCoupon.refl _⟩
  rw [show Icc (0 : ℝ × ℝ) 1 = unitSquare from Icc_prod_eq 0 1, image_eq_range]
  exact (h.coupon_cases hw).imp (·.trans (image_mono (ball_subset_ball (by norm_num))))
    (Or.imp (·.trans (image_mono (ball_subset_ball (by norm_num)))) id)

/-- **The piece of a non-separating cut with the figures of a row is read in the period**: a
connected piece is surgery on a link that sees the first ball in the standard chart and the second
in the scaled chart of the pole, the new cores and the pole off the graph. -/
theorem IsSelfFigureCut.exists_periodRead [ConnectedSpace N.carrier] {row : List (C × Bool)}
    {hrow : row ≠ []} {u : rowObj row ⟶ 𝟙_ C} {v : 𝟙_ C ⟶ rowObj row}
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u) (cupFigure row hrow v))
    {R : InManifold.Drawing C N.orientation} (RR : R.diagram.Realisation) (hR : R.graph = T) :
    ∃ (L : Canon.SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : Canon.SphereThree → N.carrier) (σ : Fin L.numComponents → ℝ × ℂ → N.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing N.toOther.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ T.carrier) ∧ ψ Canon.SphereThree.northPole ∉ T.carrier ∧
      (∀ w ∈ closedBall (0 : E3) 4, Canon.toSphereThree w ∉ L.toLink.sphereImage ∧
        ψ (Canon.toSphereThree w) = φ₁ w) ∧
      ∀ w ∈ closedBall (0 : E3) 4, Canon.periodTurnChart w ∉ L.toLink.sphereImage ∧
        ψ (Canon.periodTurnChart w) = φ₂ w := by
  have hG := RibbonSkein.OtherBridge.isPictureOf_embedded R RR R.isEmbeddingOn
  rw [hR] at hG
  have : ConnectedSpace N.toOther.carrier := ‹ConnectedSpace N.carrier›
  rw [hG.carrier_eq]
  exact DGGPR.SphereSum.exists_periodRead (X := N.toOther) _
    ⟨h.cut.isLocalDiffeomorph.1, h.cut.injective.1, h.cut.positive.1⟩
    ⟨h.cut.isLocalDiffeomorph.2, h.cut.injective.2, h.cut.positive.2⟩ h.cut.disjoint
    (h.coupon_cases_of_isPictureOf hG) fun hm =>
      h.centre_notMem.2 (by rwa [InManifold.support_eq_carrier, hG.carrier_eq])

end DGGPR.SphereSum

end
