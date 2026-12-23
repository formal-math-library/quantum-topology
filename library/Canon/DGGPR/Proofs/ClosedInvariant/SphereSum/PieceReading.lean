/-
The readings of the cuts from the graphs with two coupons.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PushedFigure
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfLift
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfPull
import Canon.Bridge.Proofs.CGP.SphereSum.StagedLinks

/-!
# Readings of the pushed cuts

A graph in coordinates pictures the glued graph and runs straight through the column across the
sphere.  With two coupons put into the column it is moved back, along the motion of the period and
the coordinates, to a reading of the pushed cut in the piece.

## Main results

* `DGGPR.SphereSum.IsSelfFigureCut.exists_pieceReading`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter Function RibbonGraphB DGGPR.Spanning
open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph SpatialFramedLink
  AmbientIsotopy SphereThree toSphereThree)
open Canon.Skein (RibbonPicture IsStraightRow columnBox Encircled.lane)
open Canon.CircleSurgery (windowMap boxShell)
open RibbonSkein.OtherBridge (labelArrow)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {M N : BordismB.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → N.carrier}
  {e : N.carrier → M.carrier} {TX : InManifold C M.orientation} {T : InManifold C N.orientation}
  {row : List (C × Bool)} {hrow : row ≠ []} {u₀ : rowObj row ⟶ 𝟙_ C} {v₀ : 𝟙_ C ⟶ rowObj row}
  {f k : ℝ → ℝ} {D : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier}

/-- **The reading of a pushed cut.**  In the coordinates `B` the graph `G` pictures the glued
graph and runs straight through the column, where the map of the surgery is the glued column; the
motion `Mo` carries the readings of the points of the pushed cut to those of their images.  Then
`G` with the two coupons in the column, moved back, misses the old link and is carried by the
reading of the piece onto a drawing of the pushed cut. -/
theorem IsSelfFigureCut.exists_pieceReading [Nonempty N.carrier]
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀) (cupFigure row hrow v₀))
    (hp : IsColumnProfile row.length f k) (hD : IsColumnPush φ₁ φ₂ k D)
    (hDo : N.orientation.Preserves N.orientation D) {L J : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → N.toOther.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → N.toOther.carrier}
    (hg : L.toLink.IsSurgeryGluing N.toOther.orientation τ ψ σ)
    {τ' : Fin J.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M.toOther.carrier}
    {σ' : Fin J.numComponents → ℝ × ℂ → M.toOther.carrier}
    (hgJ : J.toLink.IsSurgeryGluing M.toOther.orientation τ' ψ' σ')
    (hwin : ∀ w ∈ range boxShell, ‖w‖ ≤ 3 → windowMap w ∉ J.toLink.image ∧
      ψ' (toSphereThree (windowMap w)) = e (φ₁ w))
    (Mo B : AmbientIsotopy) {P : Set N.carrier} (hTP : (T.mapDiffeomorph D hDo).carrier ⊆ P)
    (hsub : P ⊆ (ψ ∘ toSphereThree) '' L.toLink.imageᶜ)
    (hMo : ∀ z ∉ L.toLink.image, ψ (toSphereThree z) ∈ P →
      Mo.toFun 1 z ∉ J.toLink.image ∧
        ∀ᶠ w in 𝓝 z, ψ' (toSphereThree (Mo.toFun 1 w)) = e (ψ (toSphereThree w)))
    {G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}
    (hdG : Disjoint (J.stage B 1).toFramedLink.image G.1.image)
    (hG : IsPicturedAlong (ψ' ∘ toSphereThree ∘ B.symm.toFun 1) G TX)
    (hstraight : IsStraightRow (RibbonPicture.ofGraph G.1) row (Encircled.lane row.length)
      (-(3 / 2)) (3 / 2))
    (hgerm : ∀ x : E3,
      x ∈ G.1.image ∩ columnBox (-(3 / 2)) (3 / 2) ∨ x ∈ columnBox (1 / 5) (4 / 5) →
      B.symm.toFun 1 =ᶠ[𝓝 x] windowMap ∘ columnPlace f k)
    {G' : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3} {f' : CouponColour C row []}
    {g' : CouponColour C [] row} (hG' : IsCouponPair G G' row f' g')
    (hf : labelArrow (⟨row, [], f'⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk u₀)
    (hf' : labelArrow (⟨[], row, g'⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk v₀) :
    ∃ (Q : InManifold.Drawing C N.orientation) (RQ : Q.diagram.Realisation),
      Q.graph = T.mapDiffeomorph D hDo ∧
      EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree)
        (Canon.RibbonValue.moved G' (Mo.trans B).symm).1
        (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
          Q.diagram.not_isFree_empty).1 := by
  set FX : E3 → M.carrier := ψ' ∘ toSphereThree ∘ B.symm.toFun 1 with hFX
  have hplace : ∀ x : E3, windowMap (columnPlace f k x) ∉ J.toLink.image ∧
      ψ' (toSphereThree (windowMap (columnPlace f k x))) = e (φ₁ (columnPlace f k x)) := fun x =>
    hwin _ (mem_range_self _) (by rw [norm_columnPlace]; linarith [(heightRadius_mem (k (x 1))).2])
  have hoff : ∀ x ∈ G.1.image, B.symm.toFun 1 x ∉ J.toLink.image := fun x hx hm =>
    disjoint_left.1 hdG
      (by rw [SpatialFramedLink.image_stage_one]
          exact ⟨_, hm, B.right_inv 1 x⟩) hx
  have hcol : IsColumnPicture φ₁ e TX row f k FX G :=
    { pictured := hG
      straight := hstraight
      germ := fun x hx => by
        filter_upwards [hgerm x hx] with y hy
        show ψ' (toSphereThree (B.symm.toFun 1 y)) = _
        rw [hy]
        exact (hplace y).2
      injOn := fun x hx y hy he => B.symm.injective_at 1
        (hgJ.injOn_comp_toSphereThree (hoff x hx) (hoff y hy) he)
      mdifferentiableAt := fun x hx =>
        ((hgJ.isLocalDiffeomorphAt_comp_toSphereThree (hoff x hx)).mdifferentiableAt (by simp)).comp
          x ((B.symm.smooth_at 1).differentiable (by simp) x).mdifferentiableAt }
  have hT : IsPushedCut φ₁ φ₂ e f k T (T.mapDiffeomorph D hDo) u₀ v₀ :=
    ⟨h.strands_push hD hDo, h.coupons_push hp hD hDo, (h.injOn_push hp hD hDo).2⟩
  have hoff' : ∀ x ∈ G'.1.image, B.symm.toFun 1 x ∉ J.toLink.image := fun x hx =>
    (hcol.image_couponPair_subset hG' hx).elim (hoff x) fun hb => by
      rw [(hgerm x (.inr hb)).self_of_nhds]
      exact (hplace x).1
  have himage := h.image_couponPair_eq hp hcol hT hG' hf hf'
  have hpts : ∀ x ∈ G'.1.image, ∃ p ∈ (T.mapDiffeomorph D hDo).carrier,
      Mo.symm.toFun 1 (B.symm.toFun 1 x) ∉ L.toLink.image ∧ pulledMap ψ Mo B x = p ∧
        e ∘ pulledMap ψ Mo B =ᶠ[𝓝 x] FX := fun x hx => by
    obtain ⟨p, hp', hpx⟩ := himage.subset (mem_image_of_mem FX hx)
    exact ⟨p, hp', exists_pulledPoints hgJ Mo B hsub hMo (hoff' x hx) (hTP hp') hpx.symm⟩
  have hpic : IsPicturedAlong (pulledMap ψ Mo B) G' (T.mapDiffeomorph D hDo) :=
    h.isPicturedAlong_couponPair hp hcol hT hG' hf hf' fun x hx => by
      obtain ⟨p, hp', hL, hFY, hev⟩ := hpts x hx
      exact ⟨hFY ▸ hp', hev, ((hg.isLocalDiffeomorphAt_comp_toSphereThree hL).contMDiffAt
        ).continuousAt.comp (f := fun y => Mo.symm.toFun 1 (B.symm.toFun 1 y))
          ((Mo.symm.smooth_at 1).continuous.comp (B.symm.smooth_at 1).continuous).continuousAt⟩
  exact exists_pulledReading hg Mo B (fun x hx => (hpts x hx).choose_spec.2.1) hpic

end DGGPR.SphereSum

end
