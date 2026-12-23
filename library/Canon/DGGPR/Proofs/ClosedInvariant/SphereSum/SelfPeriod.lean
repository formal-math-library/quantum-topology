/-
The pushed cuts read in one period of space.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PeriodMotion
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PushedPoints
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.ReadingPicture
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfFigureGraph
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.WindowReading
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The pushed cuts in one period

The piece of a non-separating cut is read with its two balls in the standard chart and in the
scaled chart of the pole.  The glued manifold is then read beside the unit circle, the graph is
pictured there, and one motion of space carries the readings of all points of the pushed cuts to
those of their images.

## Main results

* `DGGPR.SphereSum.exists_pushedPeriod`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter Function RibbonGraphB DGGPR.Spanning
open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph SpatialFramedLink
  AmbientIsotopy SphereThree toSphereThree periodTurnChart)
open Canon.CircleSurgery (windowMap boxShell)
open scoped Manifold ContDiff Topology Real

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N : BordismB.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → N.carrier}
  {e : N.carrier → M.carrier} {TX : InManifold C M.orientation} {T₀ : InManifold C N.orientation}
  {row : List (C × Bool)} {hrow : row ≠ []} {u₀ : rowObj row ⟶ 𝟙_ C} {v₀ : 𝟙_ C ⟶ rowObj row}
  {f k : ℝ → ℝ} {D : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier}
  {A : Type*} {T : A → InManifold C N.orientation} {u : A → (rowObj row ⟶ 𝟙_ C)}
  {v : A → (𝟙_ C ⟶ rowObj row)}

/-- **The pushed cuts in one period.**  Let the piece be read with its balls in the standard
charts and new cores off the graph of one cut.  Then the glued manifold is surgery on a link of
the same signature with one component more, a flat circle of framing zero; a graph beside it
pictures the graph, and one motion carries the old link to the new one and the readings of the
points of all pushed cuts to those of their images. -/
theorem exists_pushedPeriod [Nonempty M.carrier] [Nonempty N.carrier] [Finite A]
    (h₀ : IsSelfFigureCut M N φ₁ φ₂ e TX T₀ (capFigure row hrow u₀) (cupFigure row hrow v₀))
    (h : ∀ a, IsSelfFigureCut M N φ₁ φ₂ e TX (T a) (capFigure row hrow (u a))
      (cupFigure row hrow (v a)))
    (hp : IsColumnProfile row.length f k) (hD : IsColumnPush φ₁ φ₂ k D)
    (hDo : N.orientation.Preserves N.orientation D) {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → N.toOther.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → N.toOther.carrier}
    (hg : L.toLink.IsSurgeryGluing N.toOther.orientation τ ψ σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    (hcore : ∀ i s, σ i (s, 0) ∉ T₀.carrier) :
    ∃ (L' U : SpatialFramedLink) (hap : L'.IsApart U) (hn : L'.numComponents = L.numComponents)
      (τ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → E3)
      (ψ' : SphereThree → M.toOther.carrier)
      (σ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → M.toOther.carrier)
      (Q : InManifold.Drawing C M.orientation) (RQ : Q.diagram.Realisation)
      (G₀ : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3) (Mo : AmbientIsotopy),
      (U.numComponents = 1 ∧
        (∀ i s, U.curve i s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) ∧
        ∀ i, U.framingNumber i = 0) ∧
      ((L'.join U hap).toLink.HasTubeFramings τ' (L'.join U hap).framingNumber ∧
        (L'.join U hap).toLink.IsSurgeryGluing M.toOther.orientation τ' ψ' σ' ∧
        (L'.join U hap).sigmaPos = L.sigmaPos ∧ (L'.join U hap).sigmaNeg = L.sigmaNeg) ∧
      (∀ w ∈ range boxShell, ‖w‖ ≤ 3 →
        windowMap w ∉ (L'.join U hap).toLink.image ∧
          ψ' (toSphereThree (windowMap w)) = e (φ₁ w)) ∧
      (Q.graph = TX ∧ Disjoint (L'.join U hap).toLink.image G₀.1.image ∧
        EmbeddedRibbonGraph.IsCarriedBy (ψ' ∘ toSphereThree) G₀.1
          (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
            Q.diagram.not_isFree_empty).1 ∧
        IsPicturedAlong (ψ' ∘ toSphereThree) G₀ TX) ∧
      (∀ i s, L'.curve i s = Mo.toFun 1 (L.curve (Fin.cast hn i) s)) ∧
      (∀ i, L'.framingNumber i = L.framingNumber (Fin.cast hn i)) ∧
      (⋃ a, ((T a).mapDiffeomorph D hDo).carrier) ⊆ (ψ ∘ toSphereThree) '' L.toLink.imageᶜ ∧
      ∀ z ∉ L.toLink.image, ψ (toSphereThree z) ∈ (⋃ a, ((T a).mapDiffeomorph D hDo).carrier) →
        Mo.toFun 1 z ∉ (L'.join U hap).toLink.image ∧
        ∀ᶠ w in 𝓝 z, ψ' (toSphereThree (Mo.toFun 1 w)) = e (ψ (toSphereThree w)) := by
  obtain ⟨Q, hQ⟩ := TX.exists_graph_eq
  obtain ⟨RQ⟩ := Q.diagram.exists_realisation
  obtain ⟨R, hR⟩ := T₀.exists_graph_eq
  obtain ⟨RR⟩ := R.diagram.exists_realisation
  have hc₀ := h₀.isSelfGraphCut RQ hQ RR hR
  set S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) N.toOther.carrier :=
    RR.embedded R.diagram.colourLabelling R.isEmbeddingOn R.support_subset_nhd
      R.diagram.not_isFree_empty
  set SX : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M.toOther.carrier :=
    RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
      Q.diagram.not_isFree_empty
  have hS : S.1.image = T₀.carrier := (RR.image_embedded _ _ _ _).trans <| by
    rw [← InManifold.support_eq_carrier, ← hR, InManifold.Drawing.support_graph]
  have hSX : SX.1.image = TX.carrier := (RQ.image_embedded _ _ _ _).trans <| by
    rw [← InManifold.support_eq_carrier, ← hQ, InManifold.Drawing.support_graph]
  obtain ⟨Am, L', U, hap, hn, τ', ψ', σ', hU, hL', hJ, ⟨hcoreX, hpoleX⟩, -, hwin, E, m, hm,
    hψ', hE, -, hσU, hA, hLf⟩ := hc₀.exists_windowReading hg hτ hk₁ hk₂
      (fun i s hm => hcore i s (hS.subset hm))
  obtain ⟨G₀, hdG, hcG, hpG⟩ := exists_reading_isPicturedAlong hJ.2.1 Q RQ hQ
    (fun i s hm => hcoreX i s (hSX.superset hm)) (fun hm => hpoleX (hSX.superset hm))
  -- the points of the pushed cuts
  set P := ⋃ a, ((T a).mapDiffeomorph D hDo).carrier
  have hP : IsCompact P := isCompact_iUnion fun a => by
    rw [← InManifold.support_eq_carrier]
    exact InManifold.isCompact_support _
  have hcases : ∀ y ∈ P, y ∈ φ₁ '' columnPart f 2 (14 / 5) ∨
      y ∈ φ₂ '' (Canon.sphereTurn '' columnPart f (16 / 5) (15 / 4)) ∨
      (y ∈ S.1.image ∧ y ∉ φ₁ '' closedBall 0 (heightRadius (203 / 100)) ∧
        y ∉ φ₂ '' closedBall 0 (4 / heightRadius (37 / 10))) := fun y hy => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hy
    refine ((h a).mem_push_cases hp hD hDo ha).imp_right (Or.imp_right ?_)
    rintro ⟨hy1, hey, h1, h2⟩
    exact ⟨(hc₀.apply_mem_image_iff hy1).1 (hSX.superset hey), h1, h2⟩
  have hPcore : ∀ i s, σ i (s, 0) ∉ P := fun i s hm => by
    have hball₁ : ∀ w ∈ closedBall (0 : E3) 4, φ₁ w ≠ σ i (s, 0) := fun w hw he =>
      hg.core_notMem i s ⟨_, (hk₁ w hw).1, (hk₁ w hw).2.trans he⟩
    have hball₂ : ∀ w ∈ closedBall (0 : E3) 4, φ₂ w ≠ σ i (s, 0) := fun w hw he =>
      hg.core_notMem i s ⟨_, (hk₂ w hw).1, (hk₂ w hw).2.trans he⟩
    rcases hcases _ hm with ⟨w, ⟨z, -, rfl⟩, he⟩ | ⟨_, ⟨_, ⟨z, -, rfl⟩, rfl⟩, he⟩ | ⟨hy, -, -⟩
    · refine hball₁ _ (mem_closedBall_zero_iff.2 ?_) he
      rw [comp_apply, norm_boxShell_column]
      linarith [(heightRadius_mem (z 1)).2]
    · refine hball₂ _ (mem_closedBall_zero_iff.2 ?_) he
      rw [Canon.norm_sphereTurn, comp_apply, norm_boxShell_column]
      obtain ⟨h2, -⟩ := heightRadius_mem (z 1)
      rw [div_le_iff₀ (by linarith)]
      linarith
    · exact hcore i s (hS.subset hy)
  obtain ⟨Mo, hMoL, hsub, hMo⟩ := hc₀.exists_periodMotion hg hk₁ hk₂ hn hU hL' hcoreX hm hψ' hE
    hσU hA hP hPcore hcases
  exact ⟨L', U, hap, hn, τ', ψ', σ', Q, RQ, G₀, Mo, hU, hJ, fun w hw h3 => (hwin w hw h3).2,
    ⟨hQ, hdG, hcG, hpG⟩, hMoL, hLf, hsub, fun z hz hzP =>
      ⟨(hMo z hz hzP).1, (hMo z hz hzP).2.2⟩⟩

end DGGPR.SphereSum

end
