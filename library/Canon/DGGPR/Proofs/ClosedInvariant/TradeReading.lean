/-
A presentation of the first manifold of a trade that sees the column.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.BallReading
import Canon.DGGPR.Proofs.ClosedInvariant.TradeInsert
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.Skein.SpaceLocalDiffeomorph

/-!
# A presentation that sees the column of a trade

The coordinates of the column followed by the chart are a positive ball in a model of the first
manifold of a trade.  The manifold is surgery on a link of space off the ball of radius four,
which is carried onto this ball, with new cores and point at infinity off the graph of the
cobordism and so off the graph of the trade and the core.

## Main results

* `DGGPR.Spanning.IsSurgeryTrade.chart_ball`: the ball.
* `DGGPR.Spanning.IsSurgeryTrade.exists_reading`: the presentation.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function Metric
open RibbonSkein.OtherBridge (isPictureOf_embedded labelArrow)
open Canon (SpatialFramedLink SphereThree toSphereThree)
open Canon.Skein (closedBox columnBox)

noncomputable section

universe v u

namespace DGGPR.Spanning

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates keep the standard orientation. -/
theorem preservesAt_columnCoords (v : E3) : (Manifold.Orientation.euclidean 3).PreservesAt
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) columnCoords v := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) finrank_space
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Module.Basis.ofEquivFun spaceCoord)
    (Module.Basis.orientation_reindex _ _).symm rfl ?_
  have hfun : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) columnCoords v
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      fun i => fderiv ℝ columnCoords v (EuclideanSpace.single i 1) := by
    funext i
    rw [mfderiv_eq_fderiv, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  refine lt_of_lt_of_eq ?_ ((congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun).trans
    (det_spaceBasis _)).symm
  obtain ⟨A, hA, B, hB, K, hK, hd⟩ := exists_fderiv_columnCoords v
  simp [hd, det3]
  positivity

/-- A point of a surgery off the new cores and the point at infinity is a point of space off the
link. -/
theorem mem_image_compl_of_notMem {X : Canon.ClosedOrientedManifold 3} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.carrier}
    (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ) {y : X.carrier}
    (hσ : ∀ i t, σ i (t, 0) ≠ y) (hN : ψ SphereThree.northPole ≠ y) :
    y ∈ (ψ ∘ toSphereThree) '' L.toLink.imageᶜ := by
  rcases hg.cover y with ⟨q, hq, rfl⟩ | ⟨i, t, e⟩
  · obtain ⟨x, rfl⟩ : q ∈ range toSphereThree :=
      Canon.range_toSphereThree.symm ▸ fun e => hN (congrArg ψ (mem_singleton_iff.1 e).symm)
    exact ⟨x, fun hx => hq (mem_image_of_mem _ hx), rfl⟩
  · exact absurd e (hσ i t)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {G : C} {p : C × Bool}
  {f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
    RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))}
  {V W : DecoratedCobordism S S'} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
  {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
  (h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
    graph rest)
  (M : BordismB.ClosedOrientedManifold 3)
  (fV : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
  (hV : V.toBordismB.orientation.Preserves M.orientation fV)

include h hV

/-- **The column seen as a ball.** -/
theorem IsSurgeryTrade.chart_ball :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fV ∘ χ ∘ columnCoords) ∧
      Injective (fV ∘ χ ∘ columnCoords) ∧
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) M.toOther.orientation
        (fV ∘ χ ∘ columnCoords) := by
  have hc : ∀ v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (columnCoords v) := fun v =>
    h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (h.columnCoords_mem v))
  have hcc : ∀ v, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ columnCoords v :=
    contDiff_columnCoords.contMDiff
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (fV ∘ χ ∘ columnCoords) := fun v =>
    (fV.contMDiff _).comp v ((hc v).comp v (hcc v))
  have ho : (Manifold.Orientation.euclidean 3).Preserves M.orientation (fV ∘ χ ∘ columnCoords) :=
    fun v => (hV _).comp
      ((h.preservesAt _ (h.columnCoords_mem v)).comp (preservesAt_columnCoords v)
        ((hc v).mdifferentiableAt (by simp)) ((hcc v).mdifferentiableAt (by simp)))
      (fV.mdifferentiable (by simp) _)
      (((hc v).mdifferentiableAt (by simp)).comp v ((hcc v).mdifferentiableAt (by simp)))
  refine ⟨fun v => Skein.CoreTube.isLocalDiffeomorphAt_of_preserves hs ho v, fun a b e =>
    columnCoords_injective (h.injOn (h.columnCoords_mem a) (h.columnCoords_mem b)
      (fV.injective e)), ?_⟩
  rw [← Manifold.Orientation.toOther_euclidean]
  exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 ho

/-- **The presentation.** -/
theorem IsSurgeryTrade.exists_reading [ConnectedSpace M.carrier]
    (Q : InManifold.Drawing C M.orientation) (RQ : Q.diagram.Realisation)
    (hQ : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (fV.symm ∘ Q.chart) Q.diagram.figure =
      V.graph.figure) :
    ∃ (L : SpatialFramedLink) (t' : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ₀ : SphereThree → M.toOther.carrier)
      (σ' : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier),
      L.toLink.HasTubeFramings t' L.framingNumber ∧
      L.toLink.IsSurgeryGluing M.toOther.orientation t' ψ₀ σ' ∧
      (∀ v ∈ closedBall (0 : E3) 4,
        v ∉ L.toLink.image ∧ ψ₀ (toSphereThree v) = fV (χ (columnCoords v))) ∧
      Q.chart '' Q.diagram.support ⊆ (ψ₀ ∘ toSphereThree) '' L.toLink.imageᶜ ∧
      (∀ ζ ∈ (graph ⊔ coreFigure (τ 0) G).1,
        fV ζ.1 ∈ (ψ₀ ∘ toSphereThree) '' L.toLink.imageᶜ) ∧
      ∀ w ∈ graph.2, ∀ q, fV (w.1 q) ∈ (ψ₀ ∘ toSphereThree) '' L.toLink.imageᶜ := by
  classical
  have hpic := isPictureOf_embedded Q RQ Q.isEmbeddingOn
  have himage₀ := RQ.image_embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
    Q.diagram.not_isFree_empty
  revert hpic himage₀
  generalize RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
    Q.diagram.not_isFree_empty = T
  intro hpic himage
  obtain ⟨hl, hi, ho⟩ := h.chart_ball M fV hV
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  have hfd : ∀ x ∈ (univ : Set M.carrier), MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) fV.symm x ∧
      Injective (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) fV.symm x) := fun x _ =>
    ⟨fV.symm.mdifferentiable (by simp) x,
      ((fV.symm.isLocalDiffeomorph x).bijective_mfderiv (by simp)).1⟩
  obtain ⟨himg, hcimg⟩ := image_graph_eq_of_image_eq hfd Q (subset_univ _) hQ
  have hfigT : ∀ ζ ∈ V.graph.figure.1, fV ζ.1 ∈ T.1.image := fun ζ hζ => by
    obtain ⟨z, hz, rfl⟩ := himg.superset hζ
    rw [himage, fV.apply_symm_apply]
    exact fst_mem_of_mem_strands Q Subset.rfl hz
  have hcoupT : ∀ w ∈ V.graph.figure.2, ∀ q, fV (w.1 q) ∈ T.1.image := fun w hw q => by
    obtain ⟨z, hz, rfl⟩ := hcimg.superset hw
    rw [himage]
    show fV (fV.symm (z.1 q)) ∈ _
    rw [fV.apply_symm_apply]
    exact apply_mem_of_mem_coupons Q Subset.rfl hz q
  have hcube : ∀ x ∈ closedBox, x ∈ ball (0 : E3) 4 := fun x hx =>
    closedBall_subset_ball (by norm_num) (columnBox_subset_closedBall
      (Canon.Skein.closedBox_subset_columnBox one_pos.le hx))
  have hQc : ∀ c, (∃ _ : Fin 1, T.1.coupon c '' Icc 0 1 ⊆
      (fV ∘ χ ∘ columnCoords) '' ball 0 4) ∨
      ∀ _ : Fin 1, Disjoint (T.1.coupon c '' Icc 0 1)
        ((fV ∘ χ ∘ columnCoords) '' closedBall 0 4) := fun c => by
    have hw : ((fun q : unitSquare => T.1.coupon c q, labelArrow (T.1.label c)) :
        (unitSquare → _) × Arrow C) ∈ Q.graph.coupons := hpic.coupons_eq.superset
      ⟨c, rfl, IsSameCoupon.refl (fun q : unitSquare => T.1.coupon c q)⟩
    have hm : ((fV.symm ∘ fun q : unitSquare => T.1.coupon c q, labelArrow (T.1.label c)) :
        (unitSquare → _) × Arrow C) ∈ V.graph.figure.2 := hcimg.subset ⟨_, hw, rfl⟩
    have hpt : ∀ x ∈ T.1.coupon c '' Icc 0 1, ∃ q : unitSquare, x = fV
        ((fV.symm ∘ fun q : unitSquare => T.1.coupon c q) q) := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, RibbonSkein.OtherBridge.unitSquare_eq.symm ▸ hq⟩, (fV.apply_symm_apply _).symm⟩
    rw [h.figure_eq] at hm
    rcases hm with hm | ⟨w₀, hw₀, -, hs⟩
    · refine Or.inr fun _ => disjoint_left.2 fun x hx => ?_
      rintro ⟨v, -, rfl⟩
      obtain ⟨q, e⟩ := hpt _ hx
      exact h.rest_coupons _ hm q
        ⟨columnCoords v, columnSlab_subset_column (columnCoords_mem_columnSlab v), fV.injective e⟩
    · refine Or.inl ⟨0, fun x hx => ?_⟩
      obtain ⟨q, rfl⟩ := hpt x hx
      obtain ⟨q₀, e⟩ := hs.range_eq.subset (mem_range_self q)
      simp [columnFigure, RibbonDiagramB.figure, RibbonDiagramB.legFigure, Prod.snd_iSup] at hw₀
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q₀.2
      obtain ⟨v, hv, e'⟩ := mem_image_closedBox (y := 1 / 4 + (q₀ : ℝ × ℝ).1 / 2)
        (h := 1 / 3 + (q₀ : ℝ × ℝ).2 / 3) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      refine ⟨v, hcube v hv, congrArg fV (Eq.trans ?_ e)⟩
      show χ (columnCoords v) = χ (w₀.1 q₀)
      rw [hw₀, e']
      rfl
  obtain ⟨L, t', ψ₀, σ', hτ, hg, hcore, hball, hpole⟩ :=
    DGGPR.SphereSum.exists_surgery_balls (X := M.toOther) T (l := 1)
      (φ := fun _ => fV ∘ χ ∘ columnCoords) (fun _ => ⟨hl, hi, ho⟩)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) hQc
      (k := fun _ => toSphereThree)
      (fun _ => ⟨fun x => Canon.CircleSurgery.isLocalDiffeomorphAt_toSphereThree x,
        Canon.toSphereThree_injective, Canon.preservesOrientationAt_toSphereThree⟩)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hin : ∀ v ∈ closedBall (0 : E3) 4,
      v ∉ L.toLink.image ∧ ψ₀ (toSphereThree v) = fV (χ (columnCoords v)) := fun v hv =>
    ⟨fun hm => (hball 0 v hv).1 (mem_image_of_mem _ hm), (hball 0 v hv).2⟩
  have hoff : T.1.image ⊆ (ψ₀ ∘ toSphereThree) '' L.toLink.imageᶜ := fun y hy =>
    mem_image_compl_of_notMem hg (fun i t e => hcore i t (e ▸ hy))
      fun e => hpole (fun _ ⟨v, _, e'⟩ => Canon.toSphereThree_ne_northPole v e') (e ▸ hy)
  refine ⟨L, t', ψ₀, σ', hτ, hg, hin, himage ▸ hoff, fun ζ hζ => ?_, fun w hw q => ?_⟩
  · by_cases hm : ζ.1 ∈ χ '' (columnCoords '' closedBox)
    · obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hm
      obtain ⟨hv', he⟩ := hin v (ball_subset_closedBall (hcube v hv))
      exact ⟨v, hv', he.trans (congrArg fV e)⟩
    · exact hoff (hfigT ζ ((h.mem_figure_iff_of_notMem
        (fun z hz => columnFigure_coupon_eq_off (G, true) p f hz) hm).2 hζ))
  · refine hoff (hcoupT w ?_ q)
    rw [h.figure_eq]
    exact Or.inl (h.graph_coupons_eq ▸ hw)

end DGGPR.Spanning

end
