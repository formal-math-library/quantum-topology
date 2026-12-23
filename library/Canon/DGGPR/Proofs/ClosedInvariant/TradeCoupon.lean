/-
The coupon for which a knot beside a graph is traded.
-/
import Canon.Bridge.Proofs.CGP.SphereSum.StagedLinks
import Canon.Bridge.Proofs.SpinModular.Pair.Loops
import Canon.Bridge.Proofs.SpinModular.Pair.Motion
import Canon.DGGPR.Proofs.ClosedInvariant.CarriedDrawing
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PictureDrawing
import Canon.DGGPR.Proofs.ClosedInvariant.TradeInsert
import Canon.DGGPR.Proofs.ClosedInvariant.TradePush
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder

/-!
# The coupon for which a knot beside a graph is traded
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function Metric
open Canon TensorCat Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

universe v

namespace DGGPR.Spanning

section Generic

universe u w

abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two groups of loops may be added in either order. -/
theorem withLoops_comm_isIsotopic (T : Canon.Skein.RibbonLevel.ClosedGraph C)
    (A B : FramedLink (𝓡 3) E3) (a : Fin A.numComponents → C) (b : Fin B.numComponents → C)
    (hA : Disjoint A.image T.1.image) (hB : Disjoint B.image T.1.image)
    (hAB : Disjoint A.image B.image)
    (h₁ : Disjoint B.image (RibbonValue.withLoops T A a hA).1.image)
    (h₂ : Disjoint A.image (RibbonValue.withLoops T B b hB).1.image) :
    (RibbonValue.withLoops (RibbonValue.withLoops T A a hA) B b h₁).IsIsotopic
      (RibbonValue.withLoops (RibbonValue.withLoops T B b hB) A a h₂) := by
  let e : Fin (A.union B hAB).numComponents ≃ Fin A.numComponents ⊕ Fin B.numComponents :=
    finSumFinEquiv.symm
  have he : ∀ i, (A.union B hAB).band i = Sum.elim A.band B.band (e i) := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · show Fin.append A.band B.band (Fin.castAdd _ j) = _
      rw [Fin.append_left]
      show _ = Sum.elim A.band B.band (finSumFinEquiv.symm (Fin.castAdd _ j))
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    · show Fin.append A.band B.band (Fin.natAdd _ j) = _
      rw [Fin.append_right]
      show _ = Sum.elim A.band B.band (finSumFinEquiv.symm (Fin.natAdd _ j))
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
  have hd : Disjoint (A.union B hAB).image T.1.image := by
    rw [FramedLink.image_union]
    exact hA.union_left hB
  refine .trans _ _ _ (.symm _ _
    (RibbonValue.withLoops_withLoops_isIsotopic e he a b hd hA h₁)) ?_
  have h := RibbonValue.withLoops_withLoops_isIsotopic (e.trans (Equiv.sumComm _ _))
    (fun i => by rw [he i]; rcases hx : e i with j | j <;> simp [hx]) b a hd hB h₂
  rwa [show (fun i => Sum.elim b a ((e.trans (Equiv.sumComm _ _)) i)) =
    fun i => Sum.elim a b (e i) from funext fun i => by
      rcases hx : e i with j | j <;> simp [hx]] at h

/-- A map that is an orientation-preserving chart of the exterior of a link. -/
theorem exterior_chart {M : BordismB.ClosedOrientedManifold 3} {L : SpatialFramedLink}
    {t' : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.toOther.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier}
    (hg : L.toLink.IsSurgeryGluing M.toOther.orientation t' ψ σ) :
    IsOpen L.toLink.imageᶜ ∧
      (∀ x ∈ L.toLink.imageᶜ,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree : E3 → M.carrier) x) ∧
      InjOn (ψ ∘ toSphereThree : E3 → M.carrier) L.toLink.imageᶜ ∧
      ∀ x ∈ L.toLink.imageᶜ, (Manifold.Orientation.euclidean 3).PreservesAt M.orientation
        (ψ ∘ toSphereThree : E3 → M.carrier) x := by
  have hs : ∀ x ∉ L.toLink.image, toSphereThree x ∉ L.toLink.sphereImage := fun x hx hm => by
    obtain ⟨y, hy, e⟩ := hm
    exact hx (toSphereThree_injective e ▸ hy)
  refine ⟨?_, fun x hx => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _
      (hg.exterior_localDiffeomorph _ (hs x hx)), fun x hx y hy e => toSphereThree_injective
        (hg.exterior_injective (hs x hx) (hs y hy) e), fun x hx => ?_⟩
  · exact L.toLink.isCompact_image.isClosed.isOpen_compl
  · have h := preservesOrientationAt_of_isPositiveFrame_single (o := M.toOther.orientation)
      (f := ψ ∘ toSphereThree) (v := x) (hg.exterior_oriented x hx)
    rw [← Manifold.Orientation.toOther_euclidean] at h
    exact (Manifold.Orientation.preservesAt_iff_other _ M.orientation _ _).2 h

/-- Figures that agree in a manifold agree after a further map. -/
theorem image_comp_congr {A B X : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A] [IsManifold (𝓡 3) ∞ A]
    [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B] [IsManifold (𝓡 3) ∞ B]
    {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]
    {oA : Manifold.Orientation (𝓡 3) A} {oB : Manifold.Orientation (𝓡 3) B}
    (P : InManifold.Drawing C oA) (Q : InManifold.Drawing C oB) {f : A → B} {g : B → X}
    (hf : ∀ q ∈ P.diagram.support, MDifferentiableAt (𝓡 3) (𝓡 3) f (P.chart q))
    (hg : ∀ b, MDifferentiableAt (𝓡 3) I' g b)
    (e : RibbonGraphB.Figure.image (𝓡 3) (f ∘ P.chart) P.diagram.figure = Q.graph.figure) :
    RibbonGraphB.Figure.image I' ((g ∘ f) ∘ P.chart) P.diagram.figure =
      RibbonGraphB.Figure.image I' (g ∘ Q.chart) Q.diagram.figure := by
  have hz : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
      [IsManifold (𝓡 3) ∞ X] {o : Manifold.Orientation (𝓡 3) X} (R : InManifold.Drawing C o),
      ∀ z ∈ R.diagram.figure.1, z.1 ∈ R.diagram.support ∧
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) R.chart z.1 := fun R z hz => by
    have hs := R.diagram.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩)
    exact ⟨hs, (R.contMDiffOn_chart.contMDiffAt
      (R.isOpen_nhd.mem_nhds (R.support_subset_nhd hs))).mdifferentiableAt (by simp)⟩
  rw [Function.comp_assoc, RibbonGraphB.Figure.image_comp (I := 𝓡 3) (I' := I') (f ∘ P.chart) g _
      (fun z h => (hf _ (hz P z h).1).comp _ (hz P z h).2) (fun z _ => hg _),
    RibbonGraphB.Figure.image_comp (I := 𝓡 3) (I' := I') Q.chart g _
      (fun z h => (hz Q z h).2) (fun z _ => hg _), e, Q.figure_graph]

/-- A drawing of a figure whose points are in a set has its support there. -/
theorem chart_image_subset_of_image_eq {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {o : Manifold.Orientation (𝓡 3) X} {E' H' Y : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Y]
    [ChartedSpace H' Y] (P : InManifold.Drawing C o) (g : X → Y) (e : Y → X)
    (he : ∀ x, e (g x) = x)
    {T : Set (Σ y : Y, TangentSpace I' y × TangentSpace I' y × C) ×
      Set ((unitSquare → Y) × Arrow C)}
    (hfig : RibbonGraphB.Figure.image I' (g ∘ P.chart) P.diagram.figure = T) {A : Set X}
    (h1 : ∀ ζ ∈ T.1, e ζ.1 ∈ A) (h2 : ∀ w ∈ T.2, ∀ q, e (w.1 q) ∈ A) :
    P.chart '' P.diagram.support ⊆ A := by
  rintro _ ⟨q, hq, rfl⟩
  rw [P.diagram.support_eq_figure] at hq
  rcases hq with ⟨z, hz, rfl⟩ | hq
  · have hm := h1 _ ((congrArg Prod.fst hfig).subset ⟨z, hz, rfl⟩)
    rwa [show e ((g ∘ P.chart) z.1) = P.chart z.1 from he _] at hm
  · obtain ⟨w, hw, r, rfl⟩ := mem_iUnion₂.1 hq
    have hm := h2 ((g ∘ P.chart) ∘ w.1, w.2)
      ((congrArg Prod.snd hfig).subset ⟨w, hw, rfl, .refl _⟩) r
    rwa [show e (((g ∘ P.chart) ∘ w.1) r) = P.chart (w.1 r) from he _] at hm

/-- A pictured graph of space is carried by the identity onto a drawing of its picture. -/
theorem exists_drawing_isCarriedBy_space [BraidedCategory C] [Canon.RibbonCategory C]
    (T : Canon.Skein.RibbonLevel.ClosedGraph C)
    {T' : InManifold C (Manifold.Orientation.euclidean 3)}
    (hP : RibbonSkein.OtherBridge.IsPictureOf T T') :
    ∃ (Q : InManifold.Drawing C (Manifold.Orientation.euclidean 3))
      (RQ : Q.diagram.Realisation), Q.graph = T' ∧
      EmbeddedRibbonGraph.IsCarriedBy id T.1 (RQ.embedded Q.diagram.colourLabelling
        Q.isEmbeddingOn Q.support_subset_nhd Q.diagram.not_isFree_empty).1 := by
  obtain ⟨φ, hφ⟩ := RibbonSkein.OtherBridge.exists_upright_chart
    (o := Manifold.Orientation.euclidean 3) T (N := univ) (D₀ := id) isOpen_univ (subset_univ _)
    contMDiff_id.contMDiffOn (injOn_id _) fun x _ => by
      rw [Manifold.Orientation.toOther_euclidean]
      exact preservesOrientationAt_id x
  obtain ⟨L, hL⟩ := RibbonSkein.OtherBridge.exists_lift_graph_eq hφ hP
  obtain ⟨R⟩ := (L.drawing hφ).diagram.exists_realisation
  have h := L.isCarriedBy_embedded hφ R (𝟭 C).obj
    (Lyubashenko.Bichrome.idTransfer C).translateCoupon (L.diagram hφ).colourLabelling
    (fun _ => rfl) fun c => by
      rw [(L.diagram hφ).colourLabelling_eq_labelling]
      exact (Lyubashenko.Bichrome.idTransfer C).labelling_colouringOf T c
  exact ⟨L.drawing hφ, R, hL, (RibbonSkein.OtherBridge.isCarriedBy_of_substitute_id h).symm
    (φ := Diffeomorph.refl (𝓡 3) E3 ∞)⟩

end Generic

section Column

universe u w

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]
  {S S' : DecoratedSurface C} {G : C} {p : C × Bool}
  {f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
    RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))}
  {V W : DecoratedCobordism S S'} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
  {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
  (h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
    graph rest)
  (hleft : ∀ s ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, s) ∈ Canon.coreCircle (τ 0) ∧
    χ (1 / 2, 3 / 4, s) ∉ Canon.coreCircle (τ 0))
  {M : BordismB.ClosedOrientedManifold 3}
  (fV : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
  {f₀ : E3 → M.carrier} {O : Set E3} (hO : IsOpen O)
  (hl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₀ x) (hinj : InjOn f₀ O)
  (hor : ∀ x ∈ O, (Manifold.Orientation.euclidean 3).PreservesAt M.orientation f₀ x)
  (hball : ∀ v ∈ ball (0 : E3) 4, v ∈ O ∧ f₀ v = fV (χ (columnCoords v)))

include hl in
omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The reading in the first cobordism is smooth and immersed. -/
theorem mdifferentiableAt_reading (x : E3) (hx : x ∈ O) :
    MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) (fV.symm ∘ f₀) x ∧
      Injective (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (fV.symm ∘ f₀) x) := by
  have h' := (hl x hx).comp _ _ (fV.symm.isLocalDiffeomorph (f₀ x))
  exact ⟨h'.mdifferentiableAt (by simp), (h'.bijective_mfderiv (by simp)).1⟩

include hball in
omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- Near the ball the reading is the coordinates followed by the chart. -/
theorem reading_germ (v : E3) (hv : v ∈ ball (0 : E3) 4) :
    v ∈ O ∧ (fV.symm ∘ f₀) =ᶠ[𝓝 v] χ ∘ columnCoords :=
  ⟨(hball v hv).1, Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun x hx => by
    rw [Function.comp_apply, (hball x hx).2, fV.symm_apply_apply]
    rfl⟩

include h hleft hO hl hinj hor hball

/-- **The knot beside the graph traded for the coupon.**  With a framing homotopic to that of the
longitude the knot is the left straight line in the column, and a graph that agrees outside the
cube shows the coupon in it and is carried onto the drawing of the cobordism with the coupon. -/
theorem exists_coupon_graph (box : CouponColour C [(G, true), p] [(G, true), p])
    (harrow : RibbonSkein.OtherBridge.labelArrow
        (⟨[(G, true), p], [(G, true), p], box⟩ : CouponLabel C (CouponColour C)) =
      Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).hom ≫
        f ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).inv))
    (P : InManifold.Drawing C (Manifold.Orientation.euclidean 3))
    (hP : P.chart '' P.diagram.support ⊆ O)
    (hfig : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) ((fV.symm ∘ f₀) ∘ P.chart) P.diagram.figure =
      graph)
    (R : P.diagram.Realisation)
    (hR : ∀ q ∈ (Canon.Skein.RibbonPicture.ofGraph (R.embedded P.diagram.colourLabelling
        P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).1).ribbons,
      q.framed.proj ∈ Canon.Skein.columnBox (-(1 + 1)) (1 + 1) →
        q.framed.proj = !₂[strandPlace, q.framed.proj 1, 0] ∧
        (q.framed.2 : E3) = Canon.Skein.RibbonLevel.lineFraming p.2 ∧
        (∃ r : ℝ, 0 < r ∧ (q.direction.2 : E3) =
          (r * RibbonGraphB.outward p.2) • EuclideanSpace.single 1 1) ∧ q.colour = p.1)
    (Q₀ : InManifold.Drawing C M.orientation) (RQ₀ : Q₀.diagram.Realisation)
    (hQ₀ : Q₀.chart '' Q₀.diagram.support ⊆ f₀ '' O)
    (hQ₀fig : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (fV.symm ∘ Q₀.chart) Q₀.diagram.figure =
      V.graph.figure)
    (K : SpatialFramedLink) (eK : Fin 1 ≃ Fin K.numComponents)
    (hKO : ∀ a u, K.curve a u ∈ O)
    (hband : ∀ j u, tangentMap (𝓡 3) (𝓡 3) f₀ ⟨K.curve (eK j) u, K.framing (eK j) u⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((fV ∘ τ j) ∘ Link.tubeCover)
        ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (hd : Disjoint K.toFramedLink.image (R.embedded P.diagram.colourLabelling P.isEmbeddingOn
      P.support_subset_nhd P.diagram.not_isFree_empty).1.image) :
    ∃ (ν : Fin K.numComponents → ℝ → E3) (hν : ∀ a, IsFraming (K.curve a) (ν a))
      (hd₁ : Disjoint (⟨K.toLink, ν, hν⟩ : SpatialFramedLink).toFramedLink.image
        (R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
          P.diagram.not_isFree_empty).1.image)
      (RX : Canon.Skein.RibbonLevel.ClosedGraph C),
      (∀ a, AreFramingsHomotopic (K.curve a) (K.framing a) (ν a)) ∧
      EmbeddedRibbonGraph.IsCarriedBy f₀ RX.1 (RQ₀.embedded Q₀.diagram.colourLabelling
        Q₀.isEmbeddingOn Q₀.support_subset_nhd Q₀.diagram.not_isFree_empty).1 ∧
      RX.1.image ⊆ O ∧ (∃ e, RX.1.strandColour e = p.1) ∧
      (let H := fun X : C => RibbonValue.withLoops (R.embedded P.diagram.colourLabelling
          P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty)
          (⟨K.toLink, ν, hν⟩ : SpatialFramedLink).toFramedLink (fun _ => X) hd₁
      let x : Fin 2 → ℝ := ![-strandPlace, strandPlace]
      (Canon.Skein.RibbonPicture.ofGraph (H G).1).restrict Canon.Skein.closedBoxᶜ =
          (Canon.Skein.RibbonPicture.ofGraph RX.1).restrict Canon.Skein.closedBoxᶜ ∧
        (∀ X : C, Canon.Skein.IsDrawing ((Canon.Skein.RibbonPicture.ofGraph (H X).1).restrict
          Canon.Skein.closedBox) (SlicedTangle.id (Coupon := CouponColour C) [(X, true), p])) ∧
        (∀ X : C, Canon.Skein.IsStraightRow (Canon.Skein.RibbonPicture.ofGraph (H X).1)
            [(X, true), p] x (-(1 + 1)) (-1) ∧
          Canon.Skein.IsStraightRow (Canon.Skein.RibbonPicture.ofGraph (H X).1)
            [(X, true), p] x 1 (1 + 1)) ∧
        Canon.Skein.IsDrawing ((Canon.Skein.RibbonPicture.ofGraph RX.1).restrict
          Canon.Skein.closedBox) (SlicedTangle.couponDiagram box) ∧
        Canon.Skein.IsStraightRow (Canon.Skein.RibbonPicture.ofGraph RX.1) [(G, true), p] x
            (-(1 + 1)) (-1) ∧
          Canon.Skein.IsStraightRow (Canon.Skein.RibbonPicture.ofGraph RX.1) [(G, true), p] x 1
            (1 + 1)) := by
  set g : E3 → V.toBordismB.carrier := fV.symm ∘ f₀ with hgdef
  have hg : ∀ x ∈ O, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) g x ∧
      Injective (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x) := mdifferentiableAt_reading fV hl
  have hginj : InjOn g O := fun x hx y hy e => hinj hx hy (fV.symm.injective e)
  have hgerm : ∀ v ∈ ball (0 : E3) 4, v ∈ O ∧ g =ᶠ[𝓝 v] χ ∘ columnCoords := reading_germ fV hball
  -- the knot in the first cobordism
  have hτd := h.mdifferentiableAt_tube 0
  have hall : ∀ a, a = eK 0 := fun a => by
    rw [← eK.apply_symm_apply a, Subsingleton.elim (eK.symm a) 0]
  have hKτ : ∀ u, tangentMap (𝓡 3) (𝓡∂ (2 + 1)) g ⟨K.curve (eK 0) u, K.framing (eK 0) u⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ 0 ∘ Link.tubeCover)
        ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ := fun u => by
    rw [hgdef, tangentMap_comp_at _ (fV.symm.mdifferentiable (by simp) _)
      ((hl _ (hKO _ u)).mdifferentiableAt (by simp)), hband 0 u]
    have e : τ 0 ∘ Link.tubeCover = fV.symm ∘ ((fV ∘ τ 0) ∘ Link.tubeCover) :=
      funext fun q => (fV.symm_apply_apply _).symm
    conv_rhs => rw [e, tangentMap_comp_at _ (fV.symm.mdifferentiable (by simp) _)
      (show MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((fV ∘ τ 0) ∘ Link.tubeCover) (u, 0) from
        (fV.mdifferentiable (by simp) _).comp _ (hτd (u, 0)))]
  obtain ⟨ν₀, hν₀, hhom, -, hframe, hKcol, hKcov⟩ := h.exists_bentKnot hleft hg hginj hgerm K
    (eK 0) (hKO _) hKτ fun u => hτd (u, 0)
  have hpt : ∀ u, g (K.curve (eK 0) u) = τ 0 (Link.tubeCover (u, 0)) := fun u =>
    congrArg Bundle.TotalSpace.proj (hKτ u)
  have hvel := IsSurgeryTrade.mfderiv_core_deriv hg K (eK 0) (hKO _) hpt fun u => hτd (u, 0)
  have hfr : ∀ u, (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve (eK 0) u) (K.framing (eK 0) u) :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ 0 ∘ Link.tubeCover) (u, 0) ((0 : ℝ), (1 : ℂ)) :=
    fun u => congrArg (fun z : TangentBundle (𝓡∂ (2 + 1)) V.toBordismB.carrier =>
      (z.2 : EuclideanSpace ℝ (Fin (2 + 1)))) (hKτ u)
  let ν : Fin K.numComponents → ℝ → E3 := fun _ => ν₀
  have hν : ∀ a, IsFraming (K.curve a) (ν a) := fun a => hall a ▸ hν₀
  let K₁ : SpatialFramedLink := ⟨K.toLink, ν, hν⟩
  set G₁ := R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty
  have hd₁ : Disjoint K₁.toFramedLink.image G₁.1.image := by
    rw [HandleCalculus.image_toFramedLink K₁]
    exact HandleCalculus.image_toFramedLink K ▸ hd
  -- straight lines in the column
  have hstraight : ∀ X : C, (Canon.Skein.RibbonPicture.ofGraph (RibbonValue.withLoops G₁
      K₁.toFramedLink (fun _ => X) hd₁).1).restrict (Canon.Skein.columnBox (-(1 + 1)) (1 + 1)) =
      Canon.Skein.straightLines [(X, true), p] ![-strandPlace, strandPlace]
        (Icc (-(1 + 1)) (1 + 1)) := fun X =>
    restrict_withLoops_eq_straightLines G₁ K₁ hd₁ X hR
      (h.place_mem_ribbonSet hleft hg hginj hgerm P hP hfig R)
      (h.coupon_notMem_columnBox hg hginj hgerm P hP hfig R)
      (fun a u hu => by cases hall a; exact hKcol u hu) fun y hy => ⟨eK 0, hKcov y hy⟩
  obtain ⟨S₀, hS₀, hS₀e, hSW, hS₁, hS₂, hS₃, hS₄⟩ := exists_couponTangle G p box f
  obtain ⟨hpos, hlt⟩ := strandPlace_pos_lt
  have hx : StrictMono (![-strandPlace, strandPlace] : Fin 2 → ℝ) :=
    Fin.strictMono_iff_lt_succ.2 fun j => by fin_cases j; simp; linarith
  have hx1 : ∀ j, |(![-strandPlace, strandPlace] : Fin 2 → ℝ) j| < 1 := fun j => by
    fin_cases j <;> simpa [abs_of_pos hpos] using hlt
  obtain ⟨RX, hout, hin, hinX, hbelow, habove⟩ := Canon.Skein.exists_replace_straightLines
    (s := [(G, true), p]) (x := ![-strandPlace, strandPlace]) hx hx1 (hstraight G) hS₀ hS₀e
    fun j w hw q hq e => by
      refine (hSW j w hw q hq e).trans ?_
      cases hb : ([(G, true), p].get j).2 <;>
        (simp only [List.get_eq_getElem] at hb; refine PiLp.ext fun i => ?_; fin_cases i <;>
          simp [Canon.Skein.RibbonLevel.lineFraming, Canon.Skein.rowSign, hb])
  -- the picture and the drawing of the cobordism
  obtain ⟨Q, -, hQ, hQfig⟩ := exists_pulledDrawing hO hl hinj hor Q₀ hQ₀
  have hQfig' : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (g ∘ Q.chart) Q.diagram.figure =
      V.graph.figure :=
    (image_comp_congr Q Q₀ (fun q hq => (hl _ (hQ (mem_image_of_mem _ hq))).mdifferentiableAt
      (by simp)) (fun b => fV.symm.mdifferentiable (by simp) b) hQfig).trans hQ₀fig
  have hcore : ∀ ζ, ζ ∈ (coreFigure (τ 0) G).1 ↔ ∃ a u, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ c : ℝ,
      ζ = ⟨g (K₁.curve a u),
        α • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K₁.curve a u) (deriv (K₁.curve a) u),
        β • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K₁.curve a u) (K.framing a u) +
          c • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K₁.curve a u) (deriv (K₁.curve a) u), G⟩ := by
    intro ζ
    constructor
    · rintro ⟨u, α, hα, β, hβ, c, rfl⟩
      exact ⟨eK 0, u, α, hα, β, hβ, c, (figurePoint_ext (hpt u) (congrArg (α • ·) (hvel u))
        (congrArg₂ (fun a b => β • a + c • b) (hfr u) (hvel u)) G).symm⟩
    · rintro ⟨a, u, α, hα, β, hβ, c, rfl⟩
      cases hall a
      exact ⟨u, α, hα, β, hβ, c, figurePoint_ext (hpt u) (congrArg (α • ·) (hvel u))
        (congrArg₂ (fun a b => β • a + c • b) (hfr u) (hvel u)) G⟩
  have hpic := h.isPictureOf_insert hg hginj hgerm P hP hfig R K₁ (fun a => K.framing a)
    hKO hcore (fun a u => by cases hall a; exact hframe u) hd₁ box harrow hS₁ hS₂ hS₃ hS₄
    hout hin Q hQ hQfig'
  obtain ⟨Q₂, R₂, hQ₂, hc₂⟩ := exists_drawing_isCarriedBy_space RX hpic
  have hQ₂O : Q₂.chart '' Q₂.diagram.support ⊆ O :=
    (congrArg InManifold.carrier hQ₂).trans_subset hQ
  have hQ₂fig : RibbonGraphB.Figure.image (𝓡 3) (f₀ ∘ Q₂.chart) Q₂.diagram.figure =
      RibbonGraphB.Figure.image (𝓡 3) Q₀.chart Q₀.diagram.figure := by
    have hf : ∀ x ∈ O, MDifferentiableAt (𝓡 3) (𝓡 3) f₀ x ∧
        Injective (mfderiv (𝓡 3) (𝓡 3) f₀ x) := fun x hx =>
      ⟨(hl x hx).mdifferentiableAt (by simp), ((hl x hx).bijective_mfderiv (by simp)).1⟩
    obtain ⟨e₁, e₂⟩ := image_graph_eq_of_image_eq hf Q hQ hQfig
    obtain ⟨e₁', e₂'⟩ := image_graph_eq_of_image_eq hf Q₂ hQ₂O
      (T := RibbonGraphB.Figure.image (𝓡 3) (f₀ ∘ Q₂.chart) Q₂.diagram.figure) rfl
    rw [hQ₂] at e₁' e₂'
    rw [← Q₀.figure_graph]
    exact Prod.ext (e₁'.symm.trans e₁) (e₂'.symm.trans e₂)
  have hc₀ := isCarriedBy_of_image_eq hO hl hinj hor Q₂ R₂ hQ₂O Q₀ RQ₀ hQ₂fig
  have hcarried : EmbeddedRibbonGraph.IsCarriedBy f₀ RX.1 (RQ₀.embedded Q₀.diagram.colourLabelling
      Q₀.isEmbeddingOn Q₀.support_subset_nhd Q₀.diagram.not_isFree_empty).1 :=
    EmbeddedRibbonGraph.IsCarriedBy.trans_of_contMDiffOn (f := id) (g := f₀)
      (fun x _ => mdifferentiableAt_id) hO ((R₂.image_embedded _ _ _ _).trans_subset hQ₂O)
      (fun x hx => (hl x hx).contMDiffAt.contMDiffWithinAt)
      (fun x hx => ((hl x (((R₂.image_embedded _ _ _ _).trans_subset hQ₂O) hx)).bijective_mfderiv
        (by simp)).1) hc₂ hc₀
  have hstrand : ∃ e, RX.1.strandColour e = p.1 := by
    have hy : (1 + 1 : ℝ) ∈ Icc (1 : ℝ) (1 + 1) := ⟨by norm_num, le_rfl⟩
    obtain ⟨q, hq, hqy⟩ := habove.covered 1 (1 + 1) hy
    replace hqy : q.framed.proj = !₂[(![-strandPlace, strandPlace] : Fin 2 → ℝ) 1, 1 + 1, 0] :=
      hqy
    obtain ⟨q', hq', hp', hc'⟩ : ∃ q' ∈ (Canon.Skein.RibbonPicture.ofGraph
        (RibbonValue.withLoops G₁ K₁.toFramedLink (fun _ => G) hd₁).1).ribbons,
        q'.framed.proj = q.framed.proj ∧ q'.colour = q.colour := by
      refine ⟨q, ((Set.ext_iff.1 (congrArg Canon.Skein.RibbonPicture.ribbons hout) q).1
        ⟨hq, fun hb => ?_⟩).1, rfl, rfl⟩
      have := hb 1
      rw [hqy] at this
      simp at this
      norm_num at this
    have hm : q'.framed.proj ∈ Canon.Skein.columnBox (-(1 + 1)) (1 + 1) := by
      rw [hp', hqy]
      exact ⟨by simpa using (hx1 1).le, by simp, by norm_num⟩
    obtain ⟨j, y, -, r, -, e⟩ := (Set.ext_iff.1 (congrArg Canon.Skein.RibbonPicture.ribbons
      (hstraight G)) q').1 ⟨hq', hm⟩
    obtain ⟨s, t, -, r', -, e'⟩ := hq
    refine ⟨s, (congrArg Canon.Skein.RibbonPoint.colour e').symm.trans (hc'.symm.trans ?_)⟩
    have hj : j = 1 := hx.injective (by
      simpa [e, Canon.Skein.straightPoint, Canon.Skein.RibbonExamples.framedPoint,
        Canon.Skein.RibbonPoint.framed] using congrArg (fun z : E3 => z 0) (hp'.trans hqy))
    rw [e, hj]
    rfl
  have hRXO : RX.1.image ⊆ O := by
    refine Subset.trans ?_ hQ₂O
    rw [← R₂.image_embedded Q₂.diagram.colourLabelling Q₂.isEmbeddingOn Q₂.support_subset_nhd
      Q₂.diagram.not_isFree_empty, ← hc₂.image_eq, image_id]
  refine ⟨ν, hν, hd₁, RX, fun a => ?_, hcarried, hRXO, hstrand, hout.symm, fun X => ?_, fun X => ?_,
    hinX, hbelow, habove⟩
  · cases hall a
    exact hhom
  · rw [← Canon.Skein.RibbonPicture.restrict_restrict _
      (Canon.Skein.closedBox_subset_columnBox one_pos.le), hstraight X,
      Canon.Skein.restrict_straightLines (s := [(X, true), p])
        (x := ![-strandPlace, strandPlace]) hx1 (Icc_subset_Icc (by norm_num) (by norm_num))]
    exact Canon.Skein.isDrawing_straightLines (s := [(X, true), p]) hx hx1
  · constructor
    · refine (Canon.Skein.isStraightRow_straightLines (s := [(X, true), p])
        (x := ![-strandPlace, strandPlace]) hx hx1 (a := -(1 + 1)) (b := -1)
        (S := Icc (-(1 + 1)) (1 + 1))
        (Icc_subset_Icc le_rfl (by norm_num))).congr ?_
      rw [← Canon.Skein.RibbonPicture.restrict_restrict _ (Canon.Skein.columnBox_subset
        (b := 1 + 1) (b' := -1) le_rfl (by norm_num)), hstraight X]
    · refine (Canon.Skein.isStraightRow_straightLines (s := [(X, true), p])
        (x := ![-strandPlace, strandPlace]) hx hx1 (a := 1) (b := 1 + 1)
        (S := Icc (-(1 + 1)) (1 + 1))
        (Icc_subset_Icc (by norm_num) le_rfl)).congr ?_
      rw [← Canon.Skein.RibbonPicture.restrict_restrict _ (Canon.Skein.columnBox_subset
        (a := -(1 + 1)) (a' := 1) (by norm_num) le_rfl), hstraight X]

end Column

end DGGPR.Spanning

end
