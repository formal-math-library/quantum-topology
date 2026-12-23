/-
The graph of a bordism between surfaces without points, drawn in each clopen part.
-/
import Canon.Bridge.Proofs.CGP.State.ValueRestrict
import Canon.Lemmas.CGP.ClosedCobordism
import Canon.Lemmas.CGP.FigurePart

/-!
# Graphs of closed bordisms in clopen parts

A ribbon graph of a bordism between surfaces without points has no free base, so it lies in the
open cube and one chart draws it.  In a clopen part of the bordism its pieces there are a closed
drawing, and every ribbon graph of the part with that figure, up to the parametrisations of the
coupons, is the graph of this drawing.

## Main definitions

* `CGP.CobordismGraph.totalChart`: the embedding of the drawing, defined everywhere.
* `CGP.CobordismGraph.partDrawing`: the drawing of the pieces in a clopen part.

## Main results

* `CGP.CobordismGraph.isSame_partDrawing`, `CGP.CobordismGraph.support_partDrawing`;
* `CGP.CobordismGraph.eq_partDrawing_graph`: uniqueness.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

/-- Two squares with the same image under an injective map are the same coupon. -/
theorem IsSameCoupon.of_comp_left {X Y : Type*} {w w' : unitSquare → X} {f : X → Y}
    (hf : Function.Injective f) (h : IsSameCoupon (f ∘ w) (f ∘ w')) : IsSameCoupon w w' := by
  obtain ⟨ρ, hρ, hb, hm⟩ := h
  exact ⟨ρ, fun q => hf (hρ q), hb, hm⟩

end RibbonGraphB

namespace CGP

open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB

namespace CobordismGraph

variable {r : ℕ} [NeZero r] {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier] {W : BordismB E.surface E'.surface}
  (G : CobordismGraph (S := E) (S' := E') W)

/-- No base is free. -/
theorem not_isFree (b : Fin G.diagram.graph.ribbons × Bool) : ¬ G.diagram.graph.IsFree b := by
  intro hb
  obtain ⟨top, a, ha, -⟩ := G.diagram.free_end b hb
  cases top with
  | false =>
    obtain ⟨p, -, -⟩ := G.bottom_end a (by simpa using ha)
    exact isEmptyElim p.pt
  | true =>
    obtain ⟨p, -, -⟩ := G.top_end a (by simpa using ha)
    exact isEmptyElim p.pt

/-- The diagram lies in the open cube. -/
theorem support_diagram_subset_openCube : G.diagram.support ⊆ openCube := by
  rintro p (hp | hp)
  · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact G.diagram.strand_mem_openCube ρ s hs fun e he => absurd he (G.not_isFree _)
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact G.diagram.plaque_mem_openCube c q hq

/-- The diagram lies in the domain of the embedding. -/
theorem support_diagram_subset_nhd : G.diagram.support ⊆ G.nhd :=
  fun _ hp => G.support_subset_nhd ⟨hp, G.support_diagram_subset_openCube hp⟩

variable [Nonempty W.carrier]

open scoped Classical in
/-- The embedding of the drawing, with some value where there is no drawing. -/
def totalChart (p : ℝ × ℝ × ℝ) : W.carrier :=
  if h : G.nhd.Nonempty then G.chart h p else Classical.arbitrary _

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
theorem totalChart_eq (h : G.nhd.Nonempty) : G.totalChart = G.chart h := by
  funext p
  exact dif_pos h

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
theorem contMDiffOn_totalChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ G.totalChart G.nhd := fun p hp => by
  rw [G.totalChart_eq ⟨p, hp⟩]
  exact G.contMDiffOn_chart _ p hp

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
theorem injOn_totalChart : InjOn G.totalChart G.nhd := fun p hp q hq h => by
  rw [G.totalChart_eq ⟨p, hp⟩] at h
  exact G.injOn_chart _ hp hq h

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
theorem preservesAt_totalChart {p : ℝ × ℝ × ℝ} (hp : p ∈ G.nhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation G.totalChart p := by
  rw [G.totalChart_eq ⟨p, hp⟩]
  exact G.preservesAt_chart _ p hp

/-- The figure is the image of the figure of the diagram. -/
theorem figure_eq_ofChart : G.figure = ManifoldFigure.ofChart G.totalChart G.diagram.figure := by
  have hfig : ({z ∈ G.diagram.figure.1 | z.1 ∈ openCube}, G.diagram.figure.2) =
      G.diagram.figure := by
    refine Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩) rfl
    obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := hz
    exact G.support_diagram_subset_openCube (Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩))
  rw [CobordismGraph.figure, hfig]
  rcases G.nhd.eq_empty_or_nonempty with he | hne
  · have h1 : G.diagram.figure.1 = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have h := G.support_diagram_subset_nhd
        (G.diagram.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩))
      rwa [he] at h
    have h2 : G.diagram.figure.2 = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      have h := G.support_diagram_subset_nhd (G.diagram.support_eq_figure.superset
        (Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self
          ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩)))
      rwa [he] at h
    have : IsEmpty G.nhd.Nonempty := ⟨fun h => (Set.not_nonempty_empty (he ▸ h))⟩
    rw [iSup_of_empty, ManifoldFigure.ofChart, h1, h2, image_empty, image_empty]
    rfl
  · rw [iSup_pos (f := fun h => ManifoldFigure.ofChart (G.chart h) G.diagram.figure) hne,
      G.totalChart_eq hne]

/-- The points are the image of the points of the diagram. -/
theorem support_eq_image : G.support = G.totalChart '' G.diagram.support := by
  rw [CobordismGraph.support, E.marks_eq_empty_of_isEmpty, E'.marks_eq_empty_of_isEmpty]
  simp only [image_empty, union_empty]
  ext x
  constructor
  · intro hx
    obtain ⟨h, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact ⟨p, hp.1, congrFun (G.totalChart_eq h) p⟩
  · rintro ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨⟨p, G.support_diagram_subset_nhd hp⟩, p,
      ⟨hp, G.support_diagram_subset_openCube hp⟩, (congrFun (G.totalChart_eq _) p).symm⟩

/-- A clopen part of the bordism contains or misses every piece. -/
theorem separates_preimage (U : Opens W.carrier) (hU : IsClosed (U : Set W.carrier)) :
    G.diagram.Separates (G.totalChart ⁻¹' U) := by
  have key : ∀ {s : Set W.carrier}, _root_.IsPreconnected s → ∀ {x y}, x ∈ s → y ∈ s →
      (x ∈ U ↔ y ∈ U) := fun hs _ _ hx hy =>
    ⟨fun h => hs.subset_isClopen ⟨hU, U.isOpen⟩ ⟨_, hx, h⟩ hy,
      fun h => hs.subset_isClopen ⟨hU, U.isOpen⟩ ⟨_, hy, h⟩ hx⟩
  refine ⟨fun ρ s hs => ?_, fun c q hq => ?_⟩
  · have hc : ContinuousOn (G.totalChart ∘ G.diagram.strand ρ) (Icc (0 : ℝ) 1) :=
      G.contMDiffOn_totalChart.continuousOn.comp
        (G.diagram.strand_contDiff ρ).continuous.continuousOn fun t ht =>
          G.support_diagram_subset_nhd (Or.inl (mem_iUnion.2 ⟨ρ, t, ht, rfl⟩))
    exact key (isPreconnected_Icc.image _ hc)
      ⟨s, hs, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  · have hsq : _root_.IsPreconnected unitSquare :=
      isPreconnected_Icc.prod isPreconnected_Icc
    have hc : ContinuousOn (G.totalChart ∘ G.diagram.plaque c) unitSquare :=
      G.contMDiffOn_totalChart.continuousOn.comp
        (G.diagram.plaque_contDiff c).continuous.continuousOn fun t ht =>
          G.support_diagram_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, t, ht, rfl⟩))
    exact key (hsq.image _ hc)
      (mem_image_of_mem _ hq) (mem_image_of_mem _ (show ((0, 0) : ℝ × ℝ) ∈ unitSquare from
        ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩))

variable (U : Opens W.carrier) (hU : IsClosed (U : Set W.carrier)) [Nonempty U]

open scoped Classical in
/-- The embedding of the pieces in a part, with values in the part. -/
def partChart (p : ℝ × ℝ × ℝ) : U :=
  if h : G.totalChart p ∈ U then ⟨_, h⟩ else Classical.arbitrary U

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
theorem coe_partChart {p : ℝ × ℝ × ℝ} (hp : G.totalChart p ∈ U) :
    ((G.partChart U p : U) : W.carrier) = G.totalChart p := by
  rw [partChart, dif_pos hp]

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
theorem eventuallyEq_coe_partChart {p : ℝ × ℝ × ℝ} (hp : p ∈ G.nhd)
    (hpU : G.totalChart p ∈ U) :
    (fun q => ((G.partChart U q : U) : W.carrier)) =ᶠ[nhds p] G.totalChart := by
  have hmem : G.totalChart ⁻¹' U ∈ nhds p :=
    (G.contMDiffOn_totalChart.continuousOn.continuousAt
      (G.isOpen_nhd.mem_nhds hp)).preimage_mem_nhds
      (U.isOpen.mem_nhds hpU)
  exact Filter.eventuallyEq_of_mem hmem fun q hq => G.coe_partChart U hq

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
theorem contMDiffAt_partChart {p : ℝ × ℝ × ℝ} (hp : p ∈ G.nhd) (hpU : G.totalChart p ∈ U) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (G.partChart U) p := by
  have h : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun q => ((G.partChart U q : U) : W.carrier)) p :=
    (G.contMDiffOn_totalChart.contMDiffAt (G.isOpen_nhd.mem_nhds hp)).congr_of_eventuallyEq
      (G.eventuallyEq_coe_partChart U hp hpU)
  rw [contMDiffAt_iff_target] at h ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.1, h.2⟩

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
theorem preservesAt_partChart {p : ℝ × ℝ × ℝ} (hp : p ∈ G.nhd) (hpU : G.totalChart p ∈ U) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (W.orientation.restrictOpens U) (G.partChart U) p := by
  obtain ⟨A, hA, hAo⟩ := (G.preservesAt_totalChart hp).congr_of_eventuallyEq
    (G.eventuallyEq_coe_partChart U hp hpU).symm
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  have e := mfderiv_comp p
    ((contMDiff_subtype_val (n := 1) (I := 𝓡∂ (2 + 1)) (U := U)).mdifferentiableAt one_ne_zero)
    ((G.contMDiffAt_partChart U hp hpU).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at e
  exact DFunLike.congr_fun e v

/-- The drawing of the pieces in a clopen part. -/
def partDrawing : InManifold.Drawing (WeightModuleB r) (W.orientation.restrictOpens U) :=
  InManifold.Drawing.mk (G.diagram.restrict (G.separates_preimage U hU) G.not_isFree)
    (G.nhd ∩ G.totalChart ⁻¹' U) (G.partChart U)
    (G.contMDiffOn_totalChart.continuousOn.isOpen_inter_preimage G.isOpen_nhd U.isOpen)
    (by
      rw [Diagram.support_restrict]
      exact inter_subset_inter_left _ G.support_diagram_subset_nhd)
    (fun p hp => (G.contMDiffAt_partChart U hp.1 hp.2).contMDiffWithinAt)
    (fun p hp q hq h => G.injOn_totalChart hp.1 hq.1 (by
      rw [← G.coe_partChart U hp.2, ← G.coe_partChart U hq.2, h]))
    fun p hp => G.preservesAt_partChart U hp.1 hp.2

/-- The points of the drawing are the points of the graph in the part. -/
theorem support_partDrawing :
    (G.partDrawing U hU).graph.support = Subtype.val ⁻¹' G.support := by
  rw [InManifold.Drawing.support_graph, G.support_eq_image]
  show G.partChart U '' (G.diagram.restrict (G.separates_preimage U hU) G.not_isFree).support = _
  rw [Diagram.support_restrict]
  ext x
  constructor
  · rintro ⟨p, ⟨hp, hpU⟩, rfl⟩
    exact ⟨p, hp, (G.coe_partChart U hpU).symm⟩
  · rintro ⟨p, hp, he⟩
    have hpU : G.totalChart p ∈ U := he.symm ▸ x.2
    exact ⟨p, ⟨hp, hpU⟩, Subtype.ext ((G.coe_partChart U hpU).trans he)⟩

/-- The figure of the drawing is the part of the figure of the graph. -/
theorem isSame_partDrawing :
    (ManifoldFigure.map Subtype.val (G.partDrawing U hU).graph.figure).IsSame
      (G.figure.part U) := by
  set D := G.diagram.restrict (G.separates_preimage U hU) G.not_isFree
  have hmem : ∀ z ∈ D.figure.1, z.1 ∈ G.nhd ∧ G.totalChart z.1 ∈ U := fun z hz => by
    have h : z.1 ∈ D.support := D.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩)
    rw [Diagram.support_restrict] at h
    exact ⟨G.support_diagram_subset_nhd h.1, h.2⟩
  refine ((ManifoldFigure.isSame_ofChart_image (G.partChart U) D.figure).symm.map _).trans
    (ManifoldFigure.IsSame.of_eq ?_)
  rw [ManifoldFigure.map_ofChart _ _ _
    (fun z _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (fun z hz => (G.contMDiffAt_partChart U (hmem z hz).1 (hmem z hz).2).mdifferentiableAt
      (by simp)), G.figure_eq_ofChart, Diagram.figure_restrict]
  refine Prod.ext (Set.ext fun x => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ D.figure.1 := by rw [Diagram.figure_restrict]; exact hz
    have he := G.eventuallyEq_coe_partChart U (hmem z hz').1 (hmem z hz').2
    refine ⟨⟨z, hz.1, ?_⟩, (G.partChart U z.1).2⟩
    refine sigma_tangent_ext he.self_of_nhds.symm ?_
    show (_, _, _) = (_, _, _)
    rw [← he.mfderiv_eq]
    rfl
  · rintro ⟨⟨z, hz, rfl⟩, hzU⟩
    have hz' : z ∈ D.figure.1 := by rw [Diagram.figure_restrict]; exact ⟨hz, hzU⟩
    have he := G.eventuallyEq_coe_partChart U (hmem z hz').1 (hmem z hz').2
    refine ⟨z, ⟨hz, hzU⟩, sigma_tangent_ext he.self_of_nhds ?_⟩
    show (_, _, _) = (_, _, _)
    rw [← he.mfderiv_eq]
    rfl
  · rintro ⟨w₀, ⟨hw₀, hwU⟩, rfl⟩
    refine ⟨⟨w₀, hw₀, Prod.ext (funext fun q => (G.coe_partChart U (hwU q)).symm) rfl⟩, ?_⟩
    exact ⟨_, mem_range_self ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩,
      (G.partChart U _).2⟩
  · rintro ⟨⟨w₀, hw₀, rfl⟩, x, ⟨q, rfl⟩, hx⟩
    obtain ⟨c, rfl⟩ := hw₀
    have hall : ∀ q' : ↥unitSquare, G.totalChart (G.diagram.plaque c q'.1) ∈ U := fun q' =>
      ((G.separates_preimage U hU).2 c _ q'.2).2
        (((G.separates_preimage U hU).2 c _ q.2).1 hx)
    exact ⟨_, ⟨⟨c, rfl⟩, hall⟩, Prod.ext (funext fun q' => G.coe_partChart U (hall q')) rfl⟩

/-- **A ribbon graph of the part with the figure of the part is the drawn one.** -/
theorem eq_partDrawing_graph
    (T : InManifold (WeightModuleB r) (W.orientation.restrictOpens U))
    (h : (ManifoldFigure.map Subtype.val T.figure).IsSame (G.figure.part U)) :
    T = (G.partDrawing U hU).graph := by
  obtain ⟨h1, h2, h3⟩ := h.trans (G.isSame_partDrawing U hU).symm
  refine InManifold.ext_figure (Prod.ext ?_ (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩))
  · refine Function.Injective.image_injective ?_ h1
    rintro ⟨x, a, b, c⟩ ⟨y, a', b', c'⟩ hxy
    obtain rfl : x = y := Subtype.ext (congrArg Sigma.fst hxy)
    have hxy' := eq_of_heq (Sigma.mk.inj hxy).2
    rw [Manifold.mfderiv_opens_subtype_val] at hxy'
    exact congrArg (Sigma.mk x) hxy'
  · obtain ⟨_, ⟨w', hw', rfl⟩, hc, hs⟩ := h2 _ ⟨w, hw, rfl⟩
    have h := (G.partDrawing U hU).graph.mem_coupons_of_isSameCoupon hw'
      (IsSameCoupon.of_comp_left Subtype.val_injective hs).symm
    rwa [show w'.2 = w.2 from hc] at h
  · obtain ⟨_, ⟨w', hw', rfl⟩, hc, hs⟩ := h3 _ ⟨w, hw, rfl⟩
    have h := T.mem_coupons_of_isSameCoupon hw' (IsSameCoupon.of_comp_left Subtype.val_injective hs)
    rwa [show w'.2 = w.2 from hc.symm] at h

end CobordismGraph

end CGP

end
