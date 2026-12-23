/-
The graph of a closed decorated cobordism in its clopen parts.
-/
import Canon.Lemmas.DGGPR.ColumnMaps
import Canon.Lemmas.RibbonGraph.Restrict

/-!
# Graphs of closed decorated cobordisms in clopen parts

The pieces of the graph of a closed decorated cobordism that lie in a clopen part form a ribbon
graph of the part.

## Main definitions

* `DGGPR.BordismFigure.part`: the part of a figure in a set.
* `DGGPR.DecoratedCobordism.IsPartGraph`: a ribbon graph of an open part with the figure of the
  cobordism there.

## Main results

* `DGGPR.DecoratedCobordism.exists_isPartGraph`: a clopen part has such a graph.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function TopologicalSpace

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

variable [Category.{v} C]

/-- The part of a figure in a set: its points there and its coupons lying there. -/
def BordismFigure.part {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : BordismFigure C X) (K : Set X) :
    BordismFigure C X :=
  ({z ∈ T.1 | z.1 ∈ K}, {w ∈ T.2 | ∀ q, w.1 q ∈ K})

/-- The part of a figure in the whole space is the figure. -/
theorem BordismFigure.part_univ {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : BordismFigure C X) :
    T.part univ = T :=
  Prod.ext (Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩)
    (Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ => mem_univ _⟩⟩)

/-- The part of the image of a figure is the image of the part in the preimage. -/
theorem BordismFigure.part_map {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (f : X → Y) (T : BordismFigure C X)
    (K : Set Y) : (T.map f).part K = (T.part (f ⁻¹' K)).map f := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨z₀, h₀, rfl⟩, hz⟩
    exact ⟨z₀, ⟨h₀, hz⟩, rfl⟩
  · rintro ⟨z₀, ⟨h₀, hz⟩, rfl⟩
    exact ⟨⟨z₀, h₀, rfl⟩, hz⟩
  · rintro ⟨⟨w₀, h₀, rfl⟩, hw⟩
    exact ⟨w₀, ⟨h₀, hw⟩, rfl⟩
  · rintro ⟨w₀, ⟨h₀, hw⟩, rfl⟩
    exact ⟨⟨w₀, h₀, rfl⟩, hw⟩

/-- The part of a union of figures is the union of the parts. -/
theorem BordismFigure.part_sup {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T T' : BordismFigure C X) (K : Set X) :
    (T ⊔ T').part K = T.part K ⊔ T'.part K :=
  Prod.ext (Set.ext fun _ => or_and_right) (Set.ext fun _ => or_and_right)

/-- A figure with its points and coupons in a set is its part there. -/
theorem BordismFigure.part_eq_self {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {T : BordismFigure C X} {K : Set X}
    (h₁ : ∀ z ∈ T.1, z.1 ∈ K) (h₂ : ∀ w ∈ T.2, ∀ q, w.1 q ∈ K) : T.part K = T :=
  Prod.ext (Set.ext fun z => ⟨And.left, fun h => ⟨h, h₁ z h⟩⟩)
    (Set.ext fun w => ⟨And.left, fun h => ⟨h, h₂ w h⟩⟩)

/-- A figure with no points and coupons in a set has an empty part there. -/
theorem BordismFigure.part_eq_bot {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {T : BordismFigure C X} {K : Set X}
    (h₁ : ∀ z ∈ T.1, z.1 ∉ K) (h₂ : ∀ w ∈ T.2, ∀ q, w.1 q ∉ K) : T.part K = ⊥ :=
  Prod.ext (eq_empty_of_forall_notMem fun z h => h₁ z h.1 h.2)
    (eq_empty_of_forall_notMem fun w h =>
      h₂ w h.1 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ (h.2 _))

/-- The image of a union of figures is the union of the images. -/
theorem BordismFigure.map_sup {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : X → Y) (T T' : BordismFigure C X) :
    (T ⊔ T').map j = T.map j ⊔ T'.map j :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

/-- If a figure has in the range of an injective map the image of a figure, it has in the image
of a set the image of the part in the set. -/
theorem BordismFigure.part_image {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {j : X → Y} (hj : Injective j)
    {S : BordismFigure C X} {T : BordismFigure C Y} (h : T.part (range j) = S.map j)
    (K : Set X) : T.part (j '' K) = (S.part K).map j := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨hz, hzK⟩
    obtain ⟨z₀, hz₀, rfl⟩ :=
      (congrArg Prod.fst h).subset (show z ∈ (T.part (range j)).1 from
        ⟨hz, image_subset_range j K hzK⟩)
    obtain ⟨x, hx, he⟩ := hzK
    exact ⟨z₀, ⟨hz₀, hj he ▸ hx⟩, rfl⟩
  · rintro ⟨z₀, hz₀, rfl⟩
    exact ⟨((congrArg Prod.fst h).superset (mem_image_of_mem _ hz₀.1)).1,
      mem_image_of_mem j hz₀.2⟩
  · rintro ⟨hw, hwK⟩
    obtain ⟨w₀, hw₀, rfl⟩ :=
      (congrArg Prod.snd h).subset (show w ∈ (T.part (range j)).2 from
        ⟨hw, fun q => image_subset_range j K (hwK q)⟩)
    refine ⟨w₀, ⟨hw₀, fun q => ?_⟩, rfl⟩
    obtain ⟨x, hx, he⟩ := hwK q
    exact hj he ▸ hx
  · rintro ⟨w₀, hw₀, rfl⟩
    exact ⟨((congrArg Prod.snd h).superset (mem_image_of_mem _ hw₀.1)).1,
      fun q => mem_image_of_mem j (hw₀.2 q)⟩

variable [MonoidalCategory C] [RightRigidCategory C]

namespace DecoratedCobordism

variable (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
  DecoratedSurface.empty)

/-- No base of the graph of a closed decorated cobordism is free. -/
theorem not_isFree (b : Fin X.graph.diagram.graph.ribbons × Bool) :
    ¬ X.graph.diagram.graph.IsFree b := by
  intro hb
  obtain ⟨top, a, ha, -⟩ := X.graph.diagram.free_end b hb
  cases top with
  | false =>
    obtain ⟨p, hp, -⟩ := X.graph.bottom_end a (by simpa using ha)
    exact Set.notMem_empty p hp
  | true =>
    obtain ⟨p, hp, -⟩ := X.graph.top_end a (by simpa using ha)
    exact Set.notMem_empty p hp

/-- The diagram of a closed decorated cobordism lies in the open cube. -/
theorem support_diagram_subset_openCube : X.graph.diagram.support ⊆ openCube := by
  rintro p (hp | hp)
  · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact X.graph.diagram.strand_mem_openCube ρ s hs fun e he => absurd he (X.not_isFree _)
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact X.graph.diagram.plaque_mem_openCube c q hq

/-- The diagram of a closed decorated cobordism lies in the domain of the embedding. -/
theorem support_diagram_subset_nhd : X.graph.diagram.support ⊆ X.graph.nhd :=
  fun _ hp => X.graph.support_subset_nhd ⟨hp, X.support_diagram_subset_openCube hp⟩

/-- The ribbon graph `T` of the open part `U` of a closed decorated cobordism is the graph of the
cobordism there. -/
def IsPartGraph (U : Opens X.toBordismB.carrier)
    (T : InManifold C (X.toBordismB.orientation.restrictOpens U)) : Prop :=
  BordismFigure.map (Subtype.val : U → X.toBordismB.carrier) T.figure =
    X.graph.figure.part U

/-- A clopen part has the graph of the cobordism there. -/
theorem exists_isPartGraph (U : Opens X.toBordismB.carrier)
    (hU : IsClosed (U : Set X.toBordismB.carrier)) [Nonempty U] :
    ∃ T, X.IsPartGraph U T := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  set G := X.graph
  set D := G.diagram
  let f : ℝ × ℝ × ℝ → X.toBordismB.carrier := fun p =>
    if h : G.nhd.Nonempty then G.chart h p else u₀.1
  have hf : ∀ h, f = G.chart h := fun h => funext fun p => dif_pos h
  have hfs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f G.nhd := fun p hp => by
    rw [hf ⟨p, hp⟩]
    exact G.contMDiffOn_chart _ p hp
  have key : ∀ {s : Set X.toBordismB.carrier}, _root_.IsPreconnected s → ∀ {x y}, x ∈ s → y ∈ s →
      (x ∈ U ↔ y ∈ U) := fun hs _ _ hx hy =>
    ⟨fun h => hs.subset_isClopen ⟨hU, U.isOpen⟩ ⟨_, hx, h⟩ hy,
      fun h => hs.subset_isClopen ⟨hU, U.isOpen⟩ ⟨_, hy, h⟩ hx⟩
  have hK : D.Separates (f ⁻¹' U) := by
    refine ⟨fun ρ s hs => ?_, fun c q hq => ?_⟩
    · have hc : ContinuousOn (f ∘ D.strand ρ) (Icc (0 : ℝ) 1) :=
        hfs.continuousOn.comp (D.strand_contDiff ρ).continuous.continuousOn fun t ht =>
          X.support_diagram_subset_nhd (Or.inl (mem_iUnion.2 ⟨ρ, t, ht, rfl⟩))
      exact key (isPreconnected_Icc.image _ hc)
        ⟨s, hs, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    · have hsq : _root_.IsPreconnected unitSquare :=
        isPreconnected_Icc.prod isPreconnected_Icc
      have hc : ContinuousOn (f ∘ D.plaque c) unitSquare :=
        hfs.continuousOn.comp (D.plaque_contDiff c).continuous.continuousOn fun t ht =>
          X.support_diagram_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, t, ht, rfl⟩))
      exact key (hsq.image _ hc) (mem_image_of_mem _ hq)
        (mem_image_of_mem _ (show ((0, 0) : ℝ × ℝ) ∈ unitSquare from
          ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩))
  let g : ℝ × ℝ × ℝ → U := fun p => if h : f p ∈ U then ⟨f p, h⟩ else u₀
  have hg : ∀ {p}, f p ∈ U → (g p : X.toBordismB.carrier) = f p := fun {p} hp => by
    simp only [g, dif_pos hp]
  have hev : ∀ {p}, p ∈ G.nhd → f p ∈ U → Subtype.val ∘ g =ᶠ[𝓝 p] f := fun {p} hp hpU =>
    Filter.eventuallyEq_of_mem ((hfs.continuousOn.continuousAt
      (G.isOpen_nhd.mem_nhds hp)).preimage_mem_nhds (U.isOpen.mem_nhds hpU)) fun q hq => hg hq
  have hgs : ∀ {p}, p ∈ G.nhd → f p ∈ U →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ g p := fun {p} hp hpU => by
    have h : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (fun q => (g q : X.toBordismB.carrier)) p :=
      (hfs.contMDiffAt (G.isOpen_nhd.mem_nhds hp)).congr_of_eventuallyEq (hev hp hpU)
    rw [contMDiffAt_iff_target] at h ⊢
    exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.1, h.2⟩
  have hgo : ∀ {p}, p ∈ G.nhd → f p ∈ U →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (X.toBordismB.orientation.restrictOpens U) g p := fun {p} hp hpU => by
    have h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        X.toBordismB.orientation f p := (hf ⟨p, hp⟩).symm ▸ G.preservesAt_chart ⟨p, hp⟩ p hp
    obtain ⟨A, hA, hAo⟩ := h.congr_of_eventuallyEq (hev hp hpU).symm
    refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
    have e := mfderiv_comp p
      ((contMDiff_subtype_val (n := 1) (I := 𝓡∂ (2 + 1)) (U := U)).mdifferentiableAt one_ne_zero)
      ((hgs hp hpU).mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at e
    exact DFunLike.congr_fun e v
  let P : InManifold.Drawing C (X.toBordismB.orientation.restrictOpens U) :=
    InManifold.Drawing.mk (D.restrict hK X.not_isFree) (G.nhd ∩ f ⁻¹' U) g
      (hfs.continuousOn.isOpen_inter_preimage G.isOpen_nhd U.isOpen)
      (by
        rw [Diagram.support_restrict]
        exact inter_subset_inter_left _ X.support_diagram_subset_nhd)
      (fun p hp => (hgs hp.1 hp.2).contMDiffWithinAt)
      (fun p hp q hq h => G.injOn_chart ⟨p, hp.1⟩ hp.1 hq.1
        ((congrFun (hf _) p).symm.trans ((((hg hp.2).symm.trans (congrArg Subtype.val h)).trans
          (hg hq.2)).trans (congrFun (hf _) q))))
      fun p hp => hgo hp.1 hp.2
  have hmem : ∀ {z}, z ∈ D.figure.1 → z.1 ∈ D.support := fun {z} hz =>
    D.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩)
  refine ⟨P.graph, ?_⟩
  have hpush : ∀ w ∈ D.figure.1, ∀ h : f w.1 ∈ U,
      (⟨(g w.1 : X.toBordismB.carrier),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Subtype.val : U → X.toBordismB.carrier) (g w.1)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g w.1 w.2.1),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Subtype.val : U → X.toBordismB.carrier) (g w.1)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g w.1 w.2.2.1), w.2.2.2⟩ :
        Σ x : X.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
        pushPoint f w := fun w hw h =>
    (map_pushPoint w ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hgs (X.support_diagram_subset_nhd (hmem hw)) h).mdifferentiableAt (by simp))).trans
      (pushPoint_congr w (hev (X.support_diagram_subset_nhd (hmem hw)) h))
  have hfig := D.figure_restrict hK X.not_isFree
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    replace hw : w ∈ (D.restrict hK X.not_isFree).figure.1 := hw
    rw [hfig] at hw
    have hne : G.nhd.Nonempty := ⟨w.1, X.support_diagram_subset_nhd (hmem hw.1)⟩
    have hin : pushPoint f w ∈ (G.figure.part (U : Set X.toBordismB.carrier)).1 :=
      ⟨(G.mem_figure_fst_iff _).2 ⟨hne, w, hw.1,
        X.support_diagram_subset_openCube (hmem hw.1), by rw [hf hne]⟩, hw.2⟩
    rw [← hpush w hw.1 hw.2] at hin
    exact hin
  · rintro ⟨hz, hzU⟩
    obtain ⟨h, w, hw, -, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
    rw [← hf h] at hzU ⊢
    have hw' : w ∈ (D.restrict hK X.not_isFree).figure.1 := by
      rw [hfig]
      exact ⟨hw, hzU⟩
    exact ⟨_, mem_image_of_mem _ hw', hpush w hw hzU⟩
  · rintro ⟨w', ⟨w₀, hw₀, he, hs⟩, rfl⟩
    replace hw₀ : w₀ ∈ (D.restrict hK X.not_isFree).figure.2 := hw₀
    rw [hfig] at hw₀
    refine ⟨(G.mem_figure_snd_iff _).2 ⟨⟨w₀.1 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl,
      zero_le_one⟩, X.support_diagram_subset_nhd (D.support_eq_figure.superset
        (Or.inr (mem_iUnion₂.2 ⟨w₀, hw₀.1, mem_range_self _⟩)))⟩, w₀, hw₀.1, he, ?_⟩,
      fun q => (w'.1 q).2⟩
    have hval : (Subtype.val ∘ (g ∘ w₀.1) : unitSquare → X.toBordismB.carrier) = f ∘ w₀.1 :=
      funext fun q => hg (hw₀.2 q)
    refine (congrArg (· ∘ w₀.1) (hf _)) ▸ ?_
    exact hval ▸ hs.comp_left _
  · rintro ⟨hw, hwU⟩
    obtain ⟨h, w₀, hw₀, he, hs⟩ := (G.mem_figure_snd_iff w).1 hw
    rw [← hf h] at hs
    have hall : ∀ q, f (w₀.1 q) ∈ U := fun q => by
      obtain ⟨q', hq'⟩ := hs.range_eq.superset (mem_range_self (f := f ∘ w₀.1) q)
      have := hwU q'
      rw [hq'] at this
      exact this
    have hw₀' : w₀ ∈ (D.restrict hK X.not_isFree).figure.2 := by
      rw [hfig]
      exact ⟨hw₀, hall⟩
    refine ⟨(fun q => ⟨w.1 q, hwU q⟩, w.2), ⟨w₀, hw₀', he, ?_⟩, rfl⟩
    obtain ⟨ρ, hρ, hb⟩ := hs
    exact ⟨ρ, fun q => Subtype.ext ((hρ q).trans (hg (hall (ρ q))).symm), hb⟩

end DecoratedCobordism

end DGGPR

end
