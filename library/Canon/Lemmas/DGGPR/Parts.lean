/-
The clopen parts of closed decorated cobordisms as decorated cobordisms.
-/
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.DGGPR.PartGraph
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Parts of closed decorated cobordisms

A clopen part of a closed decorated cobordism is one itself, with the part of the graph, and a
cobordism covered by two disjoint parts is a composite of the two when the weights add up.  So
what holds for connected closed cobordisms and is kept by composites holds for all of them.

## Main definitions

* `DGGPR.DecoratedCobordism.partBordism`: the manifold of a clopen part.
* `DGGPR.DecoratedCobordism.IsPart`: an embedding of closed decorated cobordisms onto a part.

## Main results

* `DGGPR.DecoratedCobordism.exists_isPart`: every clopen part occurs, with every weight.
* `DGGPR.DecoratedCobordism.isGluing_of_isPart`, `DGGPR.DecoratedCobordism.IsGluing.exists_isPart`:
  composites of closed cobordisms are unions of complementary parts.
* `DGGPR.DecoratedCobordism.induction_on_components`: induction over the components.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function
  TopologicalSpace

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)

/-- The manifold of a clopen part of a closed decorated cobordism. -/
@[reducible]
def partBordism (U : Opens X.toBordismB.carrier) (hU : IsClosed (U : Set X.toBordismB.carrier)) :
    BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      (DecoratedSurface.empty : DecoratedSurface C).surface :=
  have : IsEmpty (EuclideanHalfSpace 1 ×
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) := Prod.isEmpty_right
  { carrier := U
    compactSpace := isCompact_iff_compactSpace.1 hU.isCompact
    orientation := X.toBordismB.orientation.restrictOpens U
    inCollar := isEmptyElim
    outCollar := isEmptyElim
    isLocalDiffeomorph_inCollar := isEmptyElim
    injective_inCollar := isEmptyElim
    preserves_inCollar := isEmptyElim
    isLocalDiffeomorph_outCollar := isEmptyElim
    injective_outCollar := isEmptyElim
    reverses_outCollar := isEmptyElim
    disjoint_range := disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p
    boundary_eq := by
      simp only [image_eq_empty.2 (eq_empty_of_isEmpty _), union_empty]
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have hX : (x : X.toBordismB.carrier) ∉ (𝓡∂ (2 + 1)).boundary X.toBordismB.carrier := by
        rw [X.toBordismB.boundary_eq]
        simp only [image_eq_empty.2 (eq_empty_of_isEmpty _), union_empty, mem_empty_iff_false,
          not_false_eq_true]
      refine hX ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => ?_)
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ (2 + 1)) (n := ∞) U x)
          |>.isInteriorPoint_iff (by simp)).2 hi) hx }

/-- The map `j` embeds the closed decorated cobordism `P` onto a part of `X`: it keeps the
orientation and the part of the graph of `X` in its range is the image of the graph of `P`. -/
structure IsPart (P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) (j : P.toBordismB.carrier → X.toBordismB.carrier) : Prop where
  /-- The embedding is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j
  /-- The embedding is injective. -/
  injective : Injective j
  /-- The embedding keeps the orientation. -/
  preserves : P.toBordismB.orientation.Preserves X.toBordismB.orientation j
  /-- The graph of the part. -/
  figure : X.graph.figure.part (range j) = P.graph.figure.map j

/-- A graph of the oriented manifold of a closed bordism is one of the bordism. -/
theorem exists_graph_of_inManifold
    (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      (DecoratedSurface.empty : DecoratedSurface C).surface)
    (T : InManifold C W.orientation) :
    ∃ G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) W, G.figure = T.figure := by
  have hne : ∀ {p : Set (MarkedPoint C
      (DecoratedSurface.empty : DecoratedSurface C).surface)}, ∀ a ∈ p, False :=
    fun a _ => isEmptyElim a.pt
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · refine ⟨{
      bottom := Boundary.empty
      top := Boundary.empty
      diagram := Diagram.void rfl rfl
      nhd := ∅
      chart := fun h => absurd h Set.not_nonempty_empty
      isOpen_nhd := isOpen_empty
      support_subset_nhd := inter_subset_left.trans (Diagram.void_support (C := C) rfl rfl).subset
      contMDiffOn_chart := fun h => absurd h Set.not_nonempty_empty
      injOn_chart := fun h => absurd h Set.not_nonempty_empty
      preservesAt_chart := fun h => absurd h Set.not_nonempty_empty
      bottom_end := fun a ha => ha.elim
      marks_bottom := fun p hp => (hne p hp).elim
      top_end := fun a ha => ha.elim
      marks_top := fun p hp => (hne p hp).elim }, ?_⟩
    refine Prod.ext (eq_empty_of_forall_notMem fun z hz => ?_)
      (eq_empty_of_forall_notMem fun z hz => ?_)
    · obtain ⟨h, -⟩ := (CobordismGraph.mem_figure_fst_iff _ z).1 hz
      exact Set.not_nonempty_empty h
    · obtain ⟨h, -⟩ := (CobordismGraph.mem_figure_snd_iff _ z).1 hz
      exact Set.not_nonempty_empty h
  let G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) W :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := P.diagram
      nhd := P.nhd
      chart := fun _ => P.chart
      isOpen_nhd := P.isOpen_nhd
      support_subset_nhd := inter_subset_left.trans P.support_subset_nhd
      contMDiffOn_chart := fun _ => P.contMDiffOn_chart
      injOn_chart := fun _ => P.injOn_chart
      preservesAt_chart := fun _ => P.preservesAt_chart
      bottom_end := fun a ha => ha.elim
      marks_bottom := fun p hp => (hne p hp).elim
      top_end := fun a ha => ha.elim
      marks_top := fun p hp => (hne p hp).elim }
  let Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := ⟨W, G, 0⟩
  refine ⟨G, Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)⟩
  · obtain ⟨-, w, hw, -, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
    exact ⟨w, hw, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    have hs : w.1 ∈ P.diagram.support := P.diagram.support_eq_figure.superset (Or.inl ⟨w, hw, rfl⟩)
    exact (G.mem_figure_fst_iff _).2 ⟨⟨_, P.support_subset_nhd hs⟩, w, hw,
      Y.support_diagram_subset_openCube hs, rfl⟩
  · obtain ⟨h, w, hw, he⟩ := (G.mem_figure_snd_iff z).1 hz
    exact ⟨w, hw, he⟩
  · obtain ⟨w, hw, he⟩ := hz
    exact (G.mem_figure_snd_iff z).2 ⟨⟨_, P.support_subset_nhd (P.diagram.support_eq_figure.superset
      (Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self
        ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩)))⟩, w, hw, he⟩

/-- **Every clopen part of a closed decorated cobordism occurs**, with any weight. -/
theorem exists_isPart (U : Opens X.toBordismB.carrier)
    (hU : IsClosed (U : Set X.toBordismB.carrier)) (w : ℤ) :
    ∃ (P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
      (j : P.toBordismB.carrier → X.toBordismB.carrier),
      X.IsPart P j ∧ range j = U ∧ P.weight = w := by
  obtain ⟨T, hT⟩ : ∃ T : InManifold C (X.toBordismB.orientation.restrictOpens U),
      X.IsPartGraph U T := by
    by_cases hne : Nonempty U
    · exact X.exists_isPartGraph U hU
    refine ⟨InManifold.void _, Prod.ext ?_ ?_⟩
    · exact (image_empty _).trans
        (eq_empty_of_forall_notMem fun z hz => hne ⟨⟨z.1, hz.2⟩⟩).symm
    · exact (image_empty _).trans (eq_empty_of_forall_notMem fun z hz =>
        hne ⟨⟨_, hz.2 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩⟩).symm
  obtain ⟨G, hG⟩ := exists_graph_of_inManifold (X.partBordism U hU) T
  refine ⟨⟨X.partBordism U hU, G, w⟩, Subtype.val,
    ⟨Manifold.isLocalDiffeomorph_subtype_val U, Subtype.val_injective,
      X.toBordismB.orientation.restrictOpens_preserves U, ?_⟩, Subtype.range_coe, rfl⟩
  show _ = BordismFigure.map _ G.figure
  rw [hG, hT, Subtype.range_coe]

variable {X}

/-- The points of a coupon of a closed decorated cobordism form a connected set. -/
theorem isPreconnected_range_of_mem_figure_snd {z : (unitSquare → X.toBordismB.carrier) × Arrow C}
    (hz : z ∈ X.graph.figure.2) : _root_.IsPreconnected (range z.1) := by
  obtain ⟨h, w, ⟨c, rfl⟩, -, hs⟩ := (X.graph.mem_figure_snd_iff z).1 hz
  rw [hs.range_eq]
  have hsq : _root_.IsPreconnected unitSquare := isPreconnected_Icc.prod isPreconnected_Icc
  have hc : ContinuousOn (X.graph.chart h ∘ X.graph.diagram.plaque c) unitSquare :=
    (X.graph.contMDiffOn_chart h).continuousOn.comp
      (X.graph.diagram.plaque_contDiff c).continuous.continuousOn fun q hq =>
        X.support_diagram_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))
  have he : range (X.graph.chart h ∘ unitSquare.domRestrict (X.graph.diagram.plaque c)) =
      (X.graph.chart h ∘ X.graph.diagram.plaque c) '' unitSquare := by
    rw [image_eq_range]
    rfl
  exact he ▸ hsq.image _ hc

/-- **Complementary parts glue to the whole.** -/
theorem isGluing_of_isPart
    {P Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {j₁ : P.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : Q.toBordismB.carrier → X.toBordismB.carrier} (h₁ : X.IsPart P j₁) (h₂ : X.IsPart Q j₂)
    (hcompl : range j₂ = (range j₁)ᶜ) (hw : X.weight = P.weight + Q.weight) :
    P.IsGluing Q X := by
  have : IsEmpty (EuclideanHalfSpace 1 ×
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) := Prod.isEmpty_right
  have hc₁ := h₁.isLocalDiffeomorph.contMDiff.continuous
  have hclop : IsClopen (range j₁) :=
    ⟨(isCompact_range hc₁).isClosed,
      h₁.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  have hfst : X.graph.figure.1 = (P.graph.figure.map j₁).1 ∪ (Q.graph.figure.map j₂).1 := by
    rw [← h₁.figure, ← h₂.figure, hcompl]
    ext z
    exact ⟨fun hz => (em (z.1 ∈ range j₁)).imp (⟨hz, ·⟩) (⟨hz, ·⟩),
      fun hz => hz.elim (·.1) (·.1)⟩
  have hsnd : X.graph.figure.2 = (P.graph.figure.map j₁).2 ∪ (Q.graph.figure.map j₂).2 := by
    rw [← h₁.figure, ← h₂.figure, hcompl]
    ext z
    refine ⟨fun hz => ?_, fun hz => hz.elim (·.1) (·.1)⟩
    by_cases hin : (range z.1 ∩ range j₁).Nonempty
    · exact Or.inl ⟨hz, fun q => (isPreconnected_range_of_mem_figure_snd hz).subset_isClopen
        hclop hin (mem_range_self q)⟩
    · exact Or.inr ⟨hz, fun q hq => hin ⟨_, mem_range_self q, hq⟩⟩
  have hsupp : ∀ Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, Y.graph.support =
        Sigma.fst '' Y.graph.figure.1 ∪ ⋃ w ∈ Y.graph.figure.2, range w.1 := fun Y => by
    rw [CobordismGraph.support, Y.graph.iUnion_chart_image_support_eq,
      eq_empty_of_isEmpty (MarkedPoint.pt '' _)]
    simp only [image_empty, union_empty]
  have himg : ∀ {Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (j : Y.toBordismB.carrier → X.toBordismB.carrier),
      j '' Y.graph.support = Sigma.fst '' (Y.graph.figure.map j).1 ∪
        ⋃ w ∈ (Y.graph.figure.map j).2, range w.1 := fun {Y} j => by
    rw [hsupp Y, image_union, image_image, image_iUnion₂]
    simp only [BordismFigure.map, image_image, biUnion_image, range_comp]
  obtain ⟨β, hβ, -⟩ := (DecoratedSurface.empty : DecoratedSurface C).isLagrangian
  refine ⟨j₁, j₂, ⟨⟨hc₁, h₂.isLocalDiffeomorph.contMDiff.continuous⟩,
      ⟨h₁.injective, h₂.injective⟩, ⟨by rw [hcompl, union_compl_self], fun a b =>
        ⟨fun h => absurd (mem_range_self a) (hcompl.subset ⟨b, h.symm⟩), fun ⟨y, _⟩ =>
          isEmptyElim y⟩⟩,
      fun a _ => ⟨h₁.isLocalDiffeomorph a, h₁.preserves a⟩,
      fun b _ => ⟨h₂.isLocalDiffeomorph b, h₂.preserves b⟩, fun y => isEmptyElim y,
      ⟨1, one_pos, isEmptyElim⟩, ⟨1, one_pos, isEmptyElim⟩⟩, ?_, ?_, hsnd, β, hβ, ?_⟩
  · rw [himg, himg, hsupp, hfst, hsnd, image_union, biUnion_union]
    ac_rfl
  · refine Eq.trans ?_ hfst
    have : range (j₁ ∘ P.toBordismB.outEnd) = ∅ := range_eq_empty _
    simp only [this, mem_empty_iff_false, not_false_eq_true, and_true, ofPred_mem_eq]
  · have : Subsingleton (singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
      singularCohomologyB.subsingleton_of_isEmpty _ _ _
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero, hw]

/-- **Two closed cobordisms are complementary parts of their composite.** -/
theorem IsGluing.exists_isPart
    {M N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (h : M.IsGluing N X) :
    ∃ j₁ j₂, X.IsPart M j₁ ∧ X.IsPart N j₂ ∧ range j₂ = (range j₁)ᶜ ∧
      X.weight = M.weight + N.weight := by
  obtain ⟨j₁, j₂, hg, -, hf₁, hf₂, β, -, hw⟩ := h
  have hne : ∀ x : (DecoratedSurface.empty : DecoratedSurface C).surface.carrier, False :=
    fun x => isEmptyElim x
  have hout : ∀ w : M.toBordismB.carrier, w ∉ M.toBordismB.outCollar '' {p | p.1.1 0 = 0} :=
    fun w ⟨p, _, _⟩ => hne p.2
  have hin : ∀ w : N.toBordismB.carrier, w ∉ N.toBordismB.inCollar '' {p | p.1.1 0 = 0} :=
    fun w ⟨p, _, _⟩ => hne p.2
  have hdisj : ∀ a b, j₁ a ≠ j₂ b := fun a b e => hne ((hg.eq_iff a b).1 e).choose
  have h0 : range (j₁ ∘ M.toBordismB.outEnd) = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨y, _⟩ => hne y
  simp only [h0, mem_empty_iff_false, not_false_eq_true, and_true, ofPred_mem_eq] at hf₁
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
    AlgebraicTopology.singularCohomologyB.subsingleton_of_isEmpty _ _ _
  rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero] at hw
  refine ⟨j₁, j₂, ⟨fun w => hg.isLocalDiffeomorphAt_left w (hout w), hg.injective_left,
      fun w => hg.preservesAt_left w (hout w), Prod.ext ?_ ?_⟩,
    ⟨fun w => hg.isLocalDiffeomorphAt_right w (hin w), hg.injective_right,
      fun w => hg.preservesAt_right w (hin w), Prod.ext ?_ ?_⟩, ?_, hw⟩
  · ext z
    refine ⟨fun ⟨hz, a, ha⟩ => ?_, ?_⟩
    · rcases hf₁.le hz with hz | ⟨w, hw, rfl⟩
      exacts [hz, (hdisj _ _ ha).elim]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hf₁.ge (.inl ⟨w, hw, rfl⟩), mem_range_self _⟩
  · ext z
    refine ⟨fun ⟨hz, hr⟩ => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hr ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      rcases hf₂.le hz with hz | ⟨w, hw, rfl⟩
      exacts [hz, (hdisj _ _ ha).elim]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hf₂.ge (.inl ⟨w, hw, rfl⟩), fun q => mem_range_self _⟩
  · ext z
    refine ⟨fun ⟨hz, a, ha⟩ => ?_, ?_⟩
    · rcases hf₁.le hz with ⟨w, hw, rfl⟩ | hz
      exacts [(hdisj _ _ ha.symm).elim, hz]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hf₁.ge (.inr ⟨w, hw, rfl⟩), mem_range_self _⟩
  · ext z
    refine ⟨fun ⟨hz, hr⟩ => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hr ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      rcases hf₂.le hz with ⟨w, hw, rfl⟩ | hz
      exacts [(hdisj _ _ ha.symm).elim, hz]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hf₂.ge (.inr ⟨w, hw, rfl⟩), fun q => mem_range_self _⟩
  · refine (IsCompl.compl_eq ⟨disjoint_left.2 ?_, codisjoint_iff.2 hg.range_union⟩).symm
    rintro _ ⟨a, ha⟩ ⟨b, hb⟩
    exact hdisj a b (ha.trans hb.symm)

variable (X)

/-- **Induction over the components** of a closed decorated cobordism `X`, for a property of its
parts. -/
theorem induction_on_components
    {p : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty →
      Prop}
    (empty : ∀ X, IsEmpty X.toBordismB.carrier → p X)
    (connected : ∀ X, ConnectedSpace X.toBordismB.carrier → p X)
    (glue : ∀ P Q X, P.IsGluing Q X → p P → p Q → p X) : p X := by
  induction hn : Nat.card (ConnectedComponents X.toBordismB.carrier) using Nat.strong_induction_on
    generalizing X with | _ n ih => ?_
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X.toBordismB.carrier
  rcases isEmpty_or_nonempty X.toBordismB.carrier with he | ⟨⟨x⟩⟩
  · exact empty X he
  have : DiscreteTopology (ConnectedComponents X.toBordismB.carrier) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : Finite (ConnectedComponents X.toBordismB.carrier) := finite_of_compact_of_discrete
  let U : Opens X.toBordismB.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hUc : IsClosed (U : Set X.toBordismB.carrier) := isClosed_connectedComponent
  obtain ⟨P, jP, hP, hrP, hwP⟩ := X.exists_isPart U hUc X.weight
  obtain ⟨Q, jQ, hQ, hrQ, hwQ⟩ := X.exists_isPart ⟨(U : Set X.toBordismB.carrier)ᶜ,
    hUc.isOpen_compl⟩ U.isOpen.isClosed_compl 0
  have hPc : ConnectedSpace P.toBordismB.carrier := by
    rw [connectedSpace_iff_univ, ← preimage_range jP, hrP]
    exact isConnected_connectedComponent.preimage_of_isOpenMap hP.injective
      hP.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap hrP.ge
  refine glue P Q X (isGluing_of_isPart hP hQ (hrQ.trans (congrArg compl hrP).symm)
    (by rw [hwP, hwQ, add_zero])) (connected P hPc) (ih _ (hn ▸ ?_) Q rfl)
  have hc := hQ.isLocalDiffeomorph.contMDiff.continuous
  have ho := hQ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  have hi : Function.Injective hc.connectedComponentsMap := by
    intro a b
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    intro e
    have hr : connectedComponent (jQ a) ⊆ range jQ := IsClopen.connectedComponent_subset
      ⟨(isCompact_range hc).isClosed, ho.isOpen_range⟩ (mem_range_self a)
    refine (ConnectedComponents.coe_eq_coe'.2 ?_).symm
    exact (isPreconnected_connectedComponent.preimage_of_isOpenMap hQ.injective ho
      hr).subset_connectedComponent mem_connectedComponent
        (ConnectedComponents.coe_eq_coe'.1 e.symm)
  have := Finite.of_injective _ hi
  have := Fintype.ofFinite (ConnectedComponents Q.toBordismB.carrier)
  have := Fintype.ofFinite (ConnectedComponents X.toBordismB.carrier)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem _ hi (b := ConnectedComponents.mk x) ?_
  rintro ⟨a, ha⟩
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
  exact hrQ.subset (mem_range_self a) (ConnectedComponents.coe_eq_coe'.1 ha)

end DGGPR.DecoratedCobordism

end
