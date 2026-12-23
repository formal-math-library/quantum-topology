import Canon.Lemmas.DGGPR.LawsHold.SupportClosed

/-!
# The ribbons of a graph in a bordism with their ends

The core of a ribbon inside the bordism tends at the free ends of the ribbon to the marked points
there.  So different ribbons are disjoint also with their ends.

## Main definitions

* `DGGPR.CobordismGraph.innerStrand`: the part of the core of a ribbon inside the bordism.
* `DGGPR.CobordismGraph.core`: its closure in the bordism.
* `DGGPR.CobordismGraph.IsEndpoint`: a ribbon ends at a marked point.

## Main results

* `DGGPR.CobordismGraph.disjoint_core`: different ribbons have disjoint cores.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR

/-- A product end determines the point of the face. -/
theorem IsProductEnd.fst_eq {C : Type u} {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    (hφ : InjOn φ N) {top : Bool} {a a' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (h : IsProductEnd c N φ top a p) (h' : IsProductEnd c N φ top a' p) : a.1 = a'.1 := by
  obtain ⟨-, -, g, k, U, δ, -, ha, hδ, -, -, -, hg, -, hq⟩ := h
  obtain ⟨-, -, g', k', U', δ', -, ha', hδ', -, -, -, hg', -, hq'⟩ := h'
  obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hδ hδ')
  obtain ⟨h₁, e₁⟩ := hq a.1 ha u ⟨hu, hu'.trans_le (min_le_left _ _)⟩
  obtain ⟨h₂, e₂⟩ := hq' a'.1 ha' u ⟨hu, hu'.trans_le (min_le_right _ _)⟩
  have e := hφ h₁ h₂ (e₁.trans ((congrArg (fun y => c (halfLineMk u, y)) (hg.trans hg'.symm)).trans
    e₂.symm))
  exact Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) e)
    (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e)

namespace CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (G : CobordismGraph (S := S) (S' := S') W)

/-- The points of a ribbon inside the cube. -/
def innerStrand (r : Fin G.diagram.graph.ribbons) : Set (ℝ × ℝ × ℝ) :=
  G.diagram.strand r '' {s ∈ Icc (0 : ℝ) 1 | G.diagram.strand r s ∈ openCube}

theorem Ioo_subset_inner (r : Fin G.diagram.graph.ribbons) :
    Ioo (0 : ℝ) 1 ⊆ {s ∈ Icc (0 : ℝ) 1 | G.diagram.strand r s ∈ openCube} := fun s hs =>
  ⟨Ioo_subset_Icc_self hs, G.diagram.strand_mem_openCube r s (Ioo_subset_Icc_self hs) fun e _ he =>
    by cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]⟩

theorem isPreconnected_innerStrand (r : Fin G.diagram.graph.ribbons) :
    _root_.IsPreconnected (G.innerStrand r) := by
  refine IsPreconnected.image ?_ _ (G.diagram.strand_contDiff r).continuous.continuousOn
  refine isPreconnected_Ioo.subset_closure (G.Ioo_subset_inner r) ?_
  rw [closure_Ioo zero_ne_one]
  exact fun s hs => hs.1

theorem innerStrand_subset_nhd (r : Fin G.diagram.graph.ribbons) : G.innerStrand r ⊆ G.nhd := by
  rintro _ ⟨s, hs, rfl⟩
  exact G.support_subset_nhd ⟨G.diagram.strand_mem_support r hs.1, hs.2⟩

theorem nonempty_innerStrand (r : Fin G.diagram.graph.ribbons) : (G.innerStrand r).Nonempty :=
  ⟨_, mem_image_of_mem _ (G.Ioo_subset_inner r ⟨by norm_num, by norm_num⟩ :
    (1 / 2 : ℝ) ∈ {s ∈ Icc (0 : ℝ) 1 | G.diagram.strand r s ∈ openCube})⟩

theorem nonempty_nhd (r : Fin G.diagram.graph.ribbons) : G.nhd.Nonempty :=
  (G.nonempty_innerStrand r).mono (G.innerStrand_subset_nhd r)

theorem continuousOn_chart_innerStrand (r : Fin G.diagram.graph.ribbons) :
    ContinuousOn (G.chart (G.nonempty_nhd r)) (G.innerStrand r) :=
  (G.contMDiffOn_chart _).continuousOn.mono (G.innerStrand_subset_nhd r)

/-- The core of a ribbon in the bordism, with its ends. -/
def core (r : Fin G.diagram.graph.ribbons) : Set W.carrier :=
  closure (G.chart (G.nonempty_nhd r) '' G.innerStrand r)

theorem isPreconnected_core (r : Fin G.diagram.graph.ribbons) : _root_.IsPreconnected (G.core r) :=
  ((G.isPreconnected_innerStrand r).image _ (G.continuousOn_chart_innerStrand r)).closure

theorem nonempty_core (r : Fin G.diagram.graph.ribbons) : (G.core r).Nonempty :=
  ((G.nonempty_innerStrand r).image _).closure

/-- Over the point `a` of a face of the cube the graph ends at the point `x` of the boundary. -/
def IsEndpoint (h : G.nhd.Nonempty) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (x : W.carrier) :
    Bool → Prop
  | false => ∃ p ∈ S.marks, IsProductEnd W.inCollar G.nhd (G.chart h) false a p ∧
      W.inEnd p.pt = x
  | true => ∃ p ∈ S'.marks, IsProductEnd W.outCollar G.nhd (G.chart h) true a p ∧
      W.outEnd p.pt = x

variable {G}

theorem IsEndpoint.exists_boundaryMap {h : G.nhd.Nonempty} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {x : W.carrier} {top : Bool} (hx : G.IsEndpoint h a x top) : ∃ y, W.boundaryMap y = x := by
  cases top
  · obtain ⟨p, -, -, rfl⟩ := hx
    exact ⟨.inl p.pt, rfl⟩
  · obtain ⟨p, -, -, rfl⟩ := hx
    exact ⟨.inr p.pt, rfl⟩

/-- The endpoint of a ribbon determines the point of the face. -/
theorem IsEndpoint.eq {h : G.nhd.Nonempty} {a a' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {x : W.carrier}
    {top top' : Bool} (hx : G.IsEndpoint h a x top) (hx' : G.IsEndpoint h a' x top') :
    a.1 = a'.1 ∧ top = top' := by
  cases top <;> cases top' <;> obtain ⟨p, hp, ha, rfl⟩ := hx <;> obtain ⟨p', hp', ha', e⟩ := hx'
  · obtain rfl := S.injOn_pt hp hp' (Sum.inl_injective (W.injective_boundaryMap e.symm))
    exact ⟨ha.fst_eq (G.injOn_chart h) ha', rfl⟩
  · exact (Sum.inr_ne_inl (W.injective_boundaryMap e)).elim
  · exact (Sum.inl_ne_inr (W.injective_boundaryMap e)).elim
  · obtain rfl := S'.injOn_pt hp hp' (Sum.inr_injective (W.injective_boundaryMap e.symm))
    exact ⟨ha.fst_eq (G.injOn_chart h) ha', rfl⟩

variable (G)

/-- The core of a ribbon tends only to the marked points at its free ends. -/
theorem mem_closure_innerStrand {h : G.nhd.Nonempty} {r : Fin G.diagram.graph.ribbons}
    {x : W.carrier} (hx : x ∈ closure (G.chart h '' G.innerStrand r)) :
    x ∈ G.chart h '' G.innerStrand r ∨ ∃ top, ∃ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool,
      (a.1.1, a.1.2, level top) ∈ G.diagram.strand r '' Icc 0 1 ∧ G.IsEndpoint h a x top := by
  set l := comap (G.chart h) (𝓝 x) ⊓ 𝓟 (G.innerStrand r)
  have : l.NeBot := by
    refine ⟨fun hbot => ?_⟩
    obtain ⟨V, hV, hsub⟩ := mem_comap.1 (mem_inf_principal.1 (empty_mem_iff_bot.2 hbot))
    obtain ⟨_, hyV, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hx V hV
    exact hsub hyV hz
  obtain ⟨q, hq, hqc⟩ := (isCompact_Icc.image
    (G.diagram.strand_contDiff r).continuous).exists_clusterPt (f := l)
      (inf_le_right.trans (principal_mono.2 (image_mono fun _ hs => hs.1)))
  have : (l ⊓ 𝓝 q).NeBot := by
    rw [inf_comm]
    exact hqc
  have hxl : Tendsto (G.chart h) (l ⊓ 𝓝 q) (𝓝 x) :=
    tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
  have hlD : l ⊓ 𝓝 q ≤ 𝓟 (G.diagram.support ∩ openCube) :=
    inf_le_left.trans (inf_le_right.trans (principal_mono.2 (by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨G.diagram.strand_mem_support r hs.1, hs.2⟩)))
  obtain ⟨s, hs, rfl⟩ := hq
  have hsup := G.diagram.strand_mem_support r hs
  rcases mem_openCube_or_face G.diagram hsup with hcube | ⟨top, a, ha, e⟩
  · refine Or.inl ⟨_, ⟨s, ⟨hs, hcube⟩, rfl⟩, tendsto_nhds_unique ?_ hxl⟩
    exact (G.mdifferentiableAt_chart h (G.support_subset_nhd ⟨hsup, hcube⟩)).continuousAt.tendsto
      |>.mono_left inf_le_right
  · refine Or.inr ⟨top, a, ⟨s, hs, e⟩, ?_⟩
    cases top
    · obtain ⟨p, hp, _, hend⟩ := G.bottom_end a ha
      exact ⟨p, hp, hend, (hend.eq_of_tendsto W.isLocalDiffeomorph_inCollar.contMDiff.continuous
        W.injective_inCollar G.diagram ha (e ▸ inf_le_right) hlD hxl).symm⟩
    · obtain ⟨p, hp, _, hend⟩ := G.top_end a ha
      exact ⟨p, hp, hend, (hend.eq_of_tendsto W.isLocalDiffeomorph_outCollar.contMDiff.continuous
        W.injective_outCollar G.diagram ha (e ▸ inf_le_right) hlD hxl).symm⟩

/-- **Different ribbons have disjoint cores.** -/
theorem disjoint_core {r r' : Fin G.diagram.graph.ribbons} (hr : r ≠ r') :
    Disjoint (G.core r) (G.core r') := by
  have h := G.nonempty_nhd r
  have hne {q} (hq : q ∈ G.diagram.strand r '' Icc 0 1) (hq' : q ∈ G.diagram.strand r' '' Icc 0 1) :
      False := by
    obtain ⟨s, hs, rfl⟩ := hq
    obtain ⟨s', hs', e⟩ := hq'
    exact hr (G.diagram.strand_injective r r' s s' hs hs' e.symm).1
  have hsub (r) : G.innerStrand r ⊆ G.diagram.strand r '' Icc 0 1 := image_mono fun _ hs => hs.1
  rw [disjoint_left]
  intro x hx hx'
  rcases G.mem_closure_innerStrand hx with ⟨q, hq, rfl⟩ | ⟨top, a, ha, hax⟩ <;>
    rcases G.mem_closure_innerStrand hx' with ⟨q', hq', e⟩ | ⟨top', a', ha', hax'⟩
  · obtain rfl := G.injOn_chart h (G.innerStrand_subset_nhd r' hq')
      (G.innerStrand_subset_nhd r hq) e
    exact hne (hsub r hq) (hsub r' hq')
  · obtain ⟨y, hy⟩ := hax'.exists_boundaryMap
    exact G.chart_ne_boundaryMap h (G.innerStrand_subset_nhd r hq) y hy.symm
  · obtain ⟨y, hy⟩ := hax.exists_boundaryMap
    exact G.chart_ne_boundaryMap h (G.innerStrand_subset_nhd r' hq') y (e.trans hy.symm)
  · obtain ⟨e, rfl⟩ := hax.eq hax'
    rw [e] at ha
    exact hne ha ha'

end CobordismGraph

end DGGPR

end
