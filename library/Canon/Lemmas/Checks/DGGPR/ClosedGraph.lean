/-
A decorated cobordism with marked points has no closed graph.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.NearFace

/-!
# Closed graphs and marked points

The graph of a decorated cobordism ends at the marked points of its two surfaces, which lie on the
boundary.  A ribbon graph without ends is a compact set in the interior.  So the graph of a
decorated cobordism is such a graph only when neither surface has a marked point.

## Main results

* `Checks.DGGPR.isInteriorPoint_of_mem_support`: a ribbon graph without ends lies in the interior.
* `Checks.DGGPR.mem_closure_figure`: a marked point is a limit of points of the ribbons.
* `Checks.DGGPR.marks_eq_empty`: with a closed graph there are no marked points.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter Manifold
open DGGPR

noncomputable section

universe v u

namespace Checks.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a ribbon graph without ends are interior points of the manifold. -/
theorem isInteriorPoint_of_mem_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} (T : InManifold C o)
    {x : M} (hx : x ∈ T.support) : I.IsInteriorPoint x := by
  obtain ⟨P, -, p, hp, rfl⟩ := hx
  have hpn : p ∈ P.nhd := P.support_subset_nhd hp
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p :=
    ((P.contMDiffOn_chart p hpn).contMDiffAt (P.isOpen_nhd.mem_nhds hpn)).mdifferentiableAt
      (by simp)
  obtain ⟨B, hB, -⟩ := P.preservesAt_chart p hpn
  refine hd.isInteriorPoint_of_surjective_mfderiv (fun w => ?_)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ)))
  obtain ⟨v, hv⟩ := B.surjective w
  exact ⟨v, (hB v).symm.trans hv⟩

/-- Where a drawing ends at a marked point, that point is a limit of images of points of the
drawing in the open cube. -/
theorem mem_closure_of_isProductEnd {F : ClosedOrientedManifold 2} {X : Type}
    [TopologicalSpace X] {c : EuclideanHalfSpace 1 × F.carrier → X} (hc : Continuous c)
    {A B : Boundary C} (D : Diagram A B) {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (ha : a ∈ (if top then B else A).pts) (h : IsProductEnd c N φ top a p) :
    c (halfLineMk 0, p.pt) ∈
      closure (φ '' (Prod.fst '' {z ∈ D.figure.1 | z.1 ∈ openCube})) := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, hk01, hlim, hg, -, hq⟩ := h
  obtain ⟨η, hη, -, -, hcov⟩ := D.exists_nearFace top
  have htend : Tendsto (fun u : ℝ => c (halfLineMk u, p.pt)) (𝓝[>] 0)
      (𝓝 (c (halfLineMk 0, p.pt))) :=
    ((hc.comp (continuous_halfLineMk.prodMk continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hdepth : Tendsto (fun u => outward top * (level top - k u)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := level top)).sub hlim).const_mul (outward top)
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hδ, hdepth.eventually_lt_const hη.1] with u hu hlt
  have hpos : 0 < outward top * (level top - k u) := by
    have := hk01 u hu
    cases top <;> simp [outward, level] <;> linarith [this.1, this.2]
  obtain ⟨ρ, s, hs, hρ⟩ := hcov a ha _ ⟨hpos, hlt⟩
  have hz : D.strand ρ s = (a.1.1, a.1.2, k u) := by
    rw [hρ]
    cases top <;> simp [outward, level]
  have hcube : D.strand ρ s ∈ openCube :=
    D.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => by
      cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]
  refine ⟨_, ⟨_, ⟨⟨ρ, s, Ioo_subset_Icc_self hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube⟩, rfl⟩, ?_⟩
  change φ (D.strand ρ s) = _
  rw [hz, (hq a.1 haU u hu).2, hg]

variable {S S' : DecoratedSurface C}

/-- The images of the points of the ribbons in the open cube are points of the figure of the
graph. -/
theorem image_subset_figure {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty) :
    T.chart h '' (Prod.fst '' {z ∈ T.diagram.figure.1 | z.1 ∈ openCube}) ⊆
      Sigma.fst '' T.figure.1 := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [CobordismGraph.figure, Prod.fst_iSup, Set.iSup_eq_iUnion]
  exact ⟨_, mem_iUnion.2 ⟨h, z, hz, rfl⟩, rfl⟩

/-- **A marked point is an end of the graph**: the marked points of the two surfaces, seen on the
boundary of the cobordism, are limits of points of its ribbons. -/
theorem mem_closure_figure (M : DecoratedCobordism S S') :
    (∀ p ∈ S.marks, M.toBordismB.inEnd p.pt ∈ closure (Sigma.fst '' M.graph.figure.1)) ∧
      ∀ p ∈ S'.marks, M.toBordismB.outEnd p.pt ∈ closure (Sigma.fst '' M.graph.figure.1) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨a, ha, h, hend⟩ := M.graph.marks_bottom p hp
    exact closure_mono (image_subset_figure M.graph h) (mem_closure_of_isProductEnd
      M.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.continuous M.graph.diagram ha hend)
  · obtain ⟨a, ha, h, hend⟩ := M.graph.marks_top p hp
    exact closure_mono (image_subset_figure M.graph h) (mem_closure_of_isProductEnd
      M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous M.graph.diagram ha hend)

/-- **With a closed graph there are no marked points**: when the graph of a decorated cobordism is
a ribbon graph without ends, neither of the two surfaces has a marked point. -/
theorem marks_eq_empty {M : DecoratedCobordism S S'}
    {T : InManifold C M.toBordismB.orientation} (h : M.HasClosedGraph T) :
    S.marks = ∅ ∧ S'.marks = ∅ := by
  have hint : ∀ x ∈ closure (Sigma.fst '' M.graph.figure.1),
      x ∉ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier := by
    intro x hx hb
    have hsub : Sigma.fst '' M.graph.figure.1 ⊆ T.support := by
      rw [T.support_eq_figure, ← h]
      exact subset_union_left
    have hxT := (T.isCompact_support.isClosed.closure_subset_iff.2 hsub) hx
    exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isInteriorPoint_of_mem_support T hxT)) hb
  refine ⟨eq_empty_of_forall_notMem fun p hp => ?_, eq_empty_of_forall_notMem fun p hp => ?_⟩
  · refine hint _ ((mem_closure_figure M).1 p hp) ?_
    rw [M.toBordismB.boundary_eq]
    exact Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  · refine hint _ ((mem_closure_figure M).2 p hp) ?_
    rw [M.toBordismB.boundary_eq]
    exact Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

end Checks.DGGPR

end
