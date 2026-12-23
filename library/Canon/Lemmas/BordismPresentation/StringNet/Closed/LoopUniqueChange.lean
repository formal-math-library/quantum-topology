import Canon.Lemmas.BordismPresentation.StringNet.Forest.Uniqueness
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists

/-!
# Changing a graph inside a small disc

When the vertices and the edges of a graph are moved inside a disc that holds at most one vertex
and no whole edge, nothing moving on the sides, the graph keeps its value there, and so a local
function keeps its value.

## Main results

* `BordismPresentation.StringNets.hasValue_of_change`: the value is kept.
* `BordismPresentation.StringNets.hasValue_and_agreeOutside_of_change`: nothing changes outside.
* `BordismPresentation.StringNets.IsLocalIn.eq_of_change`: local functions.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- Two positions are equal or both in `O`. -/
def EqOrBothMem (O : Set S) (x y : S) : Prop :=
  x = y ∨ x ∈ O ∧ y ∈ O

theorem EqOrBothMem.symm {O : Set S} {x y : S} (h : EqOrBothMem O x y) : EqOrBothMem O y x :=
  h.imp Eq.symm And.symm

theorem EqOrBothMem.mono {O O' : Set S} {x y : S} (h : EqOrBothMem O x y) (hO : O ⊆ O') :
    EqOrBothMem O' x y :=
  h.imp_right fun h => ⟨hO h.1, hO h.2⟩

theorem EqOrBothMem.mem_iff {O K : Set S} {x y : S} (h : EqOrBothMem O x y) (hK : O ⊆ K) :
    x ∈ K ↔ y ∈ K :=
  h.elim (fun e => e ▸ Iff.rfl) fun h => iff_of_true (hK h.1) (hK h.2)

theorem EqOrBothMem.eq_of_notMem {O : Set S} {x y : S} (h : EqOrBothMem O x y) (hy : y ∉ O) :
    x = y :=
  h.resolve_right fun h => hy h.2

/-- One direction of the agreement outside a set in which the change takes place. -/
theorem occursOutside_of_change (G : GraphData C S) {K : Set S}
    {vx vx' : Fin G.numVertices → S} {ed ed' : Fin G.numEdges → ℝ → S}
    (hvx : ∀ v, EqOrBothMem K (vx' v) (vx v))
    (hed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, EqOrBothMem K (ed' e t) (ed e t))
    (hzero : ∀ a : Fin G.numEdges × Bool, ∀ v, a ∈ G.halfEdges v → vx v ∉ K →
      ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), ed a.1 (cond a.2 t (1 - t)) ∉ K) :
    ({ G with vertex := vx, edge := ed } : GraphData C S).OccursOutside
      { G with vertex := vx', edge := ed' } K := by
  refine ⟨fun e a ha b hb _ hn => ⟨e, id, rfl, strictMonoOn_id, continuousOn_id,
    fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t ht =>
      (hed e t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).eq_of_notMem (hn t ht)⟩,
    fun v hv => ⟨v, (hvx v).eq_of_notMem hv, rfl, by simp, fun i a ha => ?_⟩⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hzero a v (List.mem_of_getElem? ha) hv)
  refine ⟨a, ha, min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, id, rfl,
    strictMonoOn_id, continuousOn_id, fun t ht => ⟨ht.1, ht.2.trans (min_le_right _ _)⟩,
    fun t ht => ?_⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hout : ed a.1 (cond a.2 t (1 - t)) ∉ K := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left _ _)], htI⟩
  refine (hed a.1 _ ?_).eq_of_notMem hout
  cases a.2
  exacts [⟨sub_nonneg.2 htI.2, sub_le_self _ htI.1⟩, htI]

end Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' V : Set S}
  {h : ℂ → S} {Q : Set ℂ}

omit [PivotalCategoryB C] [T2Space S] in
/-- The points of the frontier of a piece are not images of inner points. -/
theorem notMem_image_interior (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {z : ℂ}
    (hz : z ∈ frontier Q) : h z ∉ h '' interior Q := by
  rintro ⟨w, hw, e⟩
  exact hz.2
    (hd.injOn (hQ.subset (interior_subset hw)) (hQ.subset (hQ.frontier_subset hz)) e ▸ hw)

/-- **A change inside a small piece keeps the value.** -/
theorem hasValue_of_change (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hi : (interior Q).Nonempty)
    (G' : ColouredGraph C σ V) {vx : Fin G.numVertices → S} {ed : Fin G.numEdges → ℝ → S}
    (hG' : G'.toGraphData = { G.toGraphData with vertex := vx, edge := ed })
    (hvx : ∀ v, EqOrBothMem (h '' interior Q) (vx v) (G.vertex v))
    (hed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, EqOrBothMem (h '' interior Q) (ed e t) (G.edge e t))
    (hone : ∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h Q L c) :
    HasValue G'.toGraphData h Q L c := by
  have hsub : h '' interior Q ⊆ h '' Q := image_mono interior_subset
  have H := hasLegs_of_hasValue G hd hv hQ
  have H' : HasLegs G'.toGraphData h Q L := by
    rw [hG']
    refine ⟨H.mem_frontier, fun x hx => ?_, H.nodup, H.isCcw, fun z hz hs => H.exists_leg z hz ?_,
      fun z hz v e => ?_⟩
    · obtain ⟨e, τ, hτ, he, hc, hev⟩ := H.isLegAt x hx
      refine ⟨e, τ, hτ, ?_, hc, ?_⟩
      · show ed e τ = h x.point
        rw [(hed e τ (Ioo_subset_Icc_self hτ)).eq_of_notMem, he]
        rw [he]
        exact notMem_image_interior hd hQ (H.mem_frontier x hx)
      · filter_upwards [hev, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)] with t ht htI
        exact ((hed e t htI).mem_iff hsub).trans ht
    · have hout := notMem_image_interior hd hQ hz
      rcases hs with ⟨v, hv⟩ | hs
      · exact .inl ⟨v, ((hvx v).symm.eq_of_notMem
          (by rw [show vx v = h z from hv]; exact hout)).trans hv⟩
      · obtain ⟨e, t, ht, het⟩ := mem_iUnion.1 hs
        exact .inr (mem_iUnion.2 ⟨e, t, ht,
          ((hed e t ht).symm.eq_of_notMem
            (by rw [show ed e t = h z from het]; exact hout)).trans het⟩)
    · refine H.vertex_ne z hz v (((hvx v).symm.eq_of_notMem ?_).trans e)
      rw [show vx v = h z from e]
      exact notMem_image_interior hd hQ hz
  obtain ⟨L', c', hv'⟩ := exists_hasValue G' hd hQ (isTransverse_of_hasLegs G' hd hQ hi H')
  obtain ⟨a, ht⟩ := exists_turned ((hasLegs_of_hasValue G' hd hv' hQ).isRotated G' hi H') c'
  have ha := ht.hasValue hv'
  rwa [hasValue_forest_unique_of_frontier hC G hd hQ G' hG' (fun v => (hvx v).mem_iff hsub)
    (fun e t ht => (hed e t ht).mem_iff hsub) (fun e t ht z hz he => ?_) hone hwhole hv ha]
  rw [(hed e t (Ioo_subset_Icc_self ht)).eq_of_notMem, he]
  rw [he]
  exact notMem_image_interior hd hQ hz

/-- **A change inside a small disc** keeps the value there and everything outside. -/
theorem hasValue_and_agreeOutside_of_change (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ U h)
    (G G' : ColouredGraph C σ U') {vx : Fin G.numVertices → S} {ed : Fin G.numEdges → ℝ → S}
    (hG' : G'.toGraphData = { G.toGraphData with vertex := vx, edge := ed })
    (hvx : ∀ v, EqOrBothMem (h '' openUnitSquare) (vx v) (G.vertex v))
    (hed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, EqOrBothMem (h '' openUnitSquare) (ed e t) (G.edge e t))
    (hone : ∀ v w, G.vertex v ∈ h '' unitSquare → G.vertex w ∈ h '' unitSquare → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' unitSquare) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) :
    HasValue G'.toGraphData h unitSquare L c ∧
      G.AgreeOutside G'.toGraphData (h '' unitSquare) := by
  refine ⟨hasValue_of_change hC G hd isPiece_unitSquare ⟨_, squareCentre_mem_interior⟩ G' hG'
    (by rwa [interior_unitSquare]) (by rwa [interior_unitSquare]) hone hwhole hv, ?_⟩
  have hsub : h '' openUnitSquare ⊆ h '' unitSquare := image_mono openUnitSquare_subset
  have hK : IsClosed (h '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  -- an edge leaving a vertex outside the disc is outside for a while
  have hzero : ∀ (H : ColouredGraph C σ U') (a : Fin H.numEdges × Bool) (v : Fin H.numVertices),
      a ∈ H.halfEdges v → H.vertex v ∉ h '' unitSquare →
        ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), H.edge a.1 (cond a.2 t (1 - t)) ∉ h '' unitSquare := by
    rintro H ⟨e, b⟩ v ha hout
    have hI : MapsTo (fun t : ℝ => cond b t (1 - t)) (Icc 0 1) (Icc 0 1) := fun t ht => by
      cases b
      exacts [⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ht]
    have hc : ContinuousWithinAt (fun t => H.edge e (cond b t (1 - t))) (Icc 0 1) 0 :=
      ((continuousOn_graph_edge H e).comp (by
        cases b <;> simp only [cond_true, cond_false] <;> fun_prop) hI) 0
        (left_mem_Icc.2 zero_le_one)
    refine hc (hK.isOpen_compl.mem_nhds ?_)
    have h0 := (H.mem_halfEdges v _).1 ha
    cases b
    · simpa [H.edge_one, show H.target e = v from h0] using hout
    · simpa [H.edge_zero, show H.source e = v from h0] using hout
  obtain ⟨D, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := G'
  dsimp only at hG'
  subst hG'
  exact ⟨occursOutside_of_change G.toGraphData (fun v => (hvx v).mono hsub)
      (fun e t ht => (hed e t ht).mono hsub) (hzero G),
    occursOutside_of_change G.toGraphData (fun v => (hvx v).symm.mono hsub)
      (fun e t ht => (hed e t ht).symm.mono hsub)
      (hzero ⟨_, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩)⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] {M : Type*} [AddCommGroup M]
  [Module k M] {f : ColouredGraph C σ U' → M}

/-- **A change inside a small disc keeps the value of a local function.** -/
theorem IsLocalIn.eq_of_change (hf : IsLocalIn k U f) (hC : IsUnitCentral C)
    (hd : IsEmbeddedDisc σ U h) (G G' : ColouredGraph C σ U') {vx : Fin G.numVertices → S}
    {ed : Fin G.numEdges → ℝ → S}
    (hG' : G'.toGraphData = { G.toGraphData with vertex := vx, edge := ed })
    (hvx : ∀ v, EqOrBothMem (h '' openUnitSquare) (vx v) (G.vertex v))
    (hed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, EqOrBothMem (h '' openUnitSquare) (ed e t) (G.edge e t))
    (hone : ∀ v w, G.vertex v ∈ h '' unitSquare → G.vertex w ∈ h '' unitSquare → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' unitSquare) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) : f G = f G' :=
  have h' := hasValue_and_agreeOutside_of_change hC hd G G' hG' hvx hed hone hwhole hv
  hf.eq_of_hasValue hd hv h'.1 h'.2

end BordismPresentation.StringNets
