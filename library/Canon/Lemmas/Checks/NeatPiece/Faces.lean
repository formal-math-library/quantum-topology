/-
The two faces of a neat piece of a surface, and their collars.
-/
import Canon.Lemmas.Checks.NeatPiece.Basic
import Canon.Lemmas.Checks.OpenClosed.CollarFaces

/-!
# The faces of a neat piece

The boundary of a neat piece of a surface consists of its edge and of boundary points of the
surface.  These are the two faces of an ⟨2⟩-manifold, so that both have collars.

## Main definitions

* `Checks.NeatPiece.janichStructure`: the two faces.

## Main results

* `Checks.NeatPiece.exists_edgeCollar`: the collar of the edge.
-/

open Set Filter Topology Function Manifold ChartedSpace
open scoped Manifold ContDiff

noncomputable section

namespace Checks.NeatPiece

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  (K : NeatPiece N)

/-- The part of the boundary on the edge. -/
def edgeFace : Set K.Surface := {x | K.val x ∈ edge K.carrier}

/-- The part of the boundary in the boundary of the surface. -/
def boundaryFace : Set K.Surface := {x | (𝓡∂ 2).IsBoundaryPoint (K.val x)}

variable {K}

/-- The number of vanishing coordinates in any chart is the depth. -/
theorem cornerIndex_eq (c : NeatChart K.carrier) {x : K.Surface} (hx : K.val x ∈ c.source) :
    cornerIndex (m := 2) x = (Finset.univ.filter fun i => c.coord (K.val x) i = 0).card := by
  have h := OpenPartialHomeomorph.cornerIndex_eq_of_mem_maximalAtlas (n := ∞) (by simp)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓠 2) x)
    (IsManifold.subset_maximalAtlas (I := 𝓠 2) (n := ∞)
      (show c.pieceChart.chart x ∈ atlas (EuclideanQuadrant 2) K.Surface from ⟨_, x, rfl⟩))
    (mem_chart_source _ x) hx
  refine h.trans ?_
  exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => (Finset.univ.filter fun i => z i = 0).card)
    (c.pieceChart.chart_apply x hx)

/-- The points of the edge are those of the corresponding face. -/
theorem mem_edgeFace_iff {c : NeatChart K.carrier} {x : K.Surface} (hx : K.val x ∈ c.source) :
    x ∈ K.edgeFace ↔ c.coord (K.val x) 1 = 0 :=
  NeatChart.mem_edge_iff hx

theorem mem_boundaryFace_iff {c : NeatChart K.carrier} {x : K.Surface} (hx : K.val x ∈ c.source) :
    x ∈ K.boundaryFace ↔ c.coord (K.val x) 0 = 0 :=
  NeatChart.isBoundaryPoint_iff hx

/-- A point both of whose coordinates vanish is a limit of boundary points one of whose coordinates
does not vanish. -/
theorem mem_closure_of_coord_eq_zero {c : NeatChart K.carrier} {x : K.Surface}
    (hx : K.val x ∈ c.source) (h : c.coord (K.val x) = 0) {i j : Fin 2} (hij : i ≠ j)
    {S : Set K.Surface} (hS : ∀ y : K.Surface, K.val y ∈ c.source → c.coord (K.val y) i = 0 →
      c.coord (K.val y) j ≠ 0 → y ∈ S) : x ∈ closure S := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => t • EuclideanSpace.single j 1
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = c.coord (K.val x) := by simp [g, h]
  have hgd : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ c.domain := nhdsWithin_le_nhds
    (hg.continuousAt.eventually (c.isOpen_domain.mem_nhds
      (show g 0 ∈ c.domain by rw [hg0]; exact NeatChart.coord_mem hx)))
  have hgn : ∀ t : ℝ, 0 ≤ t → ∀ k, 0 ≤ g t k := fun t ht k => by
    by_cases hk : k = j
    · subst hk
      simpa [g] using ht
    · simp [g, hk]
  have h1 : Tendsto (fun t => c.point (g t)) (𝓝[>] 0) (𝓝 (K.val x)) := by
    have h2 : ContinuousWithinAt c.point (c.domain ∩ range (𝓡∂ 2)) (g 0) := by
      rw [hg0]
      exact NeatChart.contMDiffOn_point.continuousOn _ ⟨NeatChart.coord_mem hx, mem_range_self _⟩
    have h3 : Tendsto g (𝓝[>] 0) (𝓝[c.domain ∩ range (𝓡∂ 2)] (g 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hg.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hgd, self_mem_nhdsWithin] with t ht ht0
      exact ⟨ht, NeatChart.mem_range_iff.2 (hgn t (le_of_lt ht0) 0)⟩
    have h4 := h2.tendsto.comp h3
    rwa [hg0, NeatChart.point_coord hx] at h4
  refine (Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image S).symm ▸
    (mem_closure_of_tendsto h1 ?_ : K.val x ∈ closure (K.val '' S))
  filter_upwards [hgd, self_mem_nhdsWithin] with t ht ht0
  have h5 : c.coord (c.point (g t)) = g t := NeatChart.coord_point ht (hgn t (le_of_lt ht0) 0)
  have h6 : c.point (g t) ∈ K.carrier := (c.mem_iff _ (NeatChart.point_mem ht)).2 (by
    change 0 ≤ c.coord (c.point (g t)) 1
    rw [h5]
    exact hgn t (le_of_lt ht0) 1)
  refine ⟨⟨_, h6⟩, hS _ (NeatChart.point_mem ht) ?_ ?_, rfl⟩
  · change c.coord (c.point (g t)) i = 0
    rw [h5]
    simp [g, hij]
  · change c.coord (c.point (g t)) j ≠ 0
    rw [h5]
    simpa [g] using (ne_of_gt ht0 : t ≠ 0)

variable [IsManifold (𝓡∂ 2) ∞ N]

/-- **The faces of a neat piece** are its edge and its points in the boundary of the surface. -/
theorem isTwoFaces : IsTwoFaces ![K.edgeFace, K.boundaryFace] where
  isClosed := Fin.forall_fin_two.2 ⟨K.isClosed_edge.preimage contMDiff_val.continuous,
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).preimage contMDiff_val.continuous⟩
  iUnion_eq := by
    ext x
    obtain ⟨c, hc⟩ := K.exists_chart _ (val_mem x)
    rw [mem_iUnion, Fin.exists_fin_two]
    refine Iff.trans ?_ isBoundaryPoint_iff_cornerIndex_pos.symm
    rw [cornerIndex_eq c hc, Finset.card_pos]
    refine Iff.trans (or_congr (mem_edgeFace_iff hc) (mem_boundaryFace_iff hc)) ?_
    refine ⟨?_, fun ⟨i, hi⟩ => ?_⟩
    · rintro (h | h)
      exacts [⟨1, by simpa using h⟩, ⟨0, by simpa using h⟩]
    · have h := (Finset.mem_filter.1 hi).2
      fin_cases i
      exacts [Or.inr h, Or.inl h]
  cornerIndex_eq x h0 h1 := by
    obtain ⟨c, hc⟩ := K.exists_chart _ (val_mem x)
    rw [cornerIndex_eq c hc, Finset.filter_true_of_mem fun i _ => ?_]
    · rfl
    · fin_cases i
      exacts [(mem_boundaryFace_iff hc).1 h1, (mem_edgeFace_iff hc).1 h0]
  mem_closure x hx := by
    obtain ⟨c, hc⟩ := K.exists_chart _ (val_mem x)
    have h : c.coord (K.val x) = 0 := by
      rw [cornerIndex_eq c hc] at hx
      have h1 := Finset.eq_univ_of_card _ (hx.trans (Fintype.card_fin 2).symm)
      ext i
      have h2 := Finset.mem_univ i
      rw [← h1] at h2
      exact (Finset.mem_filter.1 h2).2
    have hb : ∀ (y : K.Surface), K.val y ∈ c.source → ∀ i, c.coord (K.val y) i = 0 →
        y ∈ (𝓠 2).boundary K.Surface := fun y hy i hi => by
      refine isBoundaryPoint_iff_cornerIndex_pos.2 ?_
      rw [cornerIndex_eq c hy, Finset.card_pos]
      exact ⟨i, by simpa using hi⟩
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine mem_closure_of_coord_eq_zero hc h (i := 0) (j := 1) (by decide) fun y hy h0 h1 =>
        ⟨hb y hy 0 h0, fun hy' => h1 ((mem_edgeFace_iff hy).1 hy')⟩
    · refine mem_closure_of_coord_eq_zero hc h (i := 1) (j := 0) (by decide) fun y hy h0 h1 =>
        ⟨hb y hy 1 h0, fun hy' => h1 ((mem_boundaryFace_iff hy).1 hy')⟩

/-- Close to every point of the piece there are points off the edge. -/
theorem frequently_notMem_edge (x : K.Surface) :
    ∃ᶠ z in 𝓝 (K.val x), z ∈ K.carrier ∧ z ∉ edge K.carrier := by
  have h : ∃ᶠ y in 𝓝 x, (𝓠 2).IsInteriorPoint y :=
    mem_closure_iff_frequently.1 ((𝓠 2).dense_interior x)
  refine Tendsto.frequently (f := K.val) (contMDiff_val.continuous.tendsto _) (h.mono fun y hy =>
    ⟨val_mem y, fun hy' => ((𝓠 2).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy ?_⟩)
  have h1 : y ∈ ⋃ i, ![K.edgeFace, K.boundaryFace] i := mem_iUnion.2 ⟨0, hy'⟩
  rwa [isTwoFaces.iUnion_eq] at h1

variable (K) in
/-- The ⟨2⟩-manifold of a neat piece: its edge and its points in the boundary of the surface. -/
def janichStructure : JanichStructure (m := 2) K.Surface 2 := isTwoFaces.janichStructure

omit [IsManifold (𝓡∂ 2) ∞ N] in
/-- The end points of the edge are its points in the boundary of the surface. -/
theorem isBoundaryPoint_edge_iff (z : K.Edge) :
    (𝓡∂ 1).IsBoundaryPoint z ↔ (𝓡∂ 2).IsBoundaryPoint (K.edgeVal z) := by
  obtain ⟨c, hc⟩ : ∃ c : NeatChart K.carrier, K.edgeVal z ∈ c.source := K.exists_chart _ z.2.1
  have h : (𝓡∂ 1).IsInteriorPoint z ↔ c.edgeChart.coord (K.edgeVal z) ∈ interior (range (𝓡∂ 1)) :=
    PieceChart.isInteriorPoint_iff K.exists_edgeChart c.edgeChart z hc
  rw [(𝓡∂ 1).isBoundaryPoint_iff_not_isInteriorPoint, h,
    interior_range_modelWithCornersEuclideanHalfSpace, NeatChart.isBoundaryPoint_iff hc]
  change ¬0 < (NeatCurve.firstCoord 2 (c.coord (K.edgeVal z))) 0 ↔ _
  rw [NeatCurve.firstCoord_apply_zero]
  exact ⟨fun h => le_antisymm (not_lt.1 h) (c.zero_le_coord _), fun h => h.le.not_gt⟩

/-- The two faces make up the boundary. -/
theorem edgeFace_union_boundaryFace :
    K.edgeFace ∪ K.boundaryFace = (𝓠 2).boundary K.Surface := by
  rw [← isTwoFaces.iUnion_eq]
  ext x
  simp [Fin.exists_fin_two]

/-- The corners lie on both faces. -/
theorem mem_faces_of_cornerIndex_eq_two {x : K.Surface} (h : cornerIndex (m := 2) x = 2) :
    x ∈ K.edgeFace ∧ x ∈ K.boundaryFace := by
  refine ⟨(isTwoFaces (K := K).isClosed 0).closure_subset_iff.2 ?_ (isTwoFaces.mem_closure _ h 1),
    (isTwoFaces (K := K).isClosed 1).closure_subset_iff.2 ?_ (isTwoFaces.mem_closure _ h 0)⟩
  · exact fun y hy => (edgeFace_union_boundaryFace.superset hy.1).resolve_right hy.2
  · exact fun y hy => (edgeFace_union_boundaryFace.superset hy.1).resolve_left hy.2

/-- A collar of the other face meets the edge in its sides. -/
theorem collar_mem_edgeFace_iff {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 1) P] [IsManifold (𝓡∂ 1) ∞ P]
    {c : EuclideanHalfSpace 1 × P → K.Surface} (hc : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c)
    (hi : Injective c) (hb : (range fun z => c (halfLineMk 0, z)) = K.boundaryFace)
    (t : EuclideanHalfSpace 1) (z : P) :
    c (t, z) ∈ K.edgeFace ↔ (𝓡∂ 1).IsBoundaryPoint z := by
  constructor
  · intro h
    refine ((isBoundaryPoint_collar_iff hc t z).1 (edgeFace_union_boundaryFace.subset
      (.inl h))).elim (fun ht => ?_) id
    subst ht
    exact ((cornerIndex_collar_eq_two_iff hc _ z).1
      (isTwoFaces.cornerIndex_eq _ h (hb.subset ⟨z, rfl⟩))).2
  · intro h
    refine (edgeFace_union_boundaryFace.superset
      ((isBoundaryPoint_collar_iff hc t z).2 (.inr h))).elim id fun h1 => ?_
    obtain ⟨z', hz'⟩ := hb.superset h1
    exact (mem_faces_of_cornerIndex_eq_two
      ((cornerIndex_collar_eq_two_iff hc t z).2 ⟨(congrArg Prod.fst (hi hz')).symm, h⟩)).1

variable [CompactSpace N] [T2Space N]

/-- **The collar of the edge.** -/
theorem exists_edgeCollar (K : NeatPiece N) :
    ∃ c : EuclideanHalfSpace 1 × K.Edge → K.Surface, IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c ∧
      Injective c ∧ ∀ z, c (halfLineMk 0, z) = K.edgeIncl z := by
  refine exists_collar_of_janich K.janichStructure 0 (by rw [finrank_euclideanSpace_fin])
    contMDiff_edgeIncl injective_edgeIncl injective_mfderiv_edgeIncl ?_ fun z hz =>
      mem_biUnion (show (1 : Fin 2) ≠ 0 by decide) ((isBoundaryPoint_edge_iff z).1 hz)
  ext x
  exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨K.val x, hx⟩, rfl⟩⟩

/-- **The collar of the other face**, parametrised by a curve. -/
theorem exists_boundaryCollar {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 1) P] [IsManifold (𝓡∂ 1) ∞ P] [CompactSpace P]
    {j : P → K.Surface} (hj : ContMDiff (𝓡∂ 1) (𝓠 2) ∞ j) (hji : Injective j)
    (hjd : ∀ z, Injective (mfderiv (𝓡∂ 1) (𝓠 2) j z)) (hjr : range j = K.boundaryFace)
    (hjb : ∀ z, (𝓡∂ 1).IsBoundaryPoint z → j z ∈ K.edgeFace) :
    ∃ c : EuclideanHalfSpace 1 × P → K.Surface, IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c ∧
      Injective c ∧ ∀ z, c (halfLineMk 0, z) = j z :=
  exists_collar_of_janich K.janichStructure 1 (by rw [finrank_euclideanSpace_fin]) hj hji hjd hjr
    fun z hz => mem_biUnion (show (0 : Fin 2) ≠ 1 by decide) (hjb z hz)

end Checks.NeatPiece
