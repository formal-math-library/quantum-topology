import Canon.Lemmas.BordismPresentation.StringNet.Marked.CentreStar
import Canon.Lemmas.BordismPresentation.StringNet.Marked.EndStar

/-!
# The dual graph with marked points

## Main definitions

* `BordismPresentation.StringNets.markedDualGraph`: the dual graph.

## Main results

* `BordismPresentation.StringNets.isMarkedCentred_markedDualData`: it is straight with one vertex
  at the centre of every face.
* `BordismPresentation.StringNets.isMarkedGraph_markedDualData`: it leaves the marked points.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S}
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M) {Φ : Set F}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  (A : E → C) (Y : Φ → C) (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f))

/-- The dual graph lies in a neighbourhood of every marked point. -/
theorem markedPart_mem_nhds (f : Φ) : markedPart Δ Φ ∈ 𝓝 (markedArc Δ f 0) := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hc : IsClosed (range Δ.point \ range fun f : Φ => markedArc Δ f 0) :=
    ((finite_range Δ.point).subset sdiff_subset).isClosed
  refine mem_of_superset (hc.isOpen_compl.mem_nhds fun h => h.2 ⟨f, rfl⟩) fun x hx => ?_
  by_cases h : x ∈ range Δ.point
  · exact .inr (not_not.1 fun hn => hx ⟨h, hn⟩)
  · exact .inl h

variable (hΦ : Function.Injective fun f : Φ => M.vert (base.1 f))

include hΦ in
/-- **The discs at the vertices of the dual graph.** -/
theorem exists_isStar_markedDualData (i : Fin (markedDualData Δ o A Y ψ).numVertices) :
    ∃ h : ℂ → S, IsEmbeddedDisc σ (markedPart Δ Φ) h ∧
      (markedDualData Δ o A Y ψ).IsStar h unitSquare i squareCentre
        ((List.range ((markedDualData Δ o A Y ψ).halfEdges i).length).map
          (bottomPoint ((markedDualData Δ o A Y ψ).halfEdges i).length)) := by
  obtain ⟨f | f, rfl⟩ := (markedVertexNumber M Φ).surjective i
  · have hη : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 4) := by constructor <;> norm_num
    have hL := isRimList_faceLegs (o := o) (A := A) (Y := Y) (base := base) hη f
    exact exists_isStar_disc ((isEmbeddedDisc_faceDisc Δ hη f).mono subset_union_left)
      isPiece_unitSquare (isStar_markedDualData ψ hη f)
      (List.pairwise_map.2 (hL.imp fun h e => (e ▸ h).asymm (e ▸ h)))
      (List.triplewise_map.2 hL.isCcwList)
  · refine exists_isStar_end (e := markedEdgeNumber M Φ (.inr f))
      (markedDualData_vertex_injective Δ o A Y ψ hΦ) (markedDualData_isPLPath Δ o A Y ψ) ?_ ?_
      (fun j t ht h => ?_) ?_
    · simp [markedDualData, markedHalfEdges]
    · rw [markedDualData_edge, markedDualData_vertex, Sum.elim_inr, Sum.elim_inr]
    · obtain ⟨x, rfl⟩ := (markedEdgeNumber M Φ).surjective j
      rw [markedDualData_edge, markedDualData_vertex, Sum.elim_inr] at h
      rcases x with e | g
      · exact absurd h.symm (markedArc_ne_crossPath Δ f ⟨le_rfl, one_pos⟩ _ ht)
      · rcases ht.1.eq_or_lt with rfl | h0
        · rw [Sum.elim_inr, markedArc_zero, markedArc_zero] at h
          rw [hΦ (Δ.point_injective h)]
          exact ⟨rfl, rfl⟩
        · exact absurd (eq_of_markedArc_eq Δ ⟨h0, ht.2⟩ ⟨le_rfl, zero_le_one⟩ h).2 h0.ne'
    · rw [markedDualData_vertex]
      exact markedPart_mem_nhds Δ f

/-- The dual graph of a cell decomposition with marked points. -/
noncomputable def markedDualGraph : ColouredGraph C σ (markedPart Δ Φ) where
  toGraphData := markedDualData Δ o A Y ψ
  vertex_injective := markedDualData_vertex_injective Δ o A Y ψ hΦ
  vertex_mem := markedDualData_vertex_mem Δ o A Y ψ
  isPLPath := markedDualData_isPLPath Δ o A Y ψ
  edge_zero := markedDualData_edge_zero Δ o A Y ψ
  edge_one := markedDualData_edge_one Δ o A Y ψ
  edge_injOn := markedDualData_edge_injOn Δ o A Y ψ
  edge_mem i _ ht := markedDualData_edge_mem Δ o A Y ψ i ht
  edge_disjoint i j hne _ ht _ hs := markedDualData_edge_disjoint Δ o A Y ψ i j hne ht hs
  nodup_halfEdges := markedDualData_nodup Δ o A Y ψ
  mem_halfEdges := markedDualData_mem_halfEdges Δ o A Y ψ
  star i := by
    simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
      Function.comp_def] using exists_isStar_markedDualData Δ o A Y ψ hΦ i

omit [T2Space S] in
/-- The signed colours of the half-edges at the vertex with a given number. -/
theorem markedDualData_ends (x : F ⊕ Φ) :
    (markedDualData Δ o A Y ψ).ends (markedVertexNumber M Φ x) =
      (markedHalfEdges base o Φ x).map fun a => (Sum.elim A Y a.1, a.2) := by
  simp [GraphData.ends, markedDualData, Function.comp_def]

omit [T2Space S] in
/-- The colour of the vertex with a given number. -/
theorem markedDualData_vertexColour (x : F ⊕ Φ) :
    (markedDualData Δ o A Y ψ).vertexColour (markedVertexNumber M Φ x) =
      markedVertexColour ψ x ≫ castLine (markedDualData_ends Δ o A Y ψ x).symm := by
  have key : ∀ (y : F ⊕ Φ) (_ : y = x) (L : List (C × Bool)) (h₁ : _ = L) (h₂ : _ = L),
      markedVertexColour ψ y ≫ castLine h₁ = markedVertexColour ψ x ≫ castLine h₂ := by
    rintro _ rfl L h₁ h₂
    rfl
  exact key _ ((markedVertexNumber M Φ).symm_apply_apply x) _ _ _

omit [T2Space S] in
/-- **The dual graph is straight with one vertex at the centre of every face.** -/
theorem isMarkedCentred_markedDualData {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) :
    IsMarkedCentred Δ o η A Y ψ (markedDualData Δ o A Y ψ) where
  support_eq := support_markedDualData Δ ψ
  vertex i := by
    obtain ⟨f | f, rfl⟩ := (markedVertexNumber M Φ).surjective i <;> rw [markedDualData_vertex]
    · exact .inl ⟨f, rfl⟩
    · exact .inr ⟨f, rfl⟩
  star f := by
    refine ⟨_, isStar_markedDualData ψ hη f,
      (markedDualData_ends Δ o A Y ψ _).trans (map_markedHalfEdges o A Y f), ?_⟩
    rw [markedDualData_vertexColour]
    simp [markedVertexColour, castLine]
  leg f := by
    refine ⟨markedVertexNumber M Φ (.inr f), markedEdgeNumber M Φ (.inr f),
      markedDualData_vertex .., by simp [markedDualData, markedHalfEdges], ?_, by
      simp [markedDualData], id, rfl, fun _ _ _ _ h => h, continuousOn_id,
      fun t ht => ⟨ht.1, ht.2.trans (by linarith [hη.2])⟩,
      fun t _ => congrFun (markedDualData_edge ..) t⟩
    rw [markedDualData_vertexColour]
    simp [markedVertexColour]

omit [T2Space S] in
/-- The dual graph leaves the marked points. -/
theorem isMarkedGraph_markedDualData :
    IsMarkedGraph (range Δ.point) (markedArc Δ) Y (markedDualData Δ o A Y ψ) := by
  refine isMarkedGraph_iff.2 ⟨fun f => ⟨1 / 8, by constructor <;> norm_num,
    (isMarkedCentred_markedDualData Δ o A Y ψ (by constructor <;> norm_num)).leg f⟩,
    fun x hx hs => ?_⟩
  rw [support_markedDualData] at hs
  rcases hs with h | h
  · obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 h
    exact absurd hx ((centralPlaces M).crossPath_notMem_point Δ d ht)
  · obtain ⟨f, t, ht, rfl⟩ := mem_iUnion.1 h
    rcases ht.1.eq_or_lt with rfl | h0
    · exact ⟨f, rfl⟩
    · exact absurd (.inl hx) (markedArc_notMem_skeleton Δ f ⟨h0, ht.2⟩)

end BordismPresentation.StringNets
