import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualStar
import Canon.Lemmas.BordismPresentation.StringNet.Marked.DualData

/-!
# The laws of the dual graph with marked points

The vertices and edges of the dual graph of a cell decomposition with marked faces meet as those of
a coloured graph do, if the marked points are distinct.  The discs at the vertices are left out.

## Main definitions

* `BordismPresentation.StringNets.markedPart`: the part of the surface in which the graph lies.

## Main results

* `BordismPresentation.StringNets.markedDualData_edge_disjoint`: two edges do not meet.
* `BordismPresentation.StringNets.markedDualData_mem_halfEdges`: the half-edges at a vertex.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base) {Φ : Set F}

variable (Φ) in
/-- The surface without the vertices of the decomposition that are not marked points. -/
def markedPart : Set S :=
  (range Δ.point)ᶜ ∪ range fun f : Φ => markedArc Δ f 0

/-- After its start the edge from a marked point is in the open polygon. -/
theorem markedArc_mem_cell (f : Φ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    markedArc Δ f t ∈ Δ.cell f '' openUnitSquare :=
  mem_image_of_mem _ (smul_squareCentre_mem ⟨ht.1, by linarith [ht.2]⟩)

/-- After its start the edge from a marked point is off the skeleton. -/
theorem markedArc_notMem_skeleton (f : Φ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    markedArc Δ f t ∉ Δ.skeleton := by
  obtain ⟨z, hz, e⟩ := markedArc_mem_cell Δ f ht
  exact e ▸ Δ.cell_notMem f z hz

/-- The edges from the marked points meet at their starts only. -/
theorem eq_of_markedArc_eq {f g : Φ} {t s : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : markedArc Δ f t = markedArc Δ g s) : f = g ∧ t = s := by
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [markedArc_zero] at h
    exact absurd (.inl ⟨_, h.symm⟩) (markedArc_notMem_skeleton Δ f ht)
  have h1 := smul_squareCentre_mem (s := t) ⟨ht.1, by linarith [ht.2]⟩
  have h2 := smul_squareCentre_mem (s := s) ⟨h0, by linarith [hs.2]⟩
  obtain rfl : f = g := Subtype.ext (by_contra fun hne => Δ.cell_disjoint _ _ hne _ h1 _ h2 h)
  have := congrArg Complex.re (Δ.cell_injOn _ h1 h2 h)
  exact ⟨rfl, by simpa using this⟩

/-- The paths across the edges avoid the vertices of the decomposition. -/
theorem DualPlaces.crossPath_notMem_point (P : DualPlaces M) (d : D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : P.crossPath Δ d t ∉ range Δ.point := by
  rw [DualPlaces.crossPath]
  split_ifs with h
  · exact P.halfPath_notMem_point Δ d ⟨by linarith [ht.1], by linarith⟩
  · exact P.halfPath_notMem_point Δ _ ⟨by linarith [ht.2], by linarith⟩

/-- The edges from the marked points miss the paths across the edges up to the centres. -/
theorem markedArc_ne_crossPath (f : Φ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (d : D) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : markedArc Δ f t ≠ (centralPlaces M).crossPath Δ d s := by
  intro h
  rcases ht.1.eq_or_lt with rfl | h0
  · exact (centralPlaces M).crossPath_notMem_point Δ d hs
      ⟨_, (markedArc_zero Δ f).symm.trans h⟩
  have h1 := smul_squareCentre_mem (s := t) ⟨h0, by linarith [ht.2]⟩
  obtain ⟨x, hx, r, hr, e⟩ := (centralPlaces M).exists_of_mem_cell Δ hs h1 h
  -- the corner would be the crossing point of a side
  set p := (centralPlaces M).sidePoint base x with hp
  have e' : (1 - t) • (rim 0 - squareCentre) = r • (p - squareCentre) := by
    have h0 : rim 0 = 0 := by simp [rim, Complex.ext_iff]
    change t • squareCentre = squareCentre + r • (p - squareCentre) at e
    rw [h0, ← sub_eq_of_eq_add' e]
    module
  have hr0 : r ≠ 0 := by
    rintro rfl
    have := congrArg Complex.re e'
    simp [rim] at this
    linarith [ht.2]
  have hx := (centralPlaces M).sideTime_mem (base := base) x
  have h2 := rim_injOn ⟨le_rfl, one_pos⟩ hx (eq_of_sameRay isPiece_unitSquare.convex
    squareCentre_mem_interior (rim_mem_frontier ⟨le_rfl, zero_le_one⟩)
    (rim_mem_frontier (Ico_subset_Icc_self hx))
    (.inr (.inr ⟨_, _, sub_pos.2 ht.2, lt_of_le_of_ne hr hr0.symm, e'⟩)))
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 (M.face x))).length := by
    exact_mod_cast length_walk_pos (base := base) (M.face x)
  refine absurd h2 (div_pos ?_ hn).ne
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ((centralPlaces M).time_mem x).1

/-- The edges from the marked points are piecewise linear. -/
theorem isPLPath_markedArc (f : Φ) : IsPLPath (markedArc Δ f) := by
  refine isPLMap_congr (isPLMap_comp_affine (Δ.isPLMap_cell f)
    (AffineMap.lineMap 0 squareCentre) fun t ht => ?_) fun t _ => by
      simp [markedArc, AffineMap.lineMap_apply_module]
  rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [ht.1, ht.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  (o : _root_.StringNet.Orientation M) (A : E → C) (Y : Φ → C)
  (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f))

/-- The vertex with a given number. -/
theorem markedDualData_vertex (x : F ⊕ Φ) :
    (markedDualData Δ o A Y ψ).vertex (markedVertexNumber M Φ x) =
      Sum.elim (fun f => Δ.cell f squareCentre) (fun f => markedArc Δ f 0) x := by
  simp [markedDualData]

/-- The edge with a given number. -/
theorem markedDualData_edge (x : E ⊕ Φ) :
    (markedDualData Δ o A Y ψ).edge (markedEdgeNumber M Φ x) =
      Sum.elim (fun e => (centralPlaces M).crossPath Δ (positiveDart o e)) (markedArc Δ) x := by
  simp [markedDualData]

/-- The centres and the marked points are distinct. -/
theorem markedDualData_vertex_injective (hΦ : Function.Injective fun f : Φ => M.vert (base.1 f)) :
    Function.Injective (markedDualData Δ o A Y ψ).vertex := by
  have hc : squareCentre ∈ openUnitSquare := interior_unitSquare ▸ squareCentre_mem_interior
  intro i j h
  obtain ⟨x, rfl⟩ := (markedVertexNumber M Φ).surjective i
  obtain ⟨y, rfl⟩ := (markedVertexNumber M Φ).surjective j
  rw [markedDualData_vertex, markedDualData_vertex] at h
  rcases x with f | f <;> rcases y with g | g <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · congr 2
    by_contra hne
    exact Δ.cell_disjoint _ _ hne _ hc _ hc h
  · rw [markedArc_zero] at h
    exact absurd (.inl ⟨_, h.symm⟩) (Δ.cell_notMem f _ hc)
  · rw [markedArc_zero] at h
    exact absurd (.inl ⟨_, h⟩) (Δ.cell_notMem g _ hc)
  · rw [markedArc_zero, markedArc_zero] at h
    rw [hΦ (Δ.point_injective h)]

/-- The centres and the marked points lie in the part of the graph. -/
theorem markedDualData_vertex_mem (i : Fin (markedDualData Δ o A Y ψ).numVertices) :
    (markedDualData Δ o A Y ψ).vertex i ∈ markedPart Δ Φ := by
  obtain ⟨f | f, rfl⟩ := (markedVertexNumber M Φ).surjective i <;> rw [markedDualData_vertex]
  · exact .inl fun h => Δ.cell_notMem f _
      (interior_unitSquare ▸ squareCentre_mem_interior) (.inl h)
  · exact .inr ⟨f, rfl⟩

/-- The edges are piecewise linear. -/
theorem markedDualData_isPLPath (i : Fin (markedDualData Δ o A Y ψ).numEdges) :
    IsPLPath ((markedDualData Δ o A Y ψ).edge i) := by
  obtain ⟨e | f, rfl⟩ := (markedEdgeNumber M Φ).surjective i <;> rw [markedDualData_edge]
  · exact (centralPlaces M).isPLPath_crossPath Δ _
  · exact isPLPath_markedArc Δ f

/-- An edge starts at its source. -/
theorem markedDualData_edge_zero (i : Fin (markedDualData Δ o A Y ψ).numEdges) :
    (markedDualData Δ o A Y ψ).edge i 0 =
      (markedDualData Δ o A Y ψ).vertex ((markedDualData Δ o A Y ψ).source i) := by
  obtain ⟨x, rfl⟩ := (markedEdgeNumber M Φ).surjective i
  simp only [markedDualData, Equiv.symm_apply_apply]
  rcases x with e | f
  · have h := (centralPlaces M).edge_zero Δ o A (fun _ => 0) (edgeNumber M e)
    simp only [DualPlaces.dualData, Equiv.symm_apply_apply] at h
    exact h
  · rfl

/-- An edge ends at its target. -/
theorem markedDualData_edge_one (i : Fin (markedDualData Δ o A Y ψ).numEdges) :
    (markedDualData Δ o A Y ψ).edge i 1 =
      (markedDualData Δ o A Y ψ).vertex ((markedDualData Δ o A Y ψ).target i) := by
  obtain ⟨x, rfl⟩ := (markedEdgeNumber M Φ).surjective i
  simp only [markedDualData, Equiv.symm_apply_apply]
  rcases x with e | f
  · have h := (centralPlaces M).edge_one Δ o A (fun _ => 0) (edgeNumber M e)
    simp only [DualPlaces.dualData, Equiv.symm_apply_apply] at h
    exact h
  · simp [markedArc]

/-- An edge does not meet itself. -/
theorem markedDualData_edge_injOn (i : Fin (markedDualData Δ o A Y ψ).numEdges) :
    InjOn ((markedDualData Δ o A Y ψ).edge i) (Ioo 0 1) := by
  obtain ⟨e | f, rfl⟩ := (markedEdgeNumber M Φ).surjective i <;> rw [markedDualData_edge]
  · have h := (centralPlaces M).edge_injOn Δ o A (fun _ => 0) (edgeNumber M e)
    simpa [DualPlaces.dualData] using h
  · exact fun t ht s hs h => (eq_of_markedArc_eq Δ (Ioo_subset_Ioc_self ht)
      (Ioo_subset_Icc_self hs) h).2

/-- An edge avoids the vertices. -/
theorem markedDualData_edge_mem (i : Fin (markedDualData Δ o A Y ψ).numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (markedDualData Δ o A Y ψ).edge i t ∈
      markedPart Δ Φ \ range (markedDualData Δ o A Y ψ).vertex := by
  obtain ⟨x, rfl⟩ := (markedEdgeNumber M Φ).surjective i
  rw [markedDualData_edge]
  have hp : Sum.elim (fun e => (centralPlaces M).crossPath Δ (positiveDart o e)) (markedArc Δ) x t ∉
      range Δ.point := by
    rcases x with e | f
    · exact (centralPlaces M).crossPath_notMem_point Δ _ (Ioo_subset_Icc_self ht)
    · exact fun h => markedArc_notMem_skeleton Δ f (Ioo_subset_Ioc_self ht) (.inl h)
  refine ⟨.inl hp, ?_⟩
  rintro ⟨j, hj⟩
  obtain ⟨g | g, rfl⟩ := (markedVertexNumber M Φ).surjective j <;> rw [markedDualData_vertex] at hj
  · rcases x with e | f
    · have h := ((centralPlaces M).edge_mem Δ o A (fun _ => 0) (edgeNumber M e) ht).2
      simp only [DualPlaces.dualData, Equiv.symm_apply_apply] at h
      exact h ⟨faceNumber M g, (congrArg (fun g => Δ.cell g squareCentre)
        ((faceNumber M).symm_apply_apply g)).trans hj⟩
    · have hc : squareCentre ∈ openUnitSquare := interior_unitSquare ▸ squareCentre_mem_interior
      have ht' := smul_squareCentre_mem (s := t) ⟨ht.1, by linarith [ht.2]⟩
      obtain rfl : g = f := by_contra fun hne => Δ.cell_disjoint _ _ hne _ hc _ ht' hj
      have := congrArg Complex.re (Δ.cell_injOn _ hc ht' hj)
      simp at this
      linarith [ht.2]
  · exact hp ⟨_, (markedArc_zero Δ g).symm.trans hj⟩

/-- Two edges do not meet. -/
theorem markedDualData_edge_disjoint (i j : Fin (markedDualData Δ o A Y ψ).numEdges) (hne : i ≠ j)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (markedDualData Δ o A Y ψ).edge i t ≠ (markedDualData Δ o A Y ψ).edge j s := by
  obtain ⟨x, rfl⟩ := (markedEdgeNumber M Φ).surjective i
  obtain ⟨y, rfl⟩ := (markedEdgeNumber M Φ).surjective j
  rw [markedDualData_edge, markedDualData_edge]
  rcases x with e | f <;> rcases y with e' | g
  · have h := (centralPlaces M).edge_disjoint Δ o A (fun _ => 0) (edgeNumber M e)
      (edgeNumber M e') (fun h => hne (by rw [(edgeNumber M).injective h])) ht hs
    simpa [DualPlaces.dualData] using h
  · exact (markedArc_ne_crossPath Δ g (Ioo_subset_Ico_self hs) _ (Ioo_subset_Icc_self ht)).symm
  · exact markedArc_ne_crossPath Δ f (Ioo_subset_Ico_self ht) _ (Ioo_subset_Icc_self hs)
  · exact fun h => hne (by rw [(eq_of_markedArc_eq Δ (Ioo_subset_Ioc_self ht)
      (Ioo_subset_Icc_self hs) h).1])

/-- No half-edge is listed twice. -/
theorem markedDualData_nodup (i : Fin (markedDualData Δ o A Y ψ).numVertices) :
    ((markedDualData Δ o A Y ψ).halfEdges i).Nodup := by
  obtain ⟨x, rfl⟩ := (markedVertexNumber M Φ).surjective i
  simp only [markedDualData, Equiv.symm_apply_apply]
  refine List.Nodup.map (fun a b h => ?_) ?_
  · simpa [Prod.ext_iff] using h
  rcases x with f | f
  · refine List.Nodup.append ?_ ((_root_.StringNet.nodup_walk M _).map fun d d' h => ?_) ?_
    · split_ifs <;> simp
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact dart_eq_of_edge_eq o h.1 h.2
    · split_ifs <;> simp
  · simp [markedHalfEdges]

/-- The half-edges at a vertex are the starts and ends of edges there. -/
theorem markedDualData_mem_halfEdges (i : Fin (markedDualData Δ o A Y ψ).numVertices)
    (a : Fin (markedDualData Δ o A Y ψ).numEdges × Bool) :
    a ∈ (markedDualData Δ o A Y ψ).halfEdges i ↔ cond a.2
      ((markedDualData Δ o A Y ψ).source a.1 = i) ((markedDualData Δ o A Y ψ).target a.1 = i) := by
  obtain ⟨j, b⟩ := a
  obtain ⟨x, rfl⟩ := (markedVertexNumber M Φ).surjective i
  obtain ⟨y, rfl⟩ := (markedEdgeNumber M Φ).surjective j
  simp only [markedDualData, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  have hm : (markedEdgeNumber M Φ y, b) ∈ ((markedHalfEdges base o Φ x).map fun a =>
      (markedEdgeNumber M Φ a.1, a.2)) ↔ (y, b) ∈ markedHalfEdges base o Φ x := by
    simp
  refine hm.trans ?_
  rcases x with f | f <;> rcases y with e | g
  · have h := (centralPlaces M).mem_halfEdges Δ o A (fun _ => 0) (faceNumber M f)
      (edgeNumber M e, b)
    simp only [DualPlaces.dualData, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at h
    have h' : (Sum.inl e, b) ∈ markedHalfEdges base o Φ (.inl f) ↔
        (edgeNumber M e, b) ∈ (_root_.StringNet.walk M (base.1 f)).map (dualHalfEdge o) := by
      by_cases hf : f ∈ Φ <;> simp [markedHalfEdges, hf, dualHalfEdge]
    refine h'.trans (h.trans ?_)
    simp
  · by_cases hf : f ∈ Φ <;> cases b <;> simp [markedHalfEdges, hf]
    · exact Subtype.ext_iff
    · exact fun h => hf (h ▸ g.2)
  · cases b <;> simp [markedHalfEdges]
  · cases b <;> simp [markedHalfEdges]

end BordismPresentation.StringNets
