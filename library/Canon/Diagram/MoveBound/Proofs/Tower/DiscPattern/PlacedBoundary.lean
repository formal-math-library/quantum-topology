/-
The boundary of a placed complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage

/-!
# The boundary of a placed complex

The boundary of the polyhedron of a placed complex is the union of the polygons that are not
glued: this is read in a complex of cells in which they are subcomplexes, with the empty piece.

## Main results

* `LowDimensionalTopology.Tower.IsPlaced.facet_subset_plBoundary`.
* `LowDimensionalTopology.Tower.IsPlaced.exists_facet_of_mem_plBoundary`.
-/

open Set Module Canon Canon.TriangleSurface NormalSurfaces.Knottedness PatternedComplex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : PatternedComplex} {pos : Fin Q.size → E}

/-- Some complex has the polytopes, polygons and segments as unions of cells. -/
theorem IsPlaced.exists_cellComplex (hQ : IsPlaced Q pos)
    (hZ : IsPLManifoldSet 3 (placedSpace Q pos)) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsPlacedCut Q pos K (fun _ => 1) ∅ := by
  classical
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull
    (S := range (fun d => ({pos d, pos (Q.flip d)} : Finset E)) ∪
      range (fun d => (Finset.univ.filter fun e => Q.SameRegion d e).image pos) ∪
      range (fun d => (Finset.univ.filter fun e => Q.cellSetoid d e).image pos))
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _))
  have hseg : ∀ d, IsSignClosed L (segment ℝ (pos d) (pos (Q.flip d))) := fun d => by
    rw [← convexHull_pair, ← Finset.coe_pair]
    exact hL _ (.inl (.inl ⟨d, rfl⟩))
  have hreg : ∀ d, IsSignClosed L (Tower.facet Q pos d) := fun d => by
    simpa [Tower.facet, regionCorners] using hL _ (.inl (.inr ⟨d, rfl⟩))
  have hcel : ∀ d, IsSignClosed L (cellBody Q pos d) := fun d => by
    simpa [cellBody, cellCorners] using hL _ (.inr ⟨d, rfl⟩)
  have hU : IsSignClosed L (placedSpace Q pos) := by
    simpa [placedSpace] using
      IsSignClosed.biUnion (S := (univ : Set (Fin Q.size))) fun d _ => hcel d
  have hb : Bornology.IsBounded (placedSpace Q pos) :=
    (isCompact_iUnion fun d => isCompact_cellBody).isBounded
  have hsp := hU.space_signComplex hb
  have hcu : ∀ V, IsSignClosed L V → V ⊆ placedSpace Q pos →
      IsCellUnion (signComplex L (placedSpace Q pos)) V := fun V hV hVU =>
    ⟨by rwa [hsp], fun _ hs h => convexHull_subset_of_openFace_inter hV hs h⟩
  have hcell : ∀ d, cellBody Q pos d ⊆ placedSpace Q pos := subset_iUnion (cellBody Q pos)
  have hfac : ∀ d, Tower.facet Q pos d ⊆ placedSpace Q pos := fun d =>
    (facet_subset_cellBody (Setoid.refl' _ _)).trans (hcell d)
  refine ⟨_, hQ, by rwa [hsp], ⟨finite_faces_signComplex L _, fun _ => one_ne_zero,
    isCompact_empty, ∅, isOpen_empty, (empty_inter _).symm⟩, hsp,
    fun d => hcu _ (hcel d) (hcell d), fun d => hcu _ (hreg d) (hfac d),
    fun d => hcu _ (hseg d) ((hQ.segment_subset_facet (Equiv.Perm.SameCycle.refl _ _)).trans
      (hfac d))⟩

/-- In a polygon every face is in a triangle. -/
theorem IsPlacedCut.exists_triangle_superset {K : Geometry.SimplicialComplex ℝ E} {h : E → ℝ}
    {D : Set E} (C : IsPlacedCut Q pos K h D) {d : Fin Q.size} {s : Finset E} (hs : s ∈ K.faces)
    (hsd : (s : Set E) ⊆ Tower.facet Q pos d) :
    ∃ t ∈ K.faces, t.card = 3 ∧ (t : Set E) ⊆ Tower.facet Q pos d ∧ s ⊆ t := by
  classical
  have hle := IsPlacedCut.card_le_of_subset hs hsd
  rw [C.placed.finrank_facet] at hle
  induction hm : 3 - s.card using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    by_cases h3 : s.card = 3
    · exact ⟨s, hs, h3, hsd, Finset.Subset.refl s⟩
    -- a bigger face beside it, towards a point off its span
    obtain ⟨g, hg, y, hy, hy0⟩ := exists_affine_zero (a := (s : Set E))
      (S := Tower.facet Q pos d) (by
        rw [C.placed.finrank_facet]; have := finrank_vectorSpan_face hs; omega)
    obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds C.piece.finite hs hx
    have hx0 : g x = 0 := affine_apply_eq_zero g hg
      (convexHull_subset_affineSpan _ (openFace_subset_convexHull s hx))
    obtain ⟨l, hl, hlU⟩ : ∃ l ∈ Ioc (0 : ℝ) 1, (1 - l) • x + l • y ∈ U := by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage
        (show Continuous fun l : ℝ => (1 - l) • x + l • y by fun_prop)) 0 (by simpa using hxU)
      refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hδ) one_pos)]
      linarith [min_le_left (δ / 2) 1]
    have hpA : (1 - l) • x + l • y ∈ Tower.facet Q pos d := (convex_convexHull ℝ _).segment_subset
      (IsPlacedCut.mem_facet_of_subset hsd hx) hy
      ⟨_, _, by linarith [hl.2], hl.1.le, sub_add_cancel _ _, rfl⟩
    obtain ⟨t, ht, hst, hpt⟩ := hstar _ ⟨(C.facet d).subset hpA, hlU⟩
    have htd := (C.facet d).coe_subset ht hpt hpA
    have hne : s ≠ t := fun e => by
      have h0 := affine_apply_eq_zero g hg
        (convexHull_subset_affineSpan _ (openFace_subset_convexHull s (e.symm ▸ hpt)))
      rw [show g ((1 - l) • x + l • y) = _ from
        Convex.combo_affine_apply (f := g.toAffineMap) (by ring)] at h0
      simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul, hx0, mul_zero, zero_add,
        mul_eq_zero, hl.1.ne', false_or] at h0
      exact hy0 h0
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hst, hne⟩)
    have hle' := IsPlacedCut.card_le_of_subset ht htd
    rw [C.placed.finrank_facet] at hle'
    obtain ⟨u, hu, hu3, hud, htu⟩ := ih (3 - t.card) (by omega) ht htd hle' rfl
    exact ⟨u, hu, hu3, hud, hst.trans htu⟩

/-- **A polygon that is not glued is in the boundary.** -/
theorem IsPlaced.facet_subset_plBoundary (hQ : IsPlaced Q pos)
    (hZ : IsPLManifoldSet 3 (placedSpace Q pos)) {d : Fin Q.size} (hd : Q.kind d ≠ .glued) :
    Tower.facet Q pos d ⊆ plBoundary 3 (placedSpace Q pos) := by
  classical
  obtain ⟨K, C⟩ := hQ.exists_cellComplex hZ
  intro y hy
  rw [← C.space_eq]
  obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K ((C.facet d).subset hy)
  have hsd := (C.facet d).coe_subset hs hys hy
  obtain ⟨t, ht, ht3, htd, hst⟩ := C.exists_triangle_superset hs hsd
  exact (C.mem_boundaryTriangles_iff ht ht3).1 (C.mem_boundaryTriangles ht ht3 hd htd)
    (convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hys))

/-- **A boundary point is in a polygon that is not glued.** -/
theorem IsPlaced.exists_facet_of_mem_plBoundary (hQ : IsPlaced Q pos)
    (hZ : IsPLManifoldSet 3 (placedSpace Q pos)) {y : E}
    (hy : y ∈ plBoundary 3 (placedSpace Q pos)) :
    ∃ d, Q.kind d ≠ .glued ∧ y ∈ Tower.facet Q pos d := by
  classical
  obtain ⟨K, C⟩ := hQ.exists_cellComplex hZ
  rw [← C.space_eq] at hy
  obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy.1
  obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset C.piece.finite C.manifold hs hys hy
  obtain ⟨d, hk, hd⟩ := C.exists_facet_of_boundary hu
  exact ⟨d, hk, IsPlacedCut.mem_facet_of_subset ((Finset.coe_subset.2 hsu).trans hd) hys⟩

end LowDimensionalTopology.Tower
