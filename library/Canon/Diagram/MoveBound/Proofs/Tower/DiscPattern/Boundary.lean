/-
The crossed triangles of a cut piece in the boundary.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Cut
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CycleSide
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles

/-!
# The rim of a cut piece

A triangle of a placed complex is in the boundary exactly when it is in a polygon that is not
glued.  So the piece meets the boundary in the cells of such triangles, segments of which two meet
at each node.

## Main definitions

* `LowDimensionalTopology.Tower.IsPlacedCut.rimLinks`: the crossed triangles of the piece in the boundary.

## Main results

* `LowDimensionalTopology.Tower.IsPlacedCut.exists_facet_of_mem_rimLinks`.
* `LowDimensionalTopology.Tower.IsPlacedCut.card_rimLinks_at`: two at each node.
* `LowDimensionalTopology.Tower.IsPlacedCut.rimLinks_induction`: a connected rim is one chain.
-/

open Set Canon Canon.TriangleSurface NormalSurfaces.Knottedness

noncomputable section

namespace LowDimensionalTopology.Tower.IsPlacedCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : PatternedComplex} {pos : Fin Q.size → E} {K : Geometry.SimplicialComplex ℝ E}
  {h : E → ℝ} {D : Set E} (C : IsPlacedCut Q pos K h D) {a τ u : Finset E} {d : Fin Q.size}
  {y : E}

include C

open scoped Classical in
/-- The crossed triangles of the piece in the boundary. -/
def rimLinks : Finset (Finset E) :=
  C.piece.faces.filter fun τ =>
    τ.card = 3 ∧ convexHull ℝ (τ : Set E) ⊆ plBoundary 3 K.space

omit [FiniteDimensional ℝ E] in
/-- Membership among the rim links. -/
theorem mem_rimLinks : τ ∈ C.rimLinks ↔ τ ∈ C.piece.faces ∧ τ.card = 3 ∧
    convexHull ℝ (τ : Set E) ⊆ plBoundary 3 K.space := by
  simp [rimLinks]

open scoped Classical in
/-- A triangle in a polygon has a tetrahedron in its cell. -/
theorem cofaces_nonempty (hτ : τ ∈ K.faces) (h3 : τ.card = 3)
    (hd : (τ : Set E) ⊆ Tower.facet Q pos d) :
    (cofacesIn (cellBody Q pos d) C.piece.finite τ).card = 1 := by
  obtain ⟨f, hle, hf0⟩ := C.placed.exists_support d
  have hsub := facet_subset_cellBody (pos := pos) (Setoid.refl' Q.cellSetoid d)
  refine card_cofacesIn_eq_one C.piece.finite (C.cell d) (convex_convexHull ℝ _)
    (C.placed.finrank_cellBody d) hτ h3 (hd.trans hsub)
    (fun z hz => (hf0 z (hsub (hd hz))).2 (hd hz)) hle ?_
  by_contra! hall
  have := Submodule.finrank_mono (R := ℝ)
    (vectorSpan_mono ℝ fun z hz => (hf0 z hz).1 (hall z hz))
  rw [C.placed.finrank_cellBody, C.placed.finrank_facet] at this
  omega

open scoped Classical in
/-- A triangle in a polygon that is not glued is in one tetrahedron. -/
theorem mem_boundaryTriangles (hτ : τ ∈ K.faces) (h3 : τ.card = 3) (hk : Q.kind d ≠ .glued)
    (hd : (τ : Set E) ⊆ Tower.facet Q pos d) :
    τ ∈ boundaryTriangles (topFaces C.piece.finite 3) := by
  refine TriangleSurface.mem_boundaryTriangles.2 ⟨h3, ?_⟩
  rw [degree, ← C.cofaces_nonempty hτ h3 hd]
  congr 1
  ext t
  simp only [Finset.mem_filter, mem_topFaces, mem_cofacesIn, h3]
  refine ⟨fun ⟨⟨ht, h4⟩, hτt⟩ => ⟨ht, h4, hτt, ?_⟩, fun ⟨ht, h4, hτt, _⟩ => ⟨⟨ht, h4⟩, hτt⟩⟩
  obtain ⟨e, he⟩ := C.exists_cell ht
  rw [cellBody_congr (?_ : Q.cellSetoid d e)]
  · exact he
  rcases C.facet_or_unique hτ ((Finset.coe_subset.2 hτt).trans he) with ⟨f, hef, hf⟩ | hu
  · rcases C.sameRegion_or_glue hτ h3 hd hf with hs | ⟨hg, -⟩
    · exact Setoid.trans' _ (PatternedComplex.cellSetoid_of_sameRegion hs) (Setoid.symm' _ hef)
    · exact absurd hg hk
  · exact Setoid.symm' _ (hu d (hd.trans (facet_subset_cellBody (Setoid.refl' _ _))))

open scoped Classical in
/-- A boundary triangle is in a polygon that is not glued. -/
theorem exists_facet_of_boundary (hτ : τ ∈ boundaryTriangles (topFaces C.piece.finite 3)) :
    ∃ d, Q.kind d ≠ .glued ∧ (τ : Set E) ⊆ Tower.facet Q pos d := by
  obtain ⟨hτK, h3, -⟩ := (mem_boundaryTriangles_topFaces C.piece.finite).1 hτ
  have hdeg := (TriangleSurface.mem_boundaryTriangles.1 hτ).2
  have hle : ∀ {e : Fin Q.size} {t}, t ∈ cofacesIn (cellBody Q pos e) C.piece.finite τ →
      t ∈ (topFaces C.piece.finite 3).filter (τ ⊆ ·) := fun ht => by
    obtain ⟨htK, h4, hτt, -⟩ := mem_cofacesIn.1 ht
    exact Finset.mem_filter.2 ⟨(mem_topFaces _).2 ⟨htK, by omega⟩, hτt⟩
  obtain ⟨d, hd⟩ := C.exists_cell hτK
  rcases C.facet_or_unique hτK hd with ⟨e, -, he⟩ | hu
  · refine ⟨e, fun hk => ?_, he⟩
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (C.cofaces_nonempty hτK h3 he)
    obtain ⟨t', ht'⟩ := Finset.card_eq_one.1 (C.cofaces_nonempty (d := Q.glue e) hτK h3
      (by rwa [C.placed.facet_glue]))
    have hm := ht.symm ▸ Finset.mem_singleton_self t
    have hm' := ht'.symm ▸ Finset.mem_singleton_self t'
    have htt : t = t' := Finset.card_le_one.1 hdeg.le _ (hle hm) _ (hle hm')
    obtain ⟨htK, h4, -, hte⟩ := mem_cofacesIn.1 hm
    exact C.placed.not_cellSetoid_glue hk (C.cell_unique htK (by omega) hte
      (htt ▸ (mem_cofacesIn.1 hm').2.2.2))
  · by_cases hex : ∃ e, (τ : Set E) ⊆ Tower.facet Q pos e
    · obtain ⟨e, he⟩ := hex
      refine ⟨e, fun hk => ?_, he⟩
      exact C.placed.not_cellSetoid_glue hk (Setoid.trans' _
        (Setoid.symm' _ (hu e (he.trans (facet_subset_cellBody (Setoid.refl' _ _)))))
        (hu (Q.glue e) ((C.placed.facet_glue e ▸ he).trans
          (facet_subset_cellBody (Setoid.refl' _ _)))))
    push Not at hex
    exfalso
    obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hτK)
    have hxi : x ∈ intrinsicInterior ℝ (cellBody Q pos d) :=
      mem_intrinsicInterior_of_notMem_frontier
        (convexHull_min hd (convex_convexHull ℝ _) (openFace_subset_convexHull τ hx)) fun hf => by
          obtain ⟨e, -, hxe⟩ := mem_iUnion₂.1 (C.placed.frontier_cell d hf)
          exact hex e ((C.facet e).coe_subset hτK hx hxe)
    obtain ⟨g, hg, hne⟩ := exists_affine_zero (a := (τ : Set E)) (S := cellBody Q pos d) (by
      rw [C.placed.finrank_cellBody]; have := finrank_vectorSpan_face hτK; omega)
    have h2 := card_cofacesIn_eq_two C.piece.finite (C.cell d) (convex_convexHull ℝ _)
      (C.placed.finrank_cellBody d) hτK h3 hd hg hx hxi hne
    have := Finset.card_le_card (fun t ht => hle (e := d) ht :
      cofacesIn (cellBody Q pos d) C.piece.finite τ ⊆ (topFaces C.piece.finite 3).filter (τ ⊆ ·))
    rw [h2, show ((topFaces C.piece.finite 3).filter (τ ⊆ ·)).card = 1 from hdeg] at this
    omega

open scoped Classical in
/-- Boundary triangles are the triangles with their hulls in the boundary. -/
theorem mem_boundaryTriangles_iff (hτ : τ ∈ K.faces) (h3 : τ.card = 3) :
    τ ∈ boundaryTriangles (topFaces C.piece.finite 3) ↔
      convexHull ℝ (τ : Set E) ⊆ plBoundary 3 K.space := by
  refine ⟨convexHull_subset_plBoundary C.piece.finite C.manifold, fun hb => ?_⟩
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hτ)
  obtain ⟨u, hu, hτu⟩ := exists_boundaryTriangle_superset C.piece.finite C.manifold hτ hx
    (hb (openFace_subset_convexHull τ hx))
  rwa [Finset.eq_of_subset_of_card_le hτu
    (by rw [((mem_boundaryTriangles_topFaces C.piece.finite).1 hu).2.1, h3])]

/-- A link in a polygon that is not glued is a rim link. -/
theorem mem_rimLinks_of_facet (hτ : τ ∈ C.links (Tower.facet Q pos d)) (hk : Q.kind d ≠ .glued) :
    τ ∈ C.rimLinks := by
  classical
  obtain ⟨hP, h3, hA⟩ := C.mem_links.1 hτ
  exact C.mem_rimLinks.2 ⟨hP, h3, (C.mem_boundaryTriangles_iff (C.piece.mem_faces.1 hP).1 h3).1
    (C.mem_boundaryTriangles (C.piece.mem_faces.1 hP).1 h3 hk hA)⟩

/-- A rim link is a link of a polygon that is not glued. -/
theorem exists_facet_of_mem_rimLinks (hτ : τ ∈ C.rimLinks) :
    ∃ d, Q.kind d ≠ .glued ∧ τ ∈ C.links (Tower.facet Q pos d) := by
  classical
  obtain ⟨hP, h3, hb⟩ := C.mem_rimLinks.1 hτ
  obtain ⟨d, hk, hd⟩ := C.exists_facet_of_boundary
    ((C.mem_boundaryTriangles_iff (C.piece.mem_faces.1 hP).1 h3).2 hb)
  exact ⟨d, hk, C.mem_links.2 ⟨hP, h3, hd⟩⟩

open scoped Classical in
/-- **A node of a rim link is in two rim links.** -/
theorem card_rimLinks_at (hτ : τ ∈ C.rimLinks) (haτ : a ⊆ τ) (ha₂ : a.card = 2)
    (hac : IsCrossed h a) : (C.rimLinks.filter (a ⊆ ·)).card = 2 := by
  obtain ⟨hP, h3, hb⟩ := C.mem_rimLinks.1 hτ
  have haP := C.piece.mem_faces_of_subset hP haτ hac
  have haK := (C.piece.mem_faces.1 haP).1
  have hQ := isThreeManifoldComplex_topFaces C.piece.finite C.manifold
  obtain ⟨h1, h2⟩ := isSurface_boundaryTriangles hQ (hasVertexLinks_topFaces C.piece.finite
    C.manifold)
  have he : a ∈ edges (boundaryTriangles (topFaces C.piece.finite 3)) := mem_edges.2
    ⟨ha₂, τ, (C.mem_boundaryTriangles_iff (C.piece.mem_faces.1 hP).1 h3).2 hb, haτ⟩
  rw [← degree_eq_two_of_closed h1 h2 he, degree]
  congr 1
  ext u
  simp only [Finset.mem_filter, C.mem_rimLinks]
  refine ⟨fun ⟨⟨huP, hu3, hub⟩, hau⟩ =>
    ⟨(C.mem_boundaryTriangles_iff (C.piece.mem_faces.1 huP).1 hu3).2 hub, hau⟩,
    fun ⟨hu, hau⟩ => ?_⟩
  obtain ⟨huK, hu3, -⟩ := (mem_boundaryTriangles_topFaces C.piece.finite).1 hu
  exact ⟨⟨(C.piece.mem_faces_iff_of_subset haK hac huK hau).1 haP, hu3,
    (C.mem_boundaryTriangles_iff huK hu3).1 hu⟩, hau⟩

/-- The piece meets the boundary in the cells of the rim links. -/
theorem inter_plBoundary_eq :
    D ∩ plBoundary 3 K.space = ⋃ τ ∈ C.rimLinks, zeroCell K h τ := by
  classical
  refine subset_antisymm ?_ ?_
  · rintro y ⟨hyD, hyb⟩
    obtain ⟨s, hs, hys⟩ := C.piece.exists_mem_faces hyD
    obtain ⟨hsK, hsc, -⟩ := C.piece.mem_faces.1 hs
    obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset C.piece.finite C.manifold hsK hys hyb
    obtain ⟨huK, hu3, -⟩ := (mem_boundaryTriangles_topFaces C.piece.finite).1 hu
    exact mem_biUnion (x := u) (C.mem_rimLinks.2
      ⟨(C.piece.mem_faces_iff_of_subset hsK hsc huK hsu).1 hs, hu3,
        (C.mem_boundaryTriangles_iff huK hu3).1 hu⟩)
      ⟨convexHull_mono (Finset.coe_subset.2 hsu) (openFace_subset_convexHull s hys),
        (C.piece.mem_space hyD).2⟩
  · intro y hy
    obtain ⟨τ, hτ, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨hP, -, hb⟩ := C.mem_rimLinks.1 hτ
    exact ⟨(C.piece.mem_faces.1 hP).2.2 hy, hb hy.1⟩

/-- Two rim links meet at a common node. -/
theorem eq_or_exists_node (hτ : τ ∈ C.rimLinks) (hu : u ∈ C.rimLinks) (hy : y ∈ zeroCell K h τ)
    (hy' : y ∈ zeroCell K h u) :
    τ = u ∨ ∃ a ∈ C.piece.faces, a.card = 2 ∧ a ⊆ τ ∧ a ⊆ u ∧ y = zeroPoint K h a := by
  obtain ⟨hτP, hτ3, -⟩ := C.mem_rimLinks.1 hτ
  obtain ⟨huP, hu3, -⟩ := C.mem_rimLinks.1 hu
  obtain ⟨hτK, -, hτD⟩ := C.piece.mem_faces.1 hτP
  obtain ⟨s, hs, hys⟩ := C.piece.exists_mem_faces (hτD hy)
  obtain ⟨hsK, hsc, -⟩ := C.piece.mem_faces.1 hs
  have h1 := face_subset_of_mem hsK hτK hys hy.1
  have h2 := face_subset_of_mem hsK (C.piece.mem_faces.1 huP).1 hys hy'.1
  have := hsc.two_le_card
  by_cases h3 : s.card = 3
  · exact .inl ((Finset.eq_of_subset_of_card_le h1 (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le h2 (by omega)))
  · have hs2 : s.card = 2 := by have := Finset.card_le_card h1; omega
    exact .inr ⟨s, hs, hs2, h1, h2, eq_of_mem_zeroCell hsK hs2 hsc
      ⟨openFace_subset_convexHull s hys, (C.piece.mem_space (hτD hy)).2⟩ (C.zeroPoint_spec hs).2.1⟩

open scoped Classical in
/-- **A connected rim is one chain of links.** -/
theorem rimLinks_induction (hconn : IsPreconnected (D ∩ plBoundary 3 K.space))
    {P : Finset E → Prop} (hstep : ∀ τ ∈ C.rimLinks, ∀ u ∈ C.rimLinks, ∀ a ∈ C.piece.faces,
      a.card = 2 → a ⊆ τ → a ⊆ u → P τ → P u)
    {τ₀ : Finset E} (hτ₀ : τ₀ ∈ C.rimLinks) (h0 : P τ₀) : ∀ τ ∈ C.rimLinks, P τ := by
  intro τ hτ
  by_contra hτP
  let U : Set E := ⋃ u ∈ C.rimLinks.filter P, zeroCell K h u
  let V : Set E := ⋃ u ∈ C.rimLinks.filter fun u => ¬ P u, zeroCell K h u
  have hcl : ∀ S : Finset (Finset E), S ⊆ C.rimLinks → IsClosed (⋃ u ∈ S, zeroCell K h u) :=
    fun S hS => S.finite_toSet.isClosed_biUnion fun u hu => isClosed_zeroCell C.piece.finite
      (C.piece.mem_faces.1 (C.mem_rimLinks.1 (hS hu)).1).1
  have hne : ∀ {u}, u ∈ C.rimLinks → (zeroCell K h u).Nonempty := fun hu =>
    ⟨_, (C.zeroPoint_spec (C.mem_rimLinks.1 hu).1).2.1⟩
  obtain ⟨y, hy, hyU, hyV⟩ := isPreconnected_closed_iff.1 hconn U V
    (hcl _ (Finset.filter_subset _ _)) (hcl _ (Finset.filter_subset _ _))
    (fun y hy => by
      rw [C.inter_plBoundary_eq] at hy
      obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hy
      by_cases hP : P u
      · exact .inl (mem_biUnion (x := u) (Finset.mem_filter.2 ⟨hu, hP⟩) hyu)
      · exact .inr (mem_biUnion (x := u) (Finset.mem_filter.2 ⟨hu, hP⟩) hyu))
    (by
      obtain ⟨y, hy⟩ := hne hτ₀
      exact ⟨y, C.inter_plBoundary_eq.symm ▸ mem_biUnion (x := τ₀) hτ₀ hy,
        mem_biUnion (x := τ₀) (Finset.mem_filter.2 ⟨hτ₀, h0⟩) hy⟩)
    (by
      obtain ⟨y, hy⟩ := hne hτ
      exact ⟨y, C.inter_plBoundary_eq.symm ▸ mem_biUnion (x := τ) hτ hy,
        mem_biUnion (x := τ) (Finset.mem_filter.2 ⟨hτ, hτP⟩) hy⟩)
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hyU
  obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hyV
  obtain ⟨hv, hPv⟩ := Finset.mem_filter.1 hv
  obtain ⟨hw, hPw⟩ := Finset.mem_filter.1 hw
  rcases C.eq_or_exists_node hv hw hyv hyw with rfl | ⟨a, ha, ha2, hav, haw, -⟩
  · exact hPw hPv
  · exact hPw (hstep v hv w hw a ha ha2 hav haw hPv)

/-- The cell of a triangle is the segment between the zeros on its crossed edges. -/
theorem zeroCell_subset_segment {b : Finset E} (hτ : τ ∈ C.piece.faces) (h3 : τ.card = 3)
    (ha : a ∈ C.piece.faces) (hb : b ∈ C.piece.faces) (ha₂ : a.card = 2) (hb₂ : b.card = 2)
    (haτ : a ⊆ τ) (hbτ : b ⊆ τ) (hab : a ≠ b) :
    zeroCell K h τ ⊆ segment ℝ (zeroPoint K h a) (zeroPoint K h b) := by
  classical
  obtain ⟨hτK, -, -⟩ := C.piece.mem_faces.1 hτ
  obtain ⟨haK, hac, -⟩ := C.piece.mem_faces.1 ha
  obtain ⟨hbK, hbc, -⟩ := C.piece.mem_faces.1 hb
  obtain ⟨w, hwa, hwb⟩ : ∃ w, w ∈ a ∧ w ∈ b := by
    by_contra! hdisj
    have := Finset.card_le_card (Finset.union_subset haτ hbτ)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 hdisj)] at this
    omega
  have hother : ∀ c : Finset E, c.card = 2 → IsCrossed h c → w ∈ c →
      ∃ v, v ≠ w ∧ c = {w, v} ∧ h w * h v < 0 := fun c hc hcc hwc => by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (c.erase w).card = 1 by
      rw [Finset.card_erase_of_mem hwc, hc])
    have hvc : v ≠ w ∧ v ∈ c := Finset.mem_erase.1 (hv ▸ Finset.mem_singleton_self v)
    obtain rfl : c = {w, v} := by rw [← Finset.insert_erase hwc, hv]
    obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hcc
    refine ⟨v, hvc.1, rfl, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      nlinarith [mul_neg_of_pos_of_neg hp' hq']
  obtain ⟨v₁, h1w, rfl, hs1⟩ := hother a ha₂ hac hwa
  obtain ⟨v₂, h2w, rfl, hs2⟩ := hother b hb₂ hbc hwb
  have h12 : v₁ ≠ v₂ := fun e => hab (by rw [e])
  have hτe : τ = {w, v₁, v₂} := (Finset.eq_of_subset_of_card_le
    (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨haτ (by simp), haτ (by simp), hbτ (by simp)⟩)
    (by rw [h3]; simp [h1w.symm, h2w.symm, h12])).symm
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hτK) h
  have hgv : g w = h w ∧ g v₁ = h v₁ ∧ g v₂ = h v₂ :=
    ⟨hg _ (by simp [hτe]), hg _ (by simp [hτe]), hg _ (by simp [hτe])⟩
  -- the zero on an edge from the shared corner
  have hpt : ∀ v : E, ({w, v} : Finset E) ⊆ τ → ({w, v} : Finset E) ∈ C.piece.faces →
      v ≠ w → g v = h v → h w * h v < 0 →
      zeroPoint K h {w, v} = (h w / (h w - h v)) • v + (-h v / (h w - h v)) • w := by
    intro v hvτ hvP hvw hgv' hs
    obtain ⟨hvK, hvc, -⟩ := C.piece.mem_faces.1 hvP
    have hd : h w - h v ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e] at hs
      nlinarith [mul_self_nonneg (h v)]
    obtain ⟨hc₁, hc₂⟩ : 0 ≤ h w / (h w - h v) ∧ 0 ≤ -h v / (h w - h v) := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hs.ne) with hw | hw
      · exact ⟨div_nonneg_of_nonpos hw.le (by nlinarith),
          div_nonneg_of_nonpos (by nlinarith) (by nlinarith)⟩
      · exact ⟨div_nonneg hw.le (by nlinarith), div_nonneg (by nlinarith) (by nlinarith)⟩
    have hsum : h w / (h w - h v) + -h v / (h w - h v) = 1 := by
      field_simp
      ring
    have hmem : (h w / (h w - h v)) • v + (-h v / (h w - h v)) • w ∈
        convexHull ℝ (({w, v} : Finset E) : Set E) := by
      rw [Finset.coe_pair, convexHull_pair, segment_symm]
      exact ⟨_, _, hc₁, hc₂, hsum, rfl⟩
    refine eq_of_mem_zeroCell hvK (Finset.card_pair hvw.symm) hvc (C.zeroPoint_spec hvP).2.1
      ⟨hmem, ?_⟩
    rw [mem_ofPred_eq,
      vertexMap_eq_affine hτK (convexHull_mono (Finset.coe_subset.2 hvτ) hmem) hg,
      show g ((h w / (h w - h v)) • v + (-h v / (h w - h v)) • w) = _ from
        Convex.combo_affine_apply (f := g.toAffineMap) hsum]
    simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul, hgv', hgv.1]
    field_simp
    ring
  rintro y ⟨hy, hy0⟩
  rw [mem_ofPred_eq, vertexMap_eq_affine hτK hy hg] at hy0
  obtain ⟨c, hc, hc1, hcy⟩ := Finset.mem_convexHull'.1 hy
  rw [← hcy, affine_sum_smul g hc1] at hy0
  rw [hτe, Finset.sum_insert (by simp [h1w.symm, h2w.symm]), Finset.sum_pair h12] at hy0 hc1 hcy
  simp only [smul_eq_mul, hgv.1, hgv.2.1, hgv.2.2] at hy0
  have hw0 : h w ≠ 0 := left_ne_zero_of_mul hs1.ne
  rw [hpt v₁ haτ ha h1w hgv.2.1 hs1, hpt v₂ hbτ hb h2w hgv.2.2 hs2]
  refine ⟨c v₁ * ((h w - h v₁) / h w), c v₂ * ((h w - h v₂) / h w), ?_, ?_, ?_, ?_⟩
  · refine mul_nonneg (hc v₁ (by simp [hτe])) ?_
    rw [div_nonneg_iff]
    rcases lt_or_gt_of_ne hw0 with hw | hw
    · exact .inr ⟨by nlinarith, hw.le⟩
    · exact .inl ⟨by nlinarith, hw.le⟩
  · refine mul_nonneg (hc v₂ (by simp [hτe])) ?_
    rw [div_nonneg_iff]
    rcases lt_or_gt_of_ne hw0 with hw | hw
    · exact .inr ⟨by nlinarith, hw.le⟩
    · exact .inl ⟨by nlinarith, hw.le⟩
  · field_simp
    linear_combination h w * hc1 - hy0
  · have h1 : h w - h v₁ ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e] at hs1
      nlinarith [mul_self_nonneg (h v₁)]
    have h2 : h w - h v₂ ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e] at hs2
      nlinarith [mul_self_nonneg (h v₂)]
    have hcw : c w = -(c v₁ * h v₁ + c v₂ * h v₂) / h w := by
      rw [eq_div_iff hw0]
      linear_combination hy0
    rw [← hcy, hcw]
    simp only [smul_add, smul_smul]
    match_scalars <;> field_simp <;> ring

end LowDimensionalTopology.Tower.IsPlacedCut
