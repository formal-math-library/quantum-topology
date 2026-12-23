import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.FrontierDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles

/-!
# The tetrahedra of a subdivided cone over a surface

A subdivision of a cone over a closed connected surface consists of tetrahedra.  Off the vertex it
is a manifold, so a triangle lies in at most two tetrahedra and the tetrahedra at an edge are
joined through its triangles.  Its boundary triangles lie in the base, so the level of a signed
subdivision is a closed surface.

* `Canon.Ends.IsConeOnSurface.degree_le`, `star_connected`, `exists_topFace`: the tetrahedra.
* `Canon.Ends.IsConeOnSurface.subset_baseSet_of_degree_eq_one`: boundary triangles lie in the base.
* `Canon.Ends.IsSignedSubdivision.isSurface_levelSurface`, `boundary_levelSurface`: the level.
-/

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K₀ K : SimplicialComplex ℝ E} {v x w : E} {P : E → ℝ} {pos : Prop} {s t : Finset E}

/-- An open face with a single point is a vertex. -/
theorem eq_singleton_of_openFace_subset (hs : s ∈ K.faces) (h : openFace s ⊆ {v}) : s = {v} := by
  classical
  obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hs
  obtain ⟨x, u, hu, hu₁, hux⟩ := openFace_nonempty ⟨a, ha⟩
  let u' : E → ℝ := fun y ↦ (u y + if y = a then 1 else 0) / 2
  have hu₁' : ∑ y ∈ s, u' y = 1 := by
    simp [u', ← Finset.sum_div, Finset.sum_add_distrib, hu₁, ha]
  have hx : x = v := h ⟨u, hu, hu₁, hux⟩
  have hx' : (∑ y ∈ s, u' y • y) = v := h ⟨u', fun y hy ↦ by
    have := hu y hy
    simp only [u']
    split_ifs <;> linarith, hu₁', rfl⟩
  have key := weights_unique (K.indep hs) (w := u) (w' := u') (hu₁.trans hu₁'.symm)
    (hux.trans (hx.trans hx'.symm))
  have honly : ∀ b ∈ s, b = a := fun b hb ↦ by
    by_contra hba
    have := key b hb
    simp [u', hba] at this
    linarith [hu b hb]
  have hsa : s = {a} := Finset.eq_singleton_iff_unique_mem.2 ⟨ha, honly⟩
  rw [hsa, openFace_singleton] at h
  rw [hsa, h (mem_singleton a)]

/-- The vertices of a complex are vertices of each of its subdivisions. -/
theorem singleton_mem_of_isSubdivision (hsub : IsSubdivision K K₀) (hv : {v} ∈ K₀.faces) :
    {v} ∈ K.faces := by
  have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
  obtain ⟨s, hs, hvs⟩ := exists_face_mem_openFace K
    (hsub.space_eq.symm ▸ openFace_subset_space hv hvo)
  obtain ⟨t, ht, hst⟩ := hsub.exists_openFace_subset hs
  rw [face_eq_of_mem_openFace ht hv (hst hvs) hvo, openFace_singleton] at hst
  exact eq_singleton_of_openFace_subset hs hst ▸ hs

/-- A point of an open face with two or more vertices is no vertex. -/
theorem ne_of_mem_openFace (hs : s ∈ K.faces) (hv : {v} ∈ K.faces) (h : 1 < s.card)
    (hx : x ∈ openFace s) : x ≠ v := by
  rintro rfl
  have := face_eq_of_mem_openFace hs hv hx (by rw [openFace_singleton]; rfl)
  simp [this] at h

variable [FiniteDimensional ℝ E] [DecidableEq E]

namespace IsConeOnSurface

variable (hK₀ : IsConeOnSurface K₀ v)
include hK₀

omit [FiniteDimensional ℝ E] in
/-- Each face of the cone lies in a tetrahedron at the vertex. -/
theorem exists_tetrahedron (hs : s ∈ K₀.faces) :
    ∃ t ∈ K₀.faces, s ⊆ t ∧ t.card = 4 ∧ v ∈ t := by
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ baseTriangles K₀ v hK₀.finite, s.erase v ⊆ t := by
    by_cases h : (s.erase v).Nonempty
    · exact hK₀.exists_triangle _ (K₀.down_closed hs (Finset.erase_subset v s) h)
        (Finset.notMem_erase v s)
    · obtain ⟨t, ht⟩ := hK₀.isConnected.1
      exact ⟨t, ht, by simp [Finset.not_nonempty_iff_eq_empty.1 h]⟩
  classical
  simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset] at ht
  exact ⟨insert v t, hK₀.insert_mem t ht.1, fun y hy ↦ by
      by_cases h : y = v
      · simp [h]
      · exact Finset.mem_insert_of_mem (hst (Finset.mem_erase.2 ⟨h, hy⟩)),
    by rw [Finset.card_insert_of_notMem ht.2.1, ht.2.2], Finset.mem_insert_self v t⟩

omit [FiniteDimensional ℝ E] in
/-- The cone is not just its vertex near the vertex: some edge starts there. -/
theorem exists_edge (hsub : IsSubdivision K K₀) (hK : K.faces.Finite) :
    ∃ s ∈ K.faces, v ∈ s ∧ 1 < s.card := by
  classical
  have hv := singleton_mem_of_isSubdivision hsub hK₀.vertex_mem
  by_contra hno
  push Not at hno
  have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
  obtain ⟨U, hU, hvU, hstar⟩ := exists_star_nhds hK hv hvo
  obtain ⟨t, ht, hvt, htc, -⟩ := hK₀.exists_tetrahedron hK₀.vertex_mem
  obtain ⟨y, hy, hyU⟩ := exists_mem_openFace_inter
    (subset_convexHull ℝ (t : Set E) (hvt (Finset.mem_singleton_self v))) hU hvU
  obtain ⟨r, hr, hvr, hyr⟩ := hstar y ⟨hsub.space_eq.symm ▸ openFace_subset_space ht hy, hyU⟩
  have hvr' := hvr (Finset.mem_singleton_self v)
  have hr1 : r = {v} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hvr', fun b hb ↦ Finset.card_le_one.1 (hno r hr hvr') b hb v hvr'⟩
  rw [hr1, openFace_singleton] at hyr
  exact ne_of_mem_openFace ht hK₀.vertex_mem (by omega) hy hyr

omit [FiniteDimensional ℝ E] in
/-- Every point of a subdivision other than the vertex has a chart. -/
theorem exists_chart_of_ne (hsub : IsSubdivision K K₀) (hs : s ∈ K.faces) (hx : x ∈ openFace s)
    (hxv : x ≠ v) : ∃ U f, IsPLChartOn 3 K.space U f ∧ x ∈ U := by
  rw [hsub.space_eq]
  exact hK₀.exists_chart x (hsub.space_eq ▸ openFace_subset_space hs hx) hxv

omit [FiniteDimensional ℝ E] in
/-- An open face with two or more vertices has a point with a chart. -/
theorem exists_chart_openFace (hsub : IsSubdivision K K₀) (hs : s ∈ K.faces) (h : 1 < s.card) :
    ∃ x ∈ openFace s, ∃ U f, IsPLChartOn 3 K.space U f ∧ x ∈ U := by
  obtain ⟨x, hx⟩ := openFace_nonempty (Finset.card_pos.1 (zero_lt_one.trans h))
  exact ⟨x, hx, hK₀.exists_chart_of_ne hsub hs hx
    (ne_of_mem_openFace hs (singleton_mem_of_isSubdivision hsub hK₀.vertex_mem) h hx)⟩

/-- Each face of a subdivision lies in a tetrahedron. -/
theorem exists_topFace (hsub : IsSubdivision K K₀) (hK : K.faces.Finite) (hs : s ∈ K.faces) :
    ∃ t ∈ topFaces hK 3, s ⊆ t := by
  obtain ⟨r, hr, hsr, hrc⟩ : ∃ r ∈ K.faces, s ⊆ r ∧ (1 < r.card ∨ r ≠ {v}) := by
    by_cases hsv : s = {v}
    · obtain ⟨r, hr, hvr, hrc⟩ := hK₀.exists_edge hsub hK
      exact ⟨r, hr, by simpa [hsv] using hvr, .inl hrc⟩
    · exact ⟨s, hs, subset_rfl, .inr hsv⟩
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hr)
  have hv := singleton_mem_of_isSubdivision hsub hK₀.vertex_mem
  have hxv : x ≠ v := by
    rcases hrc with hrc | hrc
    · exact ne_of_mem_openFace hr hv hrc hx
    · rintro rfl
      exact hrc (face_eq_of_mem_openFace hr hv hx (by rw [openFace_singleton]; rfl))
  obtain ⟨U, f, hf, hxU⟩ := hK₀.exists_chart_of_ne hsub hr hx hxv
  obtain ⟨t, ht, hrt⟩ := exists_facet_superset hK hr
  exact ⟨t, (mem_topFaces hK).2 ⟨ht.1, card_facet hK hf hx hxU ht hrt⟩, hsr.trans hrt⟩

/-- A triangle lies in at most two tetrahedra. -/
theorem degree_le (hsub : IsSubdivision K K₀) (hK : K.faces.Finite) (hs : s.card = 3) :
    TriangleSurface.degree (topFaces hK 3) s ≤ 2 := by
  rw [TriangleSurface.degree]
  by_cases h : ((topFaces hK 3).filter (s ⊆ ·)).Nonempty
  · obtain ⟨q, hq⟩ := h
    rw [Finset.mem_filter, mem_topFaces] at hq
    have hsK : s ∈ K.faces := K.down_closed hq.1.1 hq.2 (Finset.card_pos.1 (by omega))
    obtain ⟨x, hx, U, f, hf, hxU⟩ := hK₀.exists_chart_openFace hsub hsK (by omega)
    exact (card_filter_topFaces hK hf hsK hs hx hxU).2.1
  · simp [Finset.not_nonempty_iff_eq_empty.1 h]

/-- The tetrahedra at an edge are joined through triangles at the edge. -/
theorem star_connected (hsub : IsSubdivision K K₀) (hK : K.faces.Finite) {c q q' : Finset E}
    (hc : 1 < c.card) (hq : q ∈ topFaces hK 3) (hcq : c ⊆ q) (hq' : q' ∈ topFaces hK 3)
    (hcq' : c ⊆ q') :
    Relation.ReflTransGen (TriangleSurface.TetAdj (topFaces hK 3) c) q q' := by
  rw [mem_topFaces] at hq hq'
  have hcK : c ∈ K.faces := K.down_closed hq.1 hcq (Finset.card_pos.1 (by omega))
  obtain ⟨x, hx, U, f, hf, hxU⟩ := hK₀.exists_chart_openFace hsub hcK hc
  refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) _ _
    (reflTransGen_adjAround hK hf hcK hx hxU hq.1 hcq hq.2 hq'.1 hcq' hq'.2)
  obtain ⟨⟨ha, hca, hac⟩, ⟨hb, hcb, hbc⟩, hab⟩ := hab
  exact ⟨(mem_topFaces hK).2 ⟨ha, hac⟩, (mem_topFaces hK).2 ⟨hb, hbc⟩, a ∩ b, hab,
    Finset.subset_inter hca hcb, Finset.inter_subset_left, Finset.inter_subset_right⟩

/-- The boundary of the cone away from the vertex lies in the base. -/
theorem mem_baseSet_of_mem_plBoundary (hx : x ∈ plBoundary 3 K₀.space) (hxv : x ≠ v) :
    x ∈ baseSet K₀ v := by
  classical
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K₀ hx.1
  obtain ⟨U, f, hf, hxU⟩ := hK₀.exists_chart x hx.1 hxv
  obtain ⟨t, ht, hst, htc, w, hw, hwt, huniq⟩ :=
    (mem_plBoundary_iff_exists_face hK₀.finite hf hs hxs hxU).1 hx
  by_cases hvt : v ∈ t
  swap
  · exact mem_biUnion (show t ∈ {r ∈ K₀.faces | v ∉ r} from ⟨ht, hvt⟩)
      (convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hxs))
  exfalso
  have he : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, htc]
  have hef : t.erase v ∈ K₀.faces :=
    K₀.down_closed ht (Finset.erase_subset v t) (Finset.card_pos.1 (by omega))
  obtain ⟨q, hq, heq⟩ := hK₀.exists_triangle _ hef (Finset.notMem_erase v t)
  have hq' := hq
  simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset] at hq'
  have hedge : t.erase v ∈ TriangleSurface.edges (baseTriangles K₀ v hK₀.finite) :=
    Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_powersetCard.2 ⟨heq, he⟩⟩
  have hdeg : TriangleSurface.degree (baseTriangles K₀ v hK₀.finite) (t.erase v) ≠ 1 := fun h ↦ by
    have : t.erase v ∈ TriangleSurface.boundary (baseTriangles K₀ v hK₀.finite) :=
      Finset.mem_filter.2 ⟨hedge, h⟩
    simp [hK₀.boundary_eq] at this
  refine hdeg (Finset.card_eq_one.2 ⟨insert w (t.erase v), Finset.eq_singleton_iff_unique_mem.2
    ⟨?_, fun r hr ↦ ?_⟩⟩)
  · refine Finset.mem_filter.2 ⟨?_, Finset.subset_insert _ _⟩
    simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
    have hwv : v ≠ w := fun h ↦ hw (h ▸ hvt)
    refine ⟨K₀.down_closed hwt (Finset.insert_subset_insert w (Finset.erase_subset v t))
      (Finset.insert_nonempty _ _), hwv, ?_⟩
    rw [Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_of_mem_erase h)), he]
  · obtain ⟨hrB, her⟩ := Finset.mem_filter.1 hr
    simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset] at hrB
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show (r \ t.erase v).card = 1 by
      rw [Finset.card_sdiff_of_subset her, hrB.2.2, he])
    have hyr : y ∈ r \ t.erase v := hy ▸ Finset.mem_singleton_self y
    rw [Finset.mem_sdiff] at hyr
    have hyv : y ≠ v := fun h ↦ hrB.2.1 (h ▸ hyr.1)
    have hyw : y = w := by
      refine huniq y (fun h ↦ hyr.2 (Finset.mem_erase.2 ⟨hyv, h⟩)) ?_
      refine K₀.down_closed (hK₀.insert_mem r hrB.1) (fun a ha ↦ ?_) (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem hyr.1
      · by_cases hav : a = v
        · simp [hav]
        · exact Finset.mem_insert_of_mem (her (Finset.mem_erase.2 ⟨hav, ha⟩))
    rw [← hyw, ← Finset.union_sdiff_of_subset her, hy, Finset.union_comm, ← Finset.insert_eq]

omit [FiniteDimensional ℝ E] [DecidableEq E] hK₀ in
/-- The base is closed. -/
theorem isClosed_baseSet (hfin : K₀.faces.Finite) : IsClosed (baseSet K₀ v) :=
  (hfin.sep _).isClosed_biUnion fun s _ ↦ s.finite_toSet.isClosed_convexHull ℝ

/-- A triangle in a single tetrahedron has its vertices in the base. -/
theorem subset_baseSet_of_degree_eq_one (hsub : IsSubdivision K K₀) (hK : K.faces.Finite)
    (hs : s.card = 3) (hd : TriangleSurface.degree (topFaces hK 3) s = 1) :
    (s : Set E) ⊆ baseSet K₀ v := by
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < ((topFaces hK 3).filter (s ⊆ ·)).card by
    rw [TriangleSurface.degree] at hd; omega)
  rw [Finset.mem_filter, mem_topFaces] at hq
  have hsK : s ∈ K.faces := K.down_closed hq.1.1 hq.2 (Finset.card_pos.1 (by omega))
  have hv := singleton_mem_of_isSubdivision hsub hK₀.vertex_mem
  have hsub' : openFace s ⊆ baseSet K₀ v := fun x hx ↦ by
    have hxv := ne_of_mem_openFace hsK hv (by omega) hx
    obtain ⟨U, f, hf, hxU⟩ := hK₀.exists_chart_of_ne hsub hsK hx hxv
    refine hK₀.mem_baseSet_of_mem_plBoundary ?_ hxv
    rw [← hsub.space_eq]
    exact (card_filter_topFaces hK hf hsK hs hx hxU).2.2.1 hd
  intro y hy
  by_contra hyB
  obtain ⟨z, hz, hzB⟩ := exists_mem_openFace_inter (subset_convexHull ℝ (s : Set E) hy)
    (isClosed_baseSet hK₀.finite).isOpen_compl hyB
  exact hzB (hsub' hz)

end IsConeOnSurface

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The positive vertices among the vertices of the faces. -/
theorem mem_posVertices {hK : K.faces.Finite} :
    w ∈ posVertices K P hK ↔ (∃ s ∈ K.faces, w ∈ s) ∧ 0 < P w := by
  classical
  simp [posVertices]

end Canon.Ends

namespace Canon.Ends.IsConeOnSurface

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder E] {K₀ K : SimplicialComplex ℝ E} {v : E}

/-- The frontier of any set of vertices in a subdivided cone is a surface. -/
theorem isSurface_frontier (hK₀ : IsConeOnSurface K₀ v) (hsub₀ : IsSubdivision K K₀)
    (hK : K.faces.Finite) (A : Finset E) :
    IsSurface (TriangleSurface.frontier (topFaces hK 3) A) := by
  have h4 : ∀ q ∈ topFaces hK 3, q.card = 4 := fun q hq ↦ ((mem_topFaces hK).1 hq).2
  refine ⟨fun Y hY ↦ card_of_mem_frontier hY, fun X hX ↦ ?_, fun p Y hY hpY Y' hY' hpY' ↦ ?_⟩
  · rcases (mem_edges_frontier h4).1 hX with ⟨u, hu, hm, -, rfl⟩ | ⟨q, hq, h2, rfl⟩
    · exact (degree_grid h4 hu hm).trans_le (hK₀.degree_le hsub₀ hK hu)
    · exact (degree_diagonal h4 hq h2).le
  set Q := topFaces hK 3
  obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
  obtain ⟨q', hq', hYq'⟩ := mem_frontier.1 hY'
  have hp := Finset.mem_product.1 ((mem_cells hYq).1 hpY)
  have hp' := Finset.mem_product.1 ((mem_cells hYq').1 hpY')
  simp only [Finset.mem_inter, Finset.mem_sdiff] at hp hp'
  have hne : p.1 ≠ p.2 := fun he ↦ hp.2.2 (he ▸ hp.1.2)
  -- two cells of one tetrahedron at the crossed edge
  have one : ∀ r ∈ Q, ∀ Z ∈ cells A r, ∀ Z' ∈ cells A r, p ∈ Z → p ∈ Z' →
      Relation.ReflTransGen (Adj (frontier Q A) (p ∈ ·)) Z Z' := by
    intro r hr Z hZ Z' hZ' hpZ hpZ'
    refine reflTransGen_adj_cells h4 hr hZ hZ' fun hZZ ↦ Finset.mem_filter.2
      ⟨(mem_cells hZ).1 hpZ, fun W hW ↦ ?_⟩
    have hcard : (cells A r).card ≤ ({Z, Z'} : Finset _).card := by
      rw [Finset.card_pair hZZ]
      rcases card_cells (h4 r hr) (mem_cells hZ).2.2 with hc | hc <;> omega
    rw [← Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hZ, hZ']) hcard,
      Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl <;> assumption
  suffices ∀ r, Relation.ReflTransGen (TetAdj Q {p.1, p.2}) q r → ∀ Z ∈ cells A r, p ∈ Z →
      Relation.ReflTransGen (Adj (frontier Q A) (p ∈ ·)) Y Z from
    this q' (hK₀.star_connected hsub₀ hK (by rw [Finset.card_pair hne]; omega) hq
      (by simp [Finset.insert_subset_iff, hp.1.1, hp.2.1]) hq'
      (by simp [Finset.insert_subset_iff, hp'.1.1, hp'.2.1])) Y' hYq' hpY'
  intro r hr
  induction hr with
  | refl => exact fun Z hZ hpZ ↦ one q hq Y hYq Z hZ hpY hpZ
  | @tail r r' _ hrr ih =>
    obtain ⟨hrQ, hrQ', u, hu, hcu, hur, hur'⟩ := hrr
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hcu
    have hpu : p ∈ grid A u := Finset.mem_product.2
      ⟨Finset.mem_inter.2 ⟨hcu.1, hp.1.2⟩, Finset.mem_sdiff.2 ⟨hcu.2, hp.2.2⟩⟩
    obtain ⟨W, hW, W', hW', hsub, hsub', hadj⟩ := exists_adj_of_mixed h4 hrQ hrQ' hu
      ⟨⟨p.1, Finset.mem_inter.2 ⟨hcu.1, hp.1.2⟩⟩, ⟨p.2, Finset.mem_sdiff.2 ⟨hcu.2, hp.2.2⟩⟩⟩
      hur hur' (P := (p ∈ ·)) hpu
    exact fun Z hZ hpZ ↦
      ((ih W hW (hsub hpu)).tail hadj).trans (one r' hrQ' W' hW' Z hZ (hsub' hpu) hpZ)

end Canon.Ends.IsConeOnSurface

namespace Canon.Ends.IsSignedSubdivision

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop}
  (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
include hK₀ h

omit [FiniteDimensional ℝ E] [LinearOrder E] hK₀ in
/-- The tetrahedra have four vertices. -/
theorem card_eq_four : ∀ q ∈ topFaces h.finite 3, q.card = 4 := fun _ hq ↦
  ((mem_topFaces h.finite).1 hq).2

/-- The level is a surface. -/
theorem isSurface_levelSurface : IsSurface (levelSurface K P h.finite) :=
  hK₀.isSurface_frontier h.subdivision h.finite _

/-- The level misses the base, so it is a closed surface. -/
theorem boundary_levelSurface : boundary (levelSurface K P h.finite) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro X hX
  obtain ⟨u, hu, hm, hd, rfl⟩ := (mem_boundary_frontier (h.card_eq_four)).1 hX
  have hB := hK₀.subset_baseSet_of_degree_eq_one h.subdivision h.finite hu hd
  obtain ⟨a, ha⟩ := hm.1
  obtain ⟨b, hb⟩ := hm.2
  rw [Finset.mem_inter, mem_posVertices] at ha
  rw [Finset.mem_sdiff, mem_posVertices] at hb
  obtain ⟨⟨s, hs, has⟩, hPa⟩ := ha.2
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < ((topFaces h.finite 3).filter (u ⊆ ·)).card by
    rw [degree] at hd; omega)
  rw [Finset.mem_filter, mem_topFaces] at hq
  exact hb.2 ⟨⟨q, hq.1.1, hq.2 hb.1⟩, (h.base_sign q hq.1.1 b (hq.2 hb.1) (hB hb.1)).2
    ((h.base_sign s hs a has (hB ha.1)).1 hPa)⟩

/-- A connected level has Euler characteristic at most two. -/
theorem eulerChar_levelSurface_le (hc : IsConnected (levelSurface K P h.finite)) :
    eulerChar (levelSurface K P h.finite) ≤ 2 := by
  have hS := h.isSurface_levelSurface hK₀
  simpa [h.boundary_levelSurface hK₀] using eulerChar_le hS.card_eq hS.degree_le hc

end Canon.Ends.IsSignedSubdivision
