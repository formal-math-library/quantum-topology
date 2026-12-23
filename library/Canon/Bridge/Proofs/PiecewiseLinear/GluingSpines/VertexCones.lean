/-
The stars of separated vertices in a closed complex of tetrahedra.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SurfaceStar
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.LinkChart

/-!
# Closed stars as cones over surfaces

In a complex of tetrahedra, two at each triangle, with connected links of edges and vertices,
every link is a closed connected surface of triangles.  So a closed star is a cone over a surface,
and the link in it of another vertex is the star of a vertex in a surface, a disc, which gives
the charts off the apex.

## Main definitions and results

* `Canon.GluingSpines.IsTetrahedralPseudomanifold`: the hypotheses on the complex.
* `Canon.GluingSpines.IsTetrahedralPseudomanifold.hasConeStars`: separated vertices have cones
  over surfaces as stars.
-/

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite complex of tetrahedra, two at each triangle, those round an edge and those at a
vertex being joined through triangles there. -/
structure IsTetrahedralPseudomanifold [DecidableEq E] (X : SimplicialComplex ℝ E) : Prop where
  /-- There are finitely many faces. -/
  finite : X.faces.Finite
  /-- Every face lies in a tetrahedron. -/
  exists_topFace : ∀ ⦃s⦄, s ∈ X.faces → ∃ q ∈ topFaces finite 3, s ⊆ q
  /-- A triangle lies in two tetrahedra. -/
  card_topFaces : ∀ ⦃r⦄, r ∈ X.faces → r.card = 3 →
    ((topFaces finite 3).filter (r ⊆ ·)).card = 2
  /-- The tetrahedra round an edge are joined. -/
  joined_edge : ∀ ⦃v w⦄, v ≠ w → ∀ ⦃a⦄, a ∈ topFaces finite 3 → {v, w} ⊆ a →
    ∀ ⦃b⦄, b ∈ topFaces finite 3 → {v, w} ⊆ b →
      Relation.ReflTransGen (AdjAround X 3 {v, w}) a b
  /-- The tetrahedra at a vertex are joined. -/
  joined_vertex : ∀ ⦃v⦄ ⦃a⦄, a ∈ topFaces finite 3 → v ∈ a → ∀ ⦃b⦄, b ∈ topFaces finite 3 →
    v ∈ b → Relation.ReflTransGen (AdjAround X 3 {v}) a b

namespace IsTetrahedralPseudomanifold

variable [LinearOrder E] {X : SimplicialComplex ℝ E} {v : E}
  (h : IsTetrahedralPseudomanifold X)
include h

/-- The links are closed connected surfaces. -/
theorem isSurface_link (hv : {v} ∈ X.faces) :
    TriangleSurface.IsSurface (linkTriangles h.finite v) ∧
      TriangleSurface.IsConnected (linkTriangles h.finite v) ∧
      TriangleSurface.boundary (linkTriangles h.finite v) = ∅ := by
  set L := linkTriangles h.finite v
  have htop : ∀ q ∈ L, insert v q ∈ topFaces h.finite 3 ∧ v ∉ q := fun q hq ↦ by
    obtain ⟨hvq, hqf, hqc⟩ := (mem_linkTriangles h.finite).1 hq
    exact ⟨(mem_topFaces h.finite).2 ⟨hqf, by rw [Finset.card_insert_of_notMem hvq, hqc]⟩, hvq⟩
  have hlift : ∀ (s : Finset E), v ∈ s → ∀ (P : Finset E → Prop), (∀ e, s.erase v ⊆ e → P e) →
      ∀ q ∈ L, ∀ q' ∈ L, Relation.ReflTransGen (AdjAround X 3 s) (insert v q) (insert v q') →
        Relation.ReflTransGen (TriangleSurface.Adj L P) q q' := fun s hvs P hP q hq q' hq' hj ↦ by
    have := Relation.ReflTransGen.lift (r := AdjAround X 3 s) (p := TriangleSurface.Adj L P)
      (·.erase v) (fun a b hab ↦ adj_linkTriangles h.finite hvs hab hP) _ _ hj
    simpa [Function.onFun, Finset.erase_insert (htop q hq).2, Finset.erase_insert (htop q' hq').2]
      using this
  have hdeg : ∀ e ∈ TriangleSurface.edges L, TriangleSurface.degree L e = 2 := fun e he ↦ by
    obtain ⟨hec, q, hq, heq⟩ := TriangleSurface.mem_edges.1 he
    have hve : v ∉ e := fun hh ↦ (htop q hq).2 (heq hh)
    rw [degree_linkTriangles h.finite hve]
    exact h.card_topFaces (X.down_closed ((mem_topFaces h.finite).1 (htop q hq).1).1
      (Finset.insert_subset_insert v heq) (Finset.insert_nonempty v e))
      (by rw [Finset.card_insert_of_notMem hve, hec])
  refine ⟨⟨fun q hq ↦ ((mem_linkTriangles h.finite).1 hq).2.2, fun e he ↦ (hdeg e he).le,
    fun u q hq huq q' hq' huq' ↦ ?_⟩, ⟨?_, fun q hq q' hq' ↦ ?_⟩,
    Finset.filter_eq_empty_iff.2 fun e he ↦ by simp [hdeg e he]⟩
  · have huv : v ≠ u := fun hh ↦ (htop q hq).2 (hh ▸ huq)
    have hsub : ∀ {p : Finset E}, u ∈ p → ({v, u} : Finset E) ⊆ insert v p := fun hp ↦
      Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 hp)
    exact hlift {v, u} (Finset.mem_insert_self v _) _
      (fun e he ↦ he (Finset.mem_erase.2 ⟨huv.symm, by simp⟩)) q hq q' hq'
      (h.joined_edge huv (htop q hq).1 (hsub huq) (htop q' hq').1 (hsub huq'))
  · obtain ⟨t, ht, hvt⟩ := h.exists_topFace hv
    obtain ⟨htf, htc⟩ := (mem_topFaces h.finite).1 ht
    have hvt' := hvt (Finset.mem_singleton_self v)
    exact ⟨t.erase v, (mem_linkTriangles h.finite).2 ⟨Finset.notMem_erase v t,
      by rwa [Finset.insert_erase hvt'], by rw [Finset.card_erase_of_mem hvt', htc]⟩⟩
  · exact hlift {v} (Finset.mem_singleton_self v) _ (fun _ _ ↦ trivial) q hq q' hq'
      (h.joined_vertex (htop q hq).1 (Finset.mem_insert_self v q) (htop q' hq').1
        (Finset.mem_insert_self v q'))

/-- A face has at most four vertices. -/
theorem card_le {s : Finset E} (hs : s ∈ X.faces) : s.card ≤ 4 := by
  obtain ⟨q, hq, hsq⟩ := h.exists_topFace hs
  exact (Finset.card_le_card hsq).trans_eq ((mem_topFaces h.finite).1 hq).2

omit h in
/-- A closed star has finitely many faces. -/
theorem finite_starComplex (hX : X.faces.Finite) : (starComplex X v).faces.Finite :=
  hX.subset fun _ hs ↦ hs.1

variable [FiniteDimensional ℝ E]

/-- A closed star has a chart at every point but its vertex. -/
theorem exists_chart_starComplex {x : E} (hx : x ∈ (starComplex X v).space) (hxv : x ≠ v) :
    ∃ U f, IsPLChartOn 3 (starComplex X v).space U f ∧ x ∈ U := by
  set K₀ := starComplex X v
  have hK₀ : K₀.faces.Finite := finite_starComplex h.finite
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K₀ hx
  obtain ⟨w, hws, hwv⟩ : ∃ w ∈ s, w ≠ v := by
    by_contra! hh
    obtain ⟨a, ha⟩ := K₀.nonempty_of_mem_faces hs
    rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hh a ha ▸ ha, hh⟩, openFace_singleton] at hxs
    exact hxv hxs
  have htop : ∀ t ∈ K₀.faces, ∃ q ∈ topFaces hK₀ 3, t ⊆ q := fun t ht ↦ by
    obtain ⟨q, hq, hsub⟩ := h.exists_topFace ht.2
    obtain ⟨hqf, hqc⟩ := (mem_topFaces h.finite).1 hq
    exact ⟨q, (mem_topFaces hK₀).2 ⟨⟨hqf, by
      rwa [Finset.insert_eq_of_mem (hsub (Finset.mem_insert_self v t))]⟩, hqc⟩,
      (Finset.subset_insert v t).trans hsub⟩
  have hlink : linkTriangles hK₀ w = (linkTriangles h.finite w).filter (v ∈ ·) := by
    ext q
    rw [Finset.mem_filter, mem_linkTriangles, mem_linkTriangles]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2.1, h3⟩, by_contra fun hvq ↦ ?_⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, ⟨h2, ?_⟩, h3⟩⟩
    · have := h.card_le h2.2
      rw [Finset.card_insert_of_notMem (by simp [hwv.symm, hvq]),
        Finset.card_insert_of_notMem h1, h3] at this
      omega
    · rwa [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h4)]
  have hw : {w} ∈ X.faces :=
    X.down_closed hs.1 (Finset.singleton_subset_iff.2 hws) (Finset.singleton_nonempty w)
  have hmem : v ∈ TriangleSurface.vertices (linkTriangles h.finite w) := by
    obtain ⟨q, hq, hsub⟩ := h.exists_topFace hs.2
    obtain ⟨hqf, hqc⟩ := (mem_topFaces h.finite).1 hq
    have hwq := hsub (Finset.mem_insert_of_mem hws)
    exact TriangleSurface.mem_vertices.2 ⟨q.erase w, (mem_linkTriangles h.finite).2
      ⟨Finset.notMem_erase w q, by rwa [Finset.insert_erase hwq],
        by rw [Finset.card_erase_of_mem hwq, hqc]⟩,
      Finset.mem_erase.2 ⟨hwv.symm, hsub (Finset.mem_insert_self v s)⟩⟩
  have hD : TriangleSurface.IsDisc (linkTriangles hK₀ w) :=
    hlink ▸ (h.isSurface_link hw).1.isDisc_star hmem
  have hfaces : ∀ q ∈ linkTriangles hK₀ w, q ∈ K₀.faces := fun q hq ↦ by
    obtain ⟨-, h2, h3⟩ := (mem_linkTriangles hK₀).1 hq
    exact K₀.down_closed h2 (Finset.subset_insert w q) (Finset.card_pos.1 (by omega))
  obtain ⟨φ, hφ, -⟩ := exists_bijOn_hemisphere hD hfaces
  obtain ⟨q, hq⟩ := hD.connected.1
  obtain ⟨p, hp⟩ := K₀.nonempty_of_mem_faces (hfaces q hq)
  obtain ⟨U, f, hf, hU⟩ := exists_isPLChartOn_star hK₀ htop (P := fun y ↦ 0 ≤ y 0) 0 le_rfl
    (fun y s hs ↦ mul_nonneg_iff_of_pos_left hs) (fun y _ ↦ by rw [add_zero]) hφ
    ⟨p, mem_biUnion hq (subset_convexHull ℝ _ hp)⟩
  exact ⟨U, f, hf, hU s hs hws hxs⟩

/-- The closed star of a vertex is a cone over a surface. -/
theorem isConeOnSurface (hv : {v} ∈ X.faces) : IsConeOnSurface (starComplex X v) v := by
  have hfin := finite_starComplex (v := v) h.finite
  have hbase : baseTriangles (starComplex X v) v hfin = linkTriangles h.finite v := by
    ext q
    simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset, mem_linkTriangles]
    exact ⟨fun ⟨⟨_, hh⟩, hvq, hc⟩ ↦ ⟨hvq, hh, hc⟩, fun ⟨hvq, hh, hc⟩ ↦
      ⟨⟨X.down_closed hh (Finset.subset_insert v q) (Finset.card_pos.1 (by omega)), hh⟩,
        hvq, hc⟩⟩
  obtain ⟨hS, hC, hB⟩ := h.isSurface_link hv
  refine ⟨hfin, ⟨hv, by simpa using hv⟩, fun s hs ↦ ⟨hs.2, by simpa using hs.2⟩,
    fun s hs ↦ h.card_le hs.1, fun s hs hvs ↦ ?_, hbase.symm ▸ hS, hbase.symm ▸ hB,
    hbase.symm ▸ hC, fun x hx hxv ↦ h.exists_chart_starComplex hx hxv⟩
  obtain ⟨q, hq, hsub⟩ := h.exists_topFace hs.2
  obtain ⟨hqf, hqc⟩ := (mem_topFaces h.finite).1 hq
  have hvq := hsub (Finset.mem_insert_self v s)
  exact ⟨q.erase v, hbase.symm ▸ (mem_linkTriangles h.finite).2 ⟨Finset.notMem_erase v q,
      by rwa [Finset.insert_erase hvq], by rw [Finset.card_erase_of_mem hvq, hqc]⟩,
    fun y hy ↦ Finset.mem_erase.2
      ⟨fun hyv : y = v ↦ hvs (hyv ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩⟩

/-- Separated vertices have cones over surfaces as stars. -/
theorem hasConeStars {V : Finset E} (hV : ∀ v ∈ V, {v} ∈ X.faces)
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ({v, w} : Finset E) ∉ X.faces) : HasConeStars X V :=
  ⟨h.finite, hV, fun v hv ↦ h.isConeOnSurface (hV v hv), hsep⟩

end IsTetrahedralPseudomanifold

end Canon.GluingSpines
