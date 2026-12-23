/-
A triangulated simple polyhedron is a spine complex with the same strata.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.VertexKinds

/-!
# The local kinds of a triangulated simple polyhedron

A finite complex whose space is a simple polyhedron is a spine complex.  Its singular set is the
union of its edges in three triangles, and its cone points are the vertices whose links are
subdivided tetrahedral graphs.

## Main results

* `Canon.GluingSpines.isSpineComplex_of_isSimpleSpine`: the complex.
* `Canon.GluingSpines.image_spineSingularSet`, `mem_spineVertices_iff`: the strata.
* `Canon.GluingSpines.IsSpineComplex.card_trianglesAt`, `mem_singularSet_iff_ne_zero`: edges and
  vertices of a spine complex.
-/

noncomputable section

open Set Geometry SpineModel SpinePointKinds
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)

/-- A point of an open face is in the singular set when the face is in an edge in three
triangles. -/
theorem mem_singularSet_openFace_iff {s : Finset E} {y : E} (hs : s ∈ L.faces)
    (hy : y ∈ openFace s) :
    y ∈ singularSet hL ↔
      ∃ e ∈ L.faces, e.card = 2 ∧ (trianglesAt hL e).card = 3 ∧ s ⊆ e := by
  simp only [singularSet, mem_iUnion₂]
  constructor
  · rintro ⟨e, ⟨he, hc, hd⟩, hye⟩
    exact ⟨e, he, hc, hd, face_subset_of_mem hs he hy hye⟩
  · rintro ⟨e, he, hc, hd, hse⟩
    exact ⟨e, ⟨he, hc, hd⟩,
      convexHull_mono (Finset.coe_subset.2 hse) (openFace_subset_convexHull s hy)⟩

/-- An edge of a spine complex lies in two or three triangles. -/
theorem IsSpineComplex.card_trianglesAt (h : IsSpineComplex L) {e : Finset E} (he : e ∈ L.faces)
    (hc : e.card = 2) : (trianglesAt hL e).card = 2 ∨ (trianglesAt hL e).card = 3 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
  obtain ⟨n, hn⟩ := h.link a (L.down_closed he (by simp) (Finset.singleton_nonempty a))
  obtain ⟨t, ht, hsub, htc⟩ := h.exists_triangle _ he
  rw [← card_filter_linkEdges hL hab.symm]
  refine (eq_or_ne _ 2).imp_right fun hne ↦ hn.branch_three b (Finset.mem_filter.2
    ⟨Finset.mem_biUnion.2 ⟨t.erase a, (mem_linkEdges _).2 ⟨Finset.notMem_erase a t, ?_, ?_⟩, ?_⟩,
      hne⟩)
  · rw [Finset.card_erase_of_mem (hsub (by simp)), htc]
  · rwa [Finset.insert_erase (hsub (by simp))]
  · exact Finset.mem_erase.2 ⟨hab.symm, hsub (by simp)⟩

/-- A vertex is singular exactly when its link has branch vertices. -/
theorem mem_singularSet_iff_ne_zero {q : E} {n : ℕ} (hq : {q} ∈ L.faces)
    (hn : IsSpineLink (linkEdges hL q) n) : q ∈ singularSet hL ↔ n ≠ 0 := by
  rw [mem_singularSet_openFace_iff hL hq (show q ∈ openFace ({q} : Finset E) by
    rw [openFace_singleton]; rfl), ← hn.card_branch, Finset.card_ne_zero]
  constructor
  · rintro ⟨e, he, hc, hd, hqe⟩
    rw [Finset.singleton_subset_iff] at hqe
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1
      (show (e.erase q).card = 1 by rw [Finset.card_erase_of_mem hqe, hc])
    have hxe : x ∈ e.erase q := by rw [hx]; exact Finset.mem_singleton_self x
    rw [show e = {q, x} by rw [← Finset.insert_erase hqe, hx],
      ← card_filter_linkEdges hL (Finset.ne_of_mem_erase hxe)] at hd
    obtain ⟨ε, hε⟩ := Finset.card_pos.1 (hd.symm ▸ three_pos :
      0 < ((linkEdges hL q).filter (x ∈ ·)).card)
    obtain ⟨hε, hxε⟩ := Finset.mem_filter.1 hε
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨ε, hε, hxε⟩, by omega⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hxq, he⟩ := pair_mem_faces_of_mem_link hL (Finset.mem_filter.1 hx).1
    exact ⟨_, he, Finset.card_pair hxq.symm,
      (card_filter_linkEdges hL hxq).symm.trans (hn.branch_three x hx), by simp⟩

variable [FiniteDimensional ℝ E] (h : IsSimpleSpine L.space)
include hL h

/-- A finite complex whose space is a simple polyhedron is a spine complex. -/
theorem isSpineComplex_of_isSimpleSpine : IsSpineComplex L where
  finite := hL
  card_le _ hs := card_le_three h hs
  exists_triangle _ hs := exists_triangle_superset hL h hs
  link q hq := by
    have hqQ : q ∈ L.space := L.convexHull_subset_space hq (subset_convexHull ℝ _ (by simp))
    rcases vertex_kinds hL h hq (hqQ := hqQ) with ⟨-, hn⟩ | ⟨-, hn⟩ | ⟨-, hn⟩
    exacts [⟨0, hn⟩, ⟨2, hn⟩, ⟨4, hn⟩]

/-- The singular set is the union of the edges in three triangles. -/
theorem mem_spineSingularSet_iff (x : L.space) :
    x ∈ spineSingularSet L.space ↔ x.1 ∈ singularSet hL := by
  have : T2Space L.space := h.2.2.1
  obtain ⟨y, hyQ⟩ := x
  obtain ⟨s, hs, hy⟩ := exists_face_mem_openFace L hyQ
  have hnd : ∀ {z : L.space}, IsSpinePointOfKind L.space disc z → z ∉ spineSingularSet L.space :=
    fun hd ↦ not_or.2 ⟨fun h' ↦ not_disc_of_tripleLine h' hd, fun h' ↦ not_disc_of_vertexCone h' hd⟩
  rw [mem_singularSet_openFace_iff hL hs hy]
  have hle := card_le_three h hs
  have hpos := (L.nonempty_of_mem_faces hs).card_pos
  obtain h1 | h2 | h3 : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h1
    obtain rfl : y = q := by rwa [openFace_singleton, mem_singleton_iff] at hy
    rcases vertex_kinds hL h hs (hqQ := hyQ) with ⟨hk, hn⟩ | ⟨hk, hn⟩ | ⟨hk, hn⟩ <;>
      rw [← mem_singularSet_openFace_iff hL hs hy, mem_singularSet_iff_ne_zero hL hs hn]
    · exact iff_of_false (hnd hk) fun h' ↦ h' rfl
    · exact iff_of_true (Or.inl hk) two_ne_zero
    · exact iff_of_true (Or.inr hk) four_ne_zero
  · rcases edge_kinds hL h hs h2 hy with ⟨hd, hk⟩ | ⟨hd, hk⟩
    · refine iff_of_false (hnd hk) ?_
      rintro ⟨e, -, hc, hd', hse⟩
      rw [← Finset.eq_of_subset_of_card_le hse (hc.trans h2.symm).le] at hd'
      omega
    · exact iff_of_true (Or.inl hk) ⟨s, hs, h2, hd, subset_rfl⟩
  · refine iff_of_false (hnd (disc_of_mem_triangle hL h hs h3 hy)) ?_
    rintro ⟨e, -, hc, -, hse⟩
    have := Finset.card_le_card hse
    omega

/-- The singular set in the ambient space. -/
theorem image_spineSingularSet :
    Subtype.val '' spineSingularSet L.space = singularSet hL := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_spineSingularSet_iff hL h x).1 hx
  · simp only [singularSet, mem_iUnion₂] at hy
    obtain ⟨e, he, hye⟩ := hy
    refine ⟨⟨y, L.convexHull_subset_space he.1 hye⟩, (mem_spineSingularSet_iff hL h _).2 ?_, rfl⟩
    exact mem_biUnion he hye

/-- The cone points are the vertices with tetrahedral link. -/
theorem mem_spineVertices_iff (x : L.space) :
    x ∈ spineVertices L.space ↔
      ∃ q, q = x.1 ∧ {q} ∈ L.faces ∧ IsSpineLink (linkEdges hL q) 4 := by
  have : T2Space L.space := h.2.2.1
  obtain ⟨y, hyQ⟩ := x
  constructor
  · intro hk
    obtain ⟨s, hs, hy⟩ := exists_face_mem_openFace L hyQ
    have hle := card_le_three h hs
    have hpos := (L.nonempty_of_mem_faces hs).card_pos
    obtain h1 | h2 | h3 : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h1
      obtain rfl : y = q := by rwa [openFace_singleton, mem_singleton_iff] at hy
      rcases vertex_kinds hL h hs (hqQ := hyQ) with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨-, hn⟩
      · exact absurd hd (not_disc_of_vertexCone hk)
      · exact absurd hd (not_tripleLine_of_vertexCone hk)
      · exact ⟨y, rfl, hs, hn⟩
    · rcases edge_kinds hL h hs h2 hy with ⟨-, hd⟩ | ⟨-, hd⟩
      · exact absurd hd (not_disc_of_vertexCone hk)
      · exact absurd hd (not_tripleLine_of_vertexCone hk)
    · exact absurd (disc_of_mem_triangle hL h hs h3 hy) (not_disc_of_vertexCone hk)
  · rintro ⟨q, rfl, hq, hn⟩
    rcases vertex_kinds hL h hq (hqQ := hyQ) with ⟨-, hn'⟩ | ⟨-, hn'⟩ | ⟨hk, -⟩
    · exact absurd (hn.card_branch.symm.trans hn'.card_branch) (by omega)
    · exact absurd (hn.card_branch.symm.trans hn'.card_branch) (by omega)
    · exact hk

end Canon.GluingSpines
