import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalPosition
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SimplexChart
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.FrontierDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex

/-!
# The level in one tetrahedron from the vertex

The tetrahedra of the subdivision inside the tetrahedron from the vertex over a triangle of the
base form a three-manifold with boundary, so the level there is a surface.  Its rim consists of
the cuts through the triangles inside the three triangles from the vertex.

## Main definitions

* `Canon.Ends.pieceTetrahedra`, `pieceSurface`: the part over one triangle of the base.

## Main results

* `Canon.Ends.IsSignedSubdivision.isSurface_pieceSurface`
* `Canon.Ends.IsSignedSubdivision.degree_pieceTetrahedra_eq_one_iff`: the rim.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop}
  {d q u t t' : Finset E} {Y : Finset (E × E)}

open Classical in
/-- The tetrahedra of the subdivision in the tetrahedron from `v` over a triangle. -/
def pieceTetrahedra (hK : K.faces.Finite) (v : E) (t : Finset E) : Finset (Finset E) :=
  (topFaces hK 3).filter fun q ↦ openFace q ⊆ openFace (insert v t)

/-- Membership among the tetrahedra over a triangle. -/
theorem mem_pieceTetrahedra {hK : K.faces.Finite} :
    q ∈ pieceTetrahedra hK v t ↔
      (q ∈ K.faces ∧ q.card = 4) ∧ openFace q ⊆ openFace (insert v t) := by
  classical
  simp [pieceTetrahedra, mem_topFaces]

/-- The level in the tetrahedron from `v` over a triangle. -/
abbrev pieceSurface (hK : K.faces.Finite) (P : E → ℝ) (v : E) (t : Finset E) :
    Finset (Finset (E × E)) :=
  frontier (pieceTetrahedra hK v t) (posVertices K P hK)

/-- A triangle of the base spans a tetrahedron with `v`. -/
theorem IsConeOnSurface.tetrahedron (hK₀ : IsConeOnSurface K₀ v)
    (ht : t ∈ baseTriangles K₀ v hK₀.finite) :
    insert v t ∈ K₀.faces ∧ (insert v t).card = 4 ∧ v ∉ t ∧ t.card = 3 := by
  simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset] at ht
  exact ⟨hK₀.insert_mem t ht.1, by rw [Finset.card_insert_of_notMem ht.2.1, ht.2.2], ht.2⟩

/-- A face with four vertices stands over a triangle of the base. -/
theorem IsConeOnSurface.exists_baseTriangle (hK₀ : IsConeOnSurface K₀ v) {ρ : Finset E}
    (hρ : ρ ∈ K₀.faces) (hc : 4 ≤ ρ.card) :
    ∃ t ∈ baseTriangles K₀ v hK₀.finite, ρ = insert v t := by
  by_cases hv : v ∈ ρ
  · have h4 := hK₀.card_le ρ hρ
    have he : (ρ.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨t, ht, hst⟩ := hK₀.exists_triangle _
      (K₀.down_closed hρ (Finset.erase_subset v ρ) (Finset.card_pos.1 (by omega)))
      (Finset.notMem_erase v ρ)
    refine ⟨t, ht, ?_⟩
    rw [← Finset.eq_of_subset_of_card_le hst (by rw [he, (hK₀.tetrahedron ht).2.2.2]),
      Finset.insert_erase hv]
  · obtain ⟨t, ht, hst⟩ := hK₀.exists_triangle ρ hρ hv
    have := Finset.card_le_card hst
    rw [(hK₀.tetrahedron ht).2.2.2] at this
    omega

variable [FiniteDimensional ℝ E]

namespace IsSignedSubdivision

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
include hK₀ h

omit [FiniteDimensional ℝ E] in
/-- Each tetrahedron lies over a triangle of the base. -/
theorem exists_mem_pieceTetrahedra (hq : q ∈ topFaces h.finite 3) :
    ∃ t ∈ baseTriangles K₀ v hK₀.finite, q ∈ pieceTetrahedra h.finite v t := by
  obtain ⟨hqK, hqc⟩ := (mem_topFaces h.finite).1 hq
  obtain ⟨ρ, hρ, hqρ⟩ := h.subdivision.exists_openFace_subset hqK
  obtain ⟨t, ht, rfl⟩ := hK₀.exists_baseTriangle hρ
    (hqc.symm.trans_le (card_le_of_openFace_subset (K.indep hqK) hqρ))
  exact ⟨t, ht, mem_pieceTetrahedra.2 ⟨⟨hqK, hqc⟩, hqρ⟩⟩

omit [FiniteDimensional ℝ E] in
/-- A tetrahedron lies over only one triangle of the base. -/
theorem pieceTetrahedra_unique (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    (ht' : t' ∈ baseTriangles K₀ v hK₀.finite) (hq : q ∈ pieceTetrahedra h.finite v t)
    (hq' : q ∈ pieceTetrahedra h.finite v t') : t = t' := by
  obtain ⟨⟨hqK, -⟩, hqt⟩ := mem_pieceTetrahedra.1 hq
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hqK)
  have := face_eq_of_mem_openFace (hK₀.tetrahedron ht).1 (hK₀.tetrahedron ht').1 (hqt hx)
    ((mem_pieceTetrahedra.1 hq').2 hx)
  rw [← Finset.erase_insert (hK₀.tetrahedron ht).2.2.1, this,
    Finset.erase_insert (hK₀.tetrahedron ht').2.2.1]

/-- The part over a triangle is a complex on the tetrahedron from `v`. -/
theorem exists_pieceComplex (ht : t ∈ baseTriangles K₀ v hK₀.finite) :
    ∃ (Kt : SimplicialComplex ℝ E) (hKt : Kt.faces.Finite),
      Kt.space = convexHull ℝ ((insert v t : Finset E) : Set E) ∧
      (∀ d, d ∈ Kt.faces ↔
        d ∈ K.faces ∧ (d : Set E) ⊆ convexHull ℝ ((insert v t : Finset E) : Set E)) ∧
      topFaces hKt 3 = pieceTetrahedra h.finite v t ∧ IsPLManifoldSet 3 Kt.space := by
  obtain ⟨hs, hsc, -, -⟩ := hK₀.tetrahedron ht
  have hU := h.subdivision.isCellUnion_biUnion (A := {insert v t})
    fun r hr ↦ (Finset.mem_singleton.1 hr).symm ▸ hs
  obtain ⟨Kt, hKt, hspace, hfaces⟩ :=
    exists_subcomplex_space h.finite hU.subset hU.convexHull_subset
  simp only [Finset.set_biUnion_singleton] at hspace hfaces
  have hmem : ∀ d, d ∈ Kt.faces ↔
      d ∈ K.faces ∧ (d : Set E) ⊆ convexHull ℝ ((insert v t : Finset E) : Set E) := fun d ↦ by
    rw [hfaces]
    exact and_congr_right fun _ ↦ ⟨(subset_convexHull ℝ _).trans,
      fun hd ↦ convexHull_min hd (convex_convexHull ℝ _)⟩
  refine ⟨Kt, hKt, hspace, hmem, ?_, hspace ▸ isPLManifoldSet_convexHull (K₀.indep hs) hsc⟩
  ext q
  rw [mem_topFaces, hmem, mem_pieceTetrahedra]
  constructor
  · rintro ⟨⟨hq, hqs⟩, hqc⟩
    obtain ⟨ρ, hρ, hqρ⟩ := h.subdivision.exists_openFace_subset hq
    have hρs := IsSubdivision.carrier_subset hq hρ hqρ hs
      (convexHull_min hqs (convex_convexHull ℝ _))
    have := card_le_of_openFace_subset (K.indep hq) hqρ
    rw [Finset.eq_of_subset_of_card_le hρs (by omega)] at hqρ
    exact ⟨⟨hq, hqc⟩, hqρ⟩
  · rintro ⟨⟨hq, hqc⟩, hqs⟩
    exact ⟨⟨hq, (subset_convexHull ℝ _).trans (convexHull_subset_of_openFace_subset hqs)⟩, hqc⟩

/-- The simplices over a triangle are the faces inside the tetrahedron from `v`. -/
theorem mem_simplices_pieceTetrahedra (ht : t ∈ baseTriangles K₀ v hK₀.finite) :
    d ∈ simplices (pieceTetrahedra h.finite v t) ↔
      d ∈ K.faces ∧ (d : Set E) ⊆ convexHull ℝ ((insert v t : Finset E) : Set E) := by
  obtain ⟨Kt, hKt, -, hmem, htop, hX⟩ := h.exists_pieceComplex hK₀ ht
  rw [← hmem, ← htop, simplices_topFaces hKt hX, Set.Finite.mem_toFinset]

/-- The part over a triangle has the local structure of a three-manifold. -/
theorem isThreeManifoldComplex_pieceTetrahedra (ht : t ∈ baseTriangles K₀ v hK₀.finite) :
    IsThreeManifoldComplex (pieceTetrahedra h.finite v t) := by
  obtain ⟨Kt, hKt, -, -, htop, hX⟩ := h.exists_pieceComplex hK₀ ht
  exact htop ▸ isThreeManifoldComplex_topFaces hKt hX

/-- The level over a triangle of the base is a surface. -/
theorem isSurface_pieceSurface (ht : t ∈ baseTriangles K₀ v hK₀.finite) :
    IsSurface (pieceSurface h.finite P v t) :=
  isSurface_frontier (h.isThreeManifoldComplex_pieceTetrahedra hK₀ ht)

/-- The level is the union of its parts over the triangles of the base. -/
theorem mem_levelSurface_iff :
    Y ∈ levelSurface K P h.finite ↔
      ∃ t ∈ baseTriangles K₀ v hK₀.finite, Y ∈ pieceSurface h.finite P v t := by
  simp only [levelSurface, pieceSurface, mem_frontier]
  constructor
  · rintro ⟨q, hq, hY⟩
    obtain ⟨t, ht, hqt⟩ := h.exists_mem_pieceTetrahedra hK₀ hq
    exact ⟨t, ht, q, hqt, hY⟩
  · rintro ⟨t, -, q, hq, hY⟩
    exact ⟨q, (mem_topFaces h.finite).2 (mem_pieceTetrahedra.1 hq).1, hY⟩

omit [FiniteDimensional ℝ E] in
/-- A triangle of the level lies over only one triangle of the base. -/
theorem pieceSurface_unique (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    (ht' : t' ∈ baseTriangles K₀ v hK₀.finite) (hY : Y ∈ pieceSurface h.finite P v t)
    (hY' : Y ∈ pieceSurface h.finite P v t') : t = t' := by
  obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
  obtain ⟨q', hq', hYq'⟩ := mem_frontier.1 hY'
  obtain rfl : q = q' := by
    rw [← (coords_of_mem_cells (mem_pieceTetrahedra.1 hq).1.2 hYq).2.2,
      ← (coords_of_mem_cells (mem_pieceTetrahedra.1 hq').1.2 hYq').2.2]
  exact h.pieceTetrahedra_unique hK₀ ht ht' hq hq'

omit h in
omit [FiniteDimensional ℝ E] in
/-- An edge of the base lies in exactly two of its triangles. -/
theorem exists_other_baseTriangle {e : Finset E} (he : e ∈ edges (baseTriangles K₀ v hK₀.finite))
    (t : Finset E) :
    ∃ t' ∈ baseTriangles K₀ v hK₀.finite, e ⊆ t' ∧ t' ≠ t := by
  have hd : degree (baseTriangles K₀ v hK₀.finite) e = 2 :=
    degree_eq_two hK₀.isSurface.degree_le (Finset.mem_sdiff.2
      ⟨he, fun hb ↦ by simp [hK₀.boundary_eq] at hb⟩)
  obtain ⟨t', ht', hne⟩ := Finset.exists_mem_ne (show 1 < _ by rw [degree] at hd; rw [hd]; omega) t
  exact ⟨t', (Finset.mem_filter.1 ht').1, (Finset.mem_filter.1 ht').2, hne⟩

/-- The rim of the level over a triangle of the base is cut from the triangles from `v` over its
edges. -/
theorem degree_pieceTetrahedra_eq_one_iff (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    (hu : u.card = 3) (hm : IsMixed (posVertices K P h.finite) u) :
    degree (pieceTetrahedra h.finite v t) u = 1 ↔
      ∃ e ∈ edges (baseTriangles K₀ v hK₀.finite), e ⊆ t ∧
        u ∈ sideTriangles h.finite v e := by
  have hsub : ∀ {t}, pieceTetrahedra h.finite v t ⊆ topFaces h.finite 3 := fun {t} q hq ↦
    (mem_topFaces h.finite).2 (mem_pieceTetrahedra.1 hq).1
  constructor
  · intro hd
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hd
    have hq' := Finset.mem_filter.1 (hq.symm ▸ Finset.mem_singleton_self q)
    -- the level is closed, so a second tetrahedron lies at the triangle
    have hE : grid (posVertices K P h.finite) u ∈ edges (levelSurface K P h.finite) :=
      (mem_edges_frontier h.card_eq_four).2 (.inl ⟨u, hu, hm, ⟨q, hsub hq'.1, hq'.2⟩, rfl⟩)
    have h2 : degree (topFaces h.finite 3) u = 2 := by
      rw [← degree_grid h.card_eq_four hu hm]
      exact degree_eq_two (h.isSurface_levelSurface hK₀).degree_le (Finset.mem_sdiff.2
        ⟨hE, fun hb ↦ by simp [h.boundary_levelSurface hK₀] at hb⟩)
    obtain ⟨q₂, hq₂, hne⟩ :=
      Finset.exists_mem_ne (show 1 < _ by rw [degree] at h2; rw [h2]; omega) q
    rw [Finset.mem_filter] at hq₂
    obtain ⟨t₂, ht₂, hq₂t⟩ := h.exists_mem_pieceTetrahedra hK₀ hq₂.1
    have hne' : t₂ ≠ t := fun he ↦ hne (Finset.mem_singleton.1
      (hq ▸ Finset.mem_filter.2 ⟨he ▸ hq₂t, hq₂.2⟩))
    have huK : u ∈ K.faces :=
      K.down_closed (mem_pieceTetrahedra.1 hq'.1).1.1 hq'.2 (Finset.card_pos.1 (by omega))
    obtain ⟨ρ, hρ, huρ⟩ := h.subdivision.exists_openFace_subset huK
    have hsubset : ∀ {t q}, t ∈ baseTriangles K₀ v hK₀.finite →
        q ∈ pieceTetrahedra h.finite v t → u ⊆ q → ρ ⊆ insert v t := fun ht hq huq ↦
      IsSubdivision.carrier_subset huK hρ huρ (hK₀.tetrahedron ht).1
        ((convexHull_mono (Finset.coe_subset.2 huq)).trans
          (convexHull_subset_of_openFace_subset (mem_pieceTetrahedra.1 hq).2))
    have hρ' : ρ ⊆ insert v (t ∩ t₂) := by
      rw [Finset.insert_inter_distrib]
      exact Finset.subset_inter (hsubset ht hq'.1 hq'.2) (hsubset ht₂ hq₂t hq₂.2)
    have hρc := hu.symm.trans_le (card_le_of_openFace_subset (K.indep huK) huρ)
    have h3 := (hK₀.tetrahedron ht).2.2.2
    have hinter : (t ∩ t₂).card = 2 := by
      have := (Finset.card_le_card hρ').trans (Finset.card_insert_le _ _)
      by_contra hne2
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := t) (s₂ := t₂))
      have heq := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left (s₁ := t) (s₂ := t₂)) (by omega)
      exact hne' (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
        (by rw [h3, (hK₀.tetrahedron ht₂).2.2.2])).symm
    refine ⟨t ∩ t₂, mem_edges.2 ⟨hinter, t, ht, Finset.inter_subset_left⟩,
      Finset.inter_subset_left, ?_⟩
    rw [sideTriangles, mem_refinedTriangles]
    refine ⟨⟨huK, hu⟩, _, Finset.mem_singleton_self _, ?_⟩
    rwa [← Finset.eq_of_subset_of_card_le hρ'
      ((Finset.card_insert_le _ _).trans (by omega))]
  · rintro ⟨e, he, het, hue⟩
    obtain ⟨huK, -, hus⟩ := h.sideTriangle_subset hue
    have hpos : ∀ {t}, t ∈ baseTriangles K₀ v hK₀.finite → e ⊆ t →
        1 ≤ degree (pieceTetrahedra h.finite v t) u := fun ht het ↦ by
      obtain ⟨q, hq, huq⟩ := (mem_simplices.1 ((h.mem_simplices_pieceTetrahedra hK₀ ht).2 ⟨huK,
        (subset_convexHull ℝ _).trans ((convexHull_subset_of_openFace_subset hus).trans
          (convexHull_mono (Finset.coe_subset.2 (Finset.insert_subset_insert v het))))⟩)).2
      exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hq, huq⟩⟩
    obtain ⟨t', ht', het', hne⟩ := exists_other_baseTriangle hK₀ he t
    have h1 := hpos ht het
    have h2 := hpos ht' het'
    have hle := hK₀.degree_le h.subdivision h.finite hu
    simp only [degree] at h1 h2 hle ⊢
    have hdisj : Disjoint ((pieceTetrahedra h.finite v t).filter (u ⊆ ·))
        ((pieceTetrahedra h.finite v t').filter (u ⊆ ·)) := Finset.disjoint_left.2 fun q hq hq' ↦
      hne (h.pieceTetrahedra_unique hK₀ ht' ht (Finset.mem_filter.1 hq').1
        (Finset.mem_filter.1 hq).1)
    have := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset_filter _ hsub)
        (Finset.filter_subset_filter _ hsub)))
    omega

end IsSignedSubdivision

end Canon.Ends
