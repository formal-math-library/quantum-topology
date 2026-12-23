/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.RelTop.Chains
import Canon.DefectTQFT.HQFT.Comparison.Proofs.RelTop.Hemisphere
import Canon.DefectTQFT.Proofs.PL.BoundaryFan
import Canon.Lemmas.DefectTQFT.Pachner.Away.Cone
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Rim
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.CylinderAdjacency
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.VertexStar

/-!
# Links of a topological triangulation of a three-manifold

The link of a vertex of a triangulation of a topological three-manifold is a disc or a sphere of
triangles.  So, combinatorially, the links at the boundary are coneable and the complex with a
cone on the boundary has three-dimensional spheres as links off the apex.

## Main definitions

* `FieldTheoryResults.RelTop.spanned`: the faces of some sets of vertices.
* `FieldTheoryResults.RelTop.vertexTriangles`: the triangles opposite a vertex.

## Main results

* `FieldTheoryResults.RelTop.isConeable_link`: coneable links at the boundary.
* `FieldTheoryResults.RelTop.sphereLinks_coned`: spheres as links in the completion.
-/

open Finset Pachner DefectTQFT
open Canon (unitVertex closedSimplex geometricRealization linkTriangles squareGauge
  IsPiecewiseAffineBijOn IsTopologicalManifoldWithBoundary manifoldBoundary)
open Canon.Stellar (baseFaces)
open Canon.TriangleSurface (IsDisc cyclicPairs)
open Canon.TriangleSurface renaming boundary → edgeBoundary
open DefectTQFT.Away (SphereLinks coned)
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.RelTop

variable {n : ℕ} {V : Type*} [DecidableEq V]

/-- The faces of the sets in `D`, with the names `θ`. -/
def spanned (θ : Fin n ↪ V) (D : Finset (Finset (Fin n))) : Set (Finset V) :=
  {t | ∃ q ∈ D, ∃ s ⊆ q, s.image θ = t}

variable [Infinite V] {D : Finset (Finset (Fin n))} {P : Finset V}

open scoped Classical in
/-- **A disc of triangles is coneable over the vertices of its boundary.** -/
theorem isConeable_spanned (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ))
    (hD : IsDisc (D.image (·.map unitVertex))) (hK : ∀ q ∈ D, q.map unitVertex ∈ K.faces)
    (θ : Fin n ↪ V)
    (hP : ∀ q ∈ D, ∀ s ⊆ q, s.image θ ⊆ P ↔
      ∃ e ∈ edgeBoundary (D.image (·.map unitVertex)), s.map unitVertex ⊆ e) :
    IsConeable P (spanned θ D) := by
  obtain ⟨ψ, hψ, hrim⟩ := Canon.exists_bijOn_hemisphere (K := K) hD
    fun q hq => by obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hq; exact hK q₀ hq₀
  set N := D.biUnion id
  let ι : {i // i ∈ N} ↪ Fin n := Function.Embedding.subtype _
  let L : AbstractSimplicialComplex {i // i ∈ N} :=
    { faces := {s | s.Nonempty ∧ ∃ q ∈ D, s.map ι ⊆ q}
      isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun t hts ht => ⟨ht,
        hs.2.imp fun q hq => ⟨hq.1, (Finset.map_subset_map.2 hts).trans hq.2⟩⟩⟩
      singleton_mem := fun a => ⟨singleton_nonempty a, by
        obtain ⟨q, hq, hi⟩ := mem_biUnion.1 a.2
        exact ⟨q, hq, by simpa [ι] using hi⟩⟩ }
  have hDne : D.Nonempty := image_nonempty.1 hD.connected.1
  have hL : rename (ι.trans θ) (baseFaces L) = spanned θ D := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      have e : s.image (ι.trans θ) = (s.map ι).image θ := by
        rw [map_eq_image, image_image]; rfl
      rcases hs with rfl | ⟨-, q, hq, hsq⟩
      · obtain ⟨q, hq⟩ := hDne
        exact ⟨q, hq, ∅, empty_subset _, by simp⟩
      · exact ⟨q, hq, _, hsq, e.symm⟩
    · rintro ⟨q, hq, s, hsq, rfl⟩
      have hs : (s.subtype (· ∈ N)).map ι = s := by
        simp only [ι]
        rw [Finset.subtype_map, filter_true_of_mem fun i hi => mem_biUnion.2 ⟨q, hq, hsq hi⟩]
      refine ⟨s.subtype (· ∈ N), ?_, ?_⟩
      · rcases (s.subtype (· ∈ N)).eq_empty_or_nonempty with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, q, hq, hs.symm ▸ hsq⟩
      · conv_rhs => rw [← hs, map_eq_image, image_image]
        rfl
  -- the coordinates at all vertices
  let E : ({i // i ∈ N} → ℝ) →L[ℝ] Fin n → ℝ := ContinuousLinearMap.pi fun i =>
    if h : i ∈ N then ContinuousLinearMap.proj ⟨i, h⟩ else 0
  have hE : ∀ x (a : {i // i ∈ N}), E x a.1 = x a := fun x a => by simp [E]
  have hE0 : ∀ x i, i ∉ N → E x i = 0 := fun x i hi => by simp [E, hi]
  have hEs : ∀ x, ∑ i, E x i = ∑ a, x a := fun x => Eq.symm <|
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => hE0 x i fun h => hi ⟨⟨i, h⟩, rfl⟩) fun a => (hE x a).symm
  have hEsupp : ∀ x (q : Finset (Fin n)),
      (univ.filter (x · ≠ 0)).map ι ⊆ q ↔ ∀ i ∉ q, E x i = 0 := fun x q => by
    constructor
    · intro h i hi
      by_contra hne
      have hiN : i ∈ N := by_contra fun h' => hne (hE0 x i h')
      exact hi (h (mem_map.2 ⟨⟨i, hiN⟩,
        mem_filter.2 ⟨mem_univ _, fun h0 => hne ((hE x ⟨i, hiN⟩).trans h0)⟩, rfl⟩))
    · intro h i hi
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hi
      by_contra hq
      exact (mem_filter.1 ha).2 ((hE x a).symm.trans (h _ hq))
  set U := ⋃ q ∈ D.image (·.map unitVertex), convexHull ℝ (q : Set (Fin n → ℝ))
  have hbij : Set.BijOn E (geometricRealization L) U := by
    refine ⟨fun x hx => ?_, fun x _ y _ h => funext fun a =>
      (hE x a).symm.trans ((congrFun h a.1).trans (hE y a)), fun y hy => ?_⟩
    · obtain ⟨s, ⟨-, q, hq, hsq⟩, ⟨hpos, hone⟩, hsupp⟩ := Set.mem_iUnion₂.1 hx
      refine Set.mem_biUnion (mem_image_of_mem _ hq) ?_
      rw [Canon.convexHull_map_unitVertex]
      refine ⟨⟨fun i => ?_, (hEs x).trans hone⟩, (hEsupp x q).1 ((?_ : _ ⊆ s.map ι).trans hsq)⟩
      · by_cases h : i ∈ N
        · exact (hpos ⟨i, h⟩).trans_eq (hE x ⟨i, h⟩).symm
        · exact (hE0 x i h).ge
      · exact Finset.map_subset_map.2 fun a ha =>
          by_contra fun h => (mem_filter.1 ha).2 (hsupp a h)
    · obtain ⟨_, hq', hyq⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
      rw [Canon.convexHull_map_unitVertex] at hyq
      obtain ⟨⟨hpos, hone⟩, hsupp⟩ := hyq
      let x : {i // i ∈ N} → ℝ := fun a => y a.1
      have hxy : E x = y := funext fun i => by
        by_cases h : i ∈ N
        · exact hE x ⟨i, h⟩
        · rw [hE0 x i h, hsupp i fun hi => h (mem_biUnion.2 ⟨q, hq, hi⟩)]
      have hx1 : ∑ a, x a = 1 := by rw [← hEs, hxy]; exact hone
      refine ⟨x, Set.mem_iUnion₂.2 ⟨univ.filter (x · ≠ 0), ⟨?_, q, hq, ?_⟩,
        ⟨fun a => hpos _, hx1⟩, fun a ha => by_contra fun h => ha (by simp [h])⟩, hxy⟩
      · obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (hx1.trans_ne one_ne_zero)
        exact ⟨a, by simp [ha]⟩
      · exact (hEsupp x q).2 fun i hi => hxy ▸ hsupp i hi
  have hf : IsPiecewiseAffineBijOn (ψ ∘ E) (geometricRealization L)
      {y | squareGauge y = 1 ∧ 0 ≤ y 0} :=
    hψ.comp ⟨Canon.isPiecewiseAffineOn_continuousAffineMap E.toContinuousAffineMap _, hbij⟩
  rw [← hL]
  refine isConeable_of_hemisphere _ hf fun x hx => ?_
  obtain ⟨s, ⟨-, q, hq, hsq⟩, -, hsupp⟩ := Set.mem_iUnion₂.1 hx
  have hxs : univ.filter (x · ≠ 0) ⊆ s := fun a ha =>
    by_contra fun h => (mem_filter.1 ha).2 (hsupp a h)
  have hxq : (univ.filter (x · ≠ 0)).map ι ⊆ q := (Finset.map_subset_map.2 hxs).trans hsq
  rw [show (univ.filter (x · ≠ 0)).image (ι.trans θ) =
    ((univ.filter (x · ≠ 0)).map ι).image θ by rw [map_eq_image, image_image]; rfl, hP q hq _ hxq]
  have hEU := hbij.mapsTo hx
  constructor
  · intro h0
    obtain ⟨z, hz, e⟩ := hrim.superset (show (ψ ∘ E) x ∈ _ from ⟨(hf.bijOn.mapsTo hx).1, h0⟩)
    obtain ⟨e₁, he, hze⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨-, q', hq', heq'⟩ :=
      Canon.TriangleSurface.mem_edges.1 (Canon.TriangleSurface.boundary_subset_edges he)
    obtain rfl := hψ.bijOn.injOn
      (Set.mem_biUnion hq' (convexHull_mono (coe_subset.2 heq') hze)) hEU e
    refine ⟨e₁, he, ?_⟩
    obtain ⟨q'', -, rfl⟩ := mem_image.1 hq'
    obtain ⟨e₀, -, rfl⟩ := subset_map_iff.1 heq'
    rw [Canon.convexHull_map_unitVertex] at hze
    exact Finset.map_subset_map.2 ((hEsupp x e₀).2 hze.2)
  · rintro ⟨e₁, he, hsub⟩
    obtain ⟨-, q', hq', heq'⟩ :=
      Canon.TriangleSurface.mem_edges.1 (Canon.TriangleSurface.boundary_subset_edges he)
    obtain ⟨q'', -, rfl⟩ := mem_image.1 hq'
    obtain ⟨e₀, -, rfl⟩ := subset_map_iff.1 heq'
    refine (hrim.subset (Set.mem_image_of_mem ψ (Set.mem_biUnion he ?_))).2
    have hmem : E x ∈ closedSimplex e₀ := by
      refine ⟨?_, (hEsupp x e₀).1 (Finset.map_subset_map.1 hsub)⟩
      obtain ⟨q₁, hq₁, hxq₁⟩ := Set.mem_iUnion₂.1 hEU
      obtain ⟨q₂, -, rfl⟩ := mem_image.1 hq₁
      rw [Canon.convexHull_map_unitVertex] at hxq₁
      exact hxq₁.1
    rw [Canon.convexHull_map_unitVertex]
    exact hmem

variable {M : Type*} [TopologicalSpace M] (T : Canon.Triangulation M)

/-- The triangles opposite the vertex `v` in the tetrahedra at it. -/
def vertexTriangles (v : Fin T.numVertices) : Finset (Finset (Fin T.numVertices)) :=
  (T.tetraComplex.tets.filter (v ∈ ·)).image (·.erase v)

variable {T} {B : Finset (Fin T.numVertices)} {v : Fin T.numVertices}
  (θ : Fin T.numVertices ↪ V)

omit [Infinite V] in
/-- The link of a vertex is spanned by the triangles opposite it. -/
theorem link_eq_spanned (hM : IsTopologicalManifoldWithBoundary 3 M) :
    Pachner.link (rename θ (baseFaces T.complex)) {θ v} = spanned θ (vertexTriangles T v) := by
  ext t
  constructor
  · rintro ⟨hd, u, hu, e⟩
    have hvu : v ∈ u := (θ.injective.mem_finset_image).1
      (show θ v ∈ u.image θ from e.ge (mem_union_left _ (mem_singleton_self _)))
    obtain ⟨q, hq, huq⟩ := Canon.Triangulation.exists_tet_superset
      (T.isPLManifoldSet_geometricComplex hM) (hu.resolve_left (ne_empty_of_mem hvu))
    refine ⟨q.erase v, mem_image_of_mem _ (mem_filter.2 ⟨hq, huq hvu⟩), u.erase v,
      erase_subset_erase v huq, ?_⟩
    rw [image_erase θ.injective, show u.image θ = _ from e, ← insert_eq,
      erase_insert (disjoint_singleton_left.1 hd)]
  · rintro ⟨_, hq, s, hsq, rfl⟩
    obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    obtain ⟨hq', hvq⟩ := mem_filter.1 hq'
    refine ⟨disjoint_singleton_left.2 fun h => ?_, insert v s, Or.inr ?_, ?_⟩
    · exact notMem_erase v q (hsq (θ.injective.mem_finset_image.1 h))
    · exact Canon.Triangulation.mem_faces_of_subset_tet hq'
        (insert_subset hvq (hsq.trans (erase_subset _ _))) (insert_nonempty _ _)
    · show (insert v s).image θ = _
      rw [image_insert, insert_eq]

/-- A point of the open simplex of a face. -/
theorem exists_point_supported {F : Finset (Fin T.numVertices)} (hF : F ∈ T.complex.faces) :
    ∃ x : geometricRealization T.complex, x.1 ∈ closedSimplex F ∧ ∀ i ∈ F, 0 < x.1 i := by
  have hne : F.Nonempty := (T.complex.isRelLowerSet_faces hF).1
  let y : Fin T.numVertices → ℝ := fun i => if i ∈ F then (F.card : ℝ)⁻¹ else 0
  have hy : y ∈ closedSimplex F := ⟨⟨fun i => by dsimp [y]; split_ifs <;> positivity,
    by simp [y, hne.ne_empty]⟩, fun i hi => if_neg hi⟩
  exact ⟨⟨y, Set.mem_biUnion hF hy⟩, hy, fun i hi => by simpa [y, hi] using hne.card_pos⟩

open scoped Classical in
/-- The link triangles are the triangles opposite the vertex, on the unit vectors. -/
theorem linkTriangles_eq (hK : T.geometricComplex.faces.Finite) :
    linkTriangles hK (unitVertex v) = (vertexTriangles T v).image (·.map unitVertex) := by
  rw [T.linkTriangles_geometricComplex v, vertexTriangles]

variable (hM : IsTopologicalManifoldWithBoundary 3 M)
  (hB : ∀ x : geometricRealization T.complex,
    T.homeo x ∈ manifoldBoundary 3 M ↔ ∀ i, x.1 i ≠ 0 → i ∈ B)
include hM hB

open scoped Classical in
/-- **The edges of the boundary of a link are those of faces in the boundary.** -/
theorem exists_boundary_superset_iff {q s : Finset (Fin T.numVertices)}
    (hq : q ∈ vertexTriangles T v) (hsq : s ⊆ q) :
    (∃ e ∈ edgeBoundary ((vertexTriangles T v).image (·.map unitVertex)), s.map unitVertex ⊆ e) ↔
      insert v s ⊆ B := by
  have hX := T.isPLManifoldSet_geometricComplex hM
  have hK := T.finite_faces_geometricComplex
  have hlink := linkTriangles_eq (v := v) hK
  rw [← hlink]
  have hdeg : ∀ e₀ : Finset (Fin T.numVertices), v ∉ e₀ →
      Canon.TriangleSurface.degree (linkTriangles hK (unitVertex v)) (e₀.map unitVertex) =
        (T.tetraComplex.tetsAt (insert v e₀)).card := fun e₀ he => by
    rw [Canon.degree_linkTriangles hK (mt (Finset.mem_map' unitVertex).1 he), ← map_insert]
    exact T.degree_topFaces_map
  constructor
  · rintro ⟨e, he, hse⟩
    obtain ⟨he, h1⟩ := mem_filter.1 he
    obtain ⟨h2, _, hq', heq'⟩ := Canon.TriangleSurface.mem_edges.1 he
    rw [hlink] at hq'
    obtain ⟨q', hq₂, rfl⟩ := mem_image.1 hq'
    obtain ⟨e₀, he₀, rfl⟩ := subset_map_iff.1 heq'
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hq₂
    have hve : v ∉ e₀ := fun h => notMem_erase v r (he₀ h)
    rw [hdeg e₀ hve] at h1
    rw [card_map] at h2
    obtain ⟨hr, hvr⟩ := mem_filter.1 hr
    have hF : T.tetraComplex.IsBoundaryTriangle (insert v e₀) :=
      ⟨(Canon.TetraComplex.mem_triangles _).2 ⟨r, hr,
        insert_subset hvr (he₀.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem hve, h2]⟩, h1⟩
    obtain ⟨x, hx, hpos⟩ := exists_point_supported
      ((Canon.Triangulation.mem_triangles_iff hX).1 hF.1).1
    have hxB := (hB x).1 (T.homeo_mem_manifoldBoundary hM hF x hx)
    exact (insert_subset_insert v (Finset.map_subset_map.1 hse)).trans
      fun i hi => hxB i (hpos i hi).ne'
  · intro hsub
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hq
    obtain ⟨hr, hvr⟩ := mem_filter.1 hr
    have hface := Canon.Triangulation.mem_faces_of_subset_tet hr
      (insert_subset hvr (hsq.trans (erase_subset _ _))) (insert_nonempty v s)
    obtain ⟨x, hx, hpos⟩ := exists_point_supported hface
    have hxb := (T.mem_plBoundary_iff hM ⟨x.1, T.mem_space_geometricComplex x⟩).2
      ((hB x).2 fun i hi => hsub (by_contra fun h => hi (hx.2 i h)))
    obtain ⟨F, hF, hsF⟩ := Canon.Triangulation.exists_isBoundaryTriangle_superset hX hface
      (Canon.mem_openFace_map_unitVertex hx hpos) hxb
    obtain ⟨r', hr', hFr, hF3⟩ := (Canon.TetraComplex.mem_triangles _).1 hF.1
    have hvF : v ∈ F := hsF (mem_insert_self _ _)
    refine ⟨(F.erase v).map unitVertex, mem_filter.2 ⟨?_, ?_⟩, Finset.map_subset_map.2
      fun i hi => mem_erase.2 ⟨fun e => notMem_erase v r (e ▸ hsq hi),
        hsF (mem_insert_of_mem hi)⟩⟩
    · refine Canon.TriangleSurface.mem_edges.2
        ⟨by rw [card_map, card_erase_of_mem hvF, hF3], (r'.erase v).map unitVertex, ?_,
          Finset.map_subset_map.2 (erase_subset_erase v hFr)⟩
      rw [hlink]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.2 ⟨hr', hFr hvF⟩))
    · rw [hdeg _ (notMem_erase v F), insert_erase hvF]
      exact hF.2

open scoped Classical in
/-- At a vertex of the boundary the link is a disc. -/
theorem isDisc_vertexTriangles (hv : v ∈ B) :
    IsDisc ((vertexTriangles T v).image (·.map unitVertex)) := by
  have hK := T.finite_faces_geometricComplex
  have hvK : ({unitVertex v} : Finset (Fin T.numVertices → ℝ)) ∈ T.geometricComplex.faces :=
    ⟨{v}, T.complex.singleton_mem v, map_singleton _ _⟩
  have hlink := linkTriangles_eq (v := v) hK
  rw [← hlink]
  refine (Canon.isDisc_linkTriangles_or_isSphere hK (hM.of_homeomorph T.spaceHomeo.symm) hvK
    ).resolve_right fun ⟨_, hc, hb, _⟩ => ?_
  rw [hlink] at hc hb
  obtain ⟨q, hq⟩ := image_nonempty.1 hc.1
  obtain ⟨e, he, -⟩ := (exists_boundary_superset_iff hM hB hq (empty_subset q)).2 (by simpa)
  exact notMem_empty e (hb ▸ he)

open scoped Classical in
/-- **Links at the boundary are coneable.** -/
theorem isConeable_link (hv : v ∈ B) :
    IsConeable (B.image θ) (Pachner.link (rename θ (baseFaces T.complex)) {θ v}) := by
  rw [link_eq_spanned θ hM]
  refine isConeable_spanned T.geometricComplex (isDisc_vertexTriangles hM hB hv) (fun q hq => ?_)
    θ fun q hq s hsq => ?_
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 hq
    obtain ⟨hr, -⟩ := mem_filter.1 hr
    refine T.map_mem_faces_geometricComplex.2
      (Canon.Triangulation.mem_faces_of_subset_tet hr (erase_subset _ _) (card_pos.1 ?_))
    have := (T.mem_tets.1 hr).2
    have := pred_card_le_card_erase (s := r) (a := v)
    omega
  · rw [image_subset_image_iff θ.injective, exists_boundary_superset_iff hM hB hq hsq,
      insert_subset_iff]
    exact ⟨fun h => ⟨hv, h⟩, And.right⟩

open scoped Classical in
/-- The boundary of the link at a boundary vertex is a circle. -/
theorem isSphere_boundaryPart_link (hv : v ∈ B) :
    IsSphere 2
      (boundaryPart (B.image θ) (Pachner.link (rename θ (baseFaces T.complex)) {θ v})) := by
  obtain ⟨l, hl⟩ := (isDisc_vertexTriangles hM hB hv).exists_rim
  set L := (vertexTriangles T v).image (·.map unitVertex)
  obtain ⟨i₀⟩ : Nonempty V := inferInstance
  let g : (Fin T.numVertices → ℝ) → V := Function.extend unitVertex θ fun _ => i₀
  have hg : ∀ i, g (unitVertex i) = θ i := unitVertex.injective.extend_apply _ _
  have hpair : ∀ p ∈ cyclicPairs l, ({p.1, p.2} : Finset _) ∈ edgeBoundary L := fun p hp => by
    rw [← hl.toFinset_eq]
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩)
  have hpre : ∀ e ∈ edgeBoundary L, ∃ q ∈ vertexTriangles T v, ∃ e₀ ⊆ q, e = e₀.map unitVertex :=
    fun e he => by
    obtain ⟨-, _, hq', heq⟩ :=
      Canon.TriangleSurface.mem_edges.1 (Canon.TriangleSurface.boundary_subset_edges he)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
    obtain ⟨e₀, he₀, rfl⟩ := subset_map_iff.1 heq
    exact ⟨q, hq, e₀, he₀, rfl⟩
  have hlmem : ∀ x ∈ l, ∃ i, unitVertex i = x := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hp : (l[k], (l.rotate 1)[k]'(by simpa using hk)) ∈ cyclicPairs l :=
      List.mem_iff_getElem.2 ⟨k, by simpa [cyclicPairs] using hk, by simp [cyclicPairs]⟩
    obtain ⟨q, -, e₀, -, e⟩ := hpre _ (hpair _ hp)
    obtain ⟨i, -, hi⟩ := mem_map.1 (e.subset (mem_insert_self _ _))
    exact ⟨i, hi⟩
  have hset : cycleFaces (l.map g) =
      boundaryPart (B.image θ) (Pachner.link (rename θ (baseFaces T.complex)) {θ v}) := by
    rw [link_eq_spanned θ hM]
    have himg : ∀ e₀ : Finset (Fin T.numVertices), (e₀.map unitVertex).image g = e₀.image θ :=
      fun e₀ => by
        rw [map_eq_image, image_image]
        exact image_congr fun i _ => hg i
    have hpairs : cyclicPairs (l.map g) = (cyclicPairs l).map (Prod.map g g) := by
      rw [cyclicPairs, cyclicPairs, ← List.map_rotate, List.zip_map]
    ext t
    simp only [cycleFaces, Set.mem_ofPred_eq, hpairs, mem_boundaryPart, List.mem_map]
    constructor
    · rintro (rfl | ⟨_, ⟨p, hp, rfl⟩, htp⟩)
      · obtain ⟨q, hq⟩ := image_nonempty.1 (isDisc_vertexTriangles hM hB hv).connected.1
        exact ⟨⟨q, hq, ∅, empty_subset _, by simp⟩, empty_subset _⟩
      · obtain ⟨q, hq, e₀, he₀, e⟩ := hpre _ (hpair p hp)
        have ht : t ⊆ e₀.image θ := by
          refine htp.trans ?_
          rw [← himg, ← e, image_insert, image_singleton]
          rfl
        obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 ht
        refine ⟨⟨q, hq, s, hs.trans he₀, rfl⟩, image_subset_image ?_⟩
        exact (subset_insert v s).trans ((exists_boundary_superset_iff hM hB hq (hs.trans he₀)).1
          ⟨_, hpair p hp, e ▸ Finset.map_subset_map.2 hs⟩)
    · rintro ⟨⟨q, hq, s, hsq, rfl⟩, hsB⟩
      obtain ⟨e, he, hse⟩ := (exists_boundary_superset_iff hM hB hq hsq).2
        (insert_subset hv ((image_subset_image_iff θ.injective).1 hsB))
      rw [← hl.toFinset_eq] at he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
      refine Or.inr ⟨_, ⟨p, hp, rfl⟩, ?_⟩
      rw [← himg s, show ({(Prod.map g g p).1, (Prod.map g g p).2} : Finset V) =
        ({p.1, p.2} : Finset _).image g by rw [image_insert, image_singleton]; rfl]
      exact image_subset_image hse
  rw [← hset]
  refine isSphere_cycleFaces _ ((List.nodup_map_iff_inj_on hl.nodup).2 ?_)
    (by simpa using hl.three_le)
  intro x hx y hy h
  obtain ⟨i, rfl⟩ := hlmem x hx
  obtain ⟨j, rfl⟩ := hlmem y hy
  rw [hg, hg] at h
  rw [θ.injective h]

open scoped Classical in
/-- Off the boundary the link is a sphere. -/
theorem isSphere_link (hv : v ∉ B) :
    IsSphere 3 (Pachner.link (rename θ (baseFaces T.complex)) {θ v}) := by
  have hK := T.finite_faces_geometricComplex
  have hvK : ({unitVertex v} : Finset (Fin T.numVertices → ℝ)) ∈ T.geometricComplex.faces :=
    ⟨{v}, T.complex.singleton_mem v, map_singleton _ _⟩
  have hlink := linkTriangles_eq (v := v) hK
  have hempty : edgeBoundary ((vertexTriangles T v).image (·.map unitVertex)) = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨-, _, hq', -⟩ :=
      Canon.TriangleSurface.mem_edges.1 (Canon.TriangleSurface.boundary_subset_edges he)
    obtain ⟨q, hq, -⟩ := mem_image.1 hq'
    exact hv ((exists_boundary_superset_iff hM hB hq (empty_subset q)).1
      ⟨e, he, by simp⟩ (mem_insert_self v _))
  rcases Canon.isDisc_linkTriangles_or_isSphere hK (hM.of_homeomorph T.spaceHomeo.symm) hvK with
    hd | ⟨hS, hc, hb, hχ⟩
  · exact absurd hempty (hlink ▸ hd.boundary_nonempty).ne_empty
  rw [hlink] at hS hc hb hχ
  obtain ⟨_, ht'⟩ := hc.1
  obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
  obtain ⟨hD, hbd⟩ := hS.isDisc_erase hc hb hχ ht'
  rw [← image_erase (Finset.map_injective unitVertex)] at hD hbd
  have hc3 : ∀ q ∈ vertexTriangles T v, q.card = 3 := fun q hq =>
    (card_map unitVertex).symm.trans (hS.card_eq _ (mem_image_of_mem _ hq))
  have ht3 : (t.image θ).card = 3 := by
    rw [card_image_of_injective _ θ.injective, hc3 t ht]
  have hsplit : Pachner.link (rename θ (baseFaces T.complex)) {θ v} =
      spanned θ ((vertexTriangles T v).erase t) ∪ {s | s ⊆ t.image θ} := by
    rw [link_eq_spanned θ hM]
    ext r
    constructor
    · rintro ⟨q, hq, s, hs, rfl⟩
      by_cases h : q = t
      · exact Or.inr (image_subset_image (h ▸ hs))
      · exact Or.inl ⟨q, mem_erase.2 ⟨h, hq⟩, s, hs, rfl⟩
    · rintro (⟨q, hq, hs⟩ | hr)
      · exact ⟨q, mem_of_mem_erase hq, hs⟩
      · obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 hr
        exact ⟨t, ht, s, hs, rfl⟩
  -- the faces of the punctured link in the triangle
  have hedge : ∀ q ∈ (vertexTriangles T v).erase t, ∀ s ⊆ q, s.image θ ⊆ t.image θ ↔
      ∃ e ∈ edgeBoundary (((vertexTriangles T v).erase t).image (·.map unitVertex)),
        s.map unitVertex ⊆ e := fun q hq s hs => by
    rw [image_subset_image_iff θ.injective, hbd]
    refine ⟨fun hst => ?_, fun ⟨e, he, hse⟩ =>
      Finset.map_subset_map.1 (hse.trans (mem_powersetCard.1 he).1)⟩
    have hq3 := hc3 q (mem_of_mem_erase hq)
    have hne : (q ∩ t).card ≤ 2 := by
      by_contra h
      exact (mem_erase.1 hq).1 ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le (inter_subset_right : q ∩ t ⊆ t) (by have := hc3 t ht; omega)))
    obtain ⟨e, hse, het, hec⟩ := exists_subsuperset_card_eq hst
      ((card_le_card (subset_inter hs hst)).trans hne) (by have := hc3 t ht; omega)
    exact ⟨e.map unitVertex, mem_powersetCard.2 ⟨Finset.map_subset_map.2 het, by simp [hec]⟩,
      Finset.map_subset_map.2 hse⟩
  rw [hsplit]
  refine isSphere_union_of_coneable ht3 ?_
    (isConeable_spanned T.geometricComplex hD (fun q hq => ?_) θ hedge)
  · ext r
    rw [mem_boundaryPart, Pachner.mem_boundary]
    constructor
    · rintro ⟨⟨q, hq, s, hs, rfl⟩, hr⟩
      refine ⟨hr, fun h => (mem_erase.1 hq).1 ?_⟩
      have hts : t ⊆ q := ((image_subset_image_iff θ.injective).1 h).trans hs
      exact (eq_of_subset_of_card_le hts
        (by rw [hc3 t ht, hc3 q (mem_of_mem_erase hq)])).symm
    · rintro ⟨hr, hn⟩
      obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 hr
      have hs2 : s.card ≤ 2 := by
        have := card_lt_card (hs.ssubset_of_ne fun e => hn (e ▸ subset_rfl))
        rw [hc3 t ht] at this
        omega
      obtain ⟨e, hse, het, hec⟩ := exists_subsuperset_card_eq hs hs2 (by rw [hc3 t ht]; omega)
      have he : e.map unitVertex ∈
          edgeBoundary (((vertexTriangles T v).erase t).image (·.map unitVertex)) :=
        hbd ▸ mem_powersetCard.2 ⟨Finset.map_subset_map.2 het, by simp [hec]⟩
      obtain ⟨-, _, hq', heq⟩ :=
        Canon.TriangleSurface.mem_edges.1 (Canon.TriangleSurface.boundary_subset_edges he)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
      exact ⟨⟨q, hq, s, hse.trans (Finset.map_subset_map.1 heq), rfl⟩, hr⟩
  · obtain ⟨r, hr, e⟩ := mem_image.1 (mem_of_mem_erase hq)
    refine T.map_mem_faces_geometricComplex.2
      (Canon.Triangulation.mem_faces_of_subset_tet (mem_filter.1 hr).1
        (e ▸ erase_subset _ _) (card_pos.1 ?_))
    rw [hc3 q (mem_of_mem_erase hq)]
    norm_num

omit hM hB [DecidableEq V] [Infinite V] in
/-- The completion at the vertices in `P` is the cap on the faces inside `P`. -/
theorem coned_eq_capped (P : Finset V) (K : Set (Finset V)) :
    coned (P : Set V) K = capped (boundaryPart P K) K := by
  ext s
  simp only [Away.mem_coned, mem_capped, mem_boundaryPart, coe_subset]
  exact and_congr_right fun h => imp_congr_right fun _ => (and_iff_right h).symm

open scoped Classical in
/-- **The completion has spheres as links off the apex.** -/
theorem sphereLinks_coned :
    SphereLinks none (2 + 1 + 1)
      (coned (↑(B.image θ)) (rename θ (baseFaces T.complex))) := by
  intro x hx hxK
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨s, hs, e⟩ : ({a} : Finset V) ∈ rename θ (baseFaces T.complex) := by
    have := hxK.1
    rwa [show eraseNone {some a} = ({a} : Finset V) by ext; simp] at this
  obtain ⟨v, -, rfl⟩ := mem_image.1 (show a ∈ s.image θ from e.ge (mem_singleton_self a))
  rw [coned_eq_capped, link_capped]
  show IsSphere 3 _
  have hpart : θ v ∈ B.image θ →
      Pachner.link (boundaryPart (B.image θ) (rename θ (baseFaces T.complex))) {θ v} =
        boundaryPart (B.image θ) (Pachner.link (rename θ (baseFaces T.complex)) {θ v}) :=
    fun hv => by
    ext t
    simp only [Pachner.mem_link, mem_boundaryPart, union_subset_iff, singleton_subset_iff, hv,
      true_and]
    tauto
  by_cases hv : v ∈ B
  · rw [hpart (mem_image_of_mem θ hv)]
    exact isSphere_capped_of_coneable (isSphere_boundaryPart_link θ hM hB hv)
      (isConeable_link θ hM hB hv)
  · rw [show Pachner.link (boundaryPart (B.image θ) (rename θ (baseFaces T.complex))) {θ v} = ∅
      from Set.eq_empty_iff_forall_notMem.2 fun t ht => hv ((θ.injective.mem_finset_image).1
        (ht.2.2 (mem_union_left _ (mem_singleton_self _))))]
    exact isSphere_capped_empty (isSphere_link θ hM hB hv)

end FieldTheoryResults.RelTop

end
