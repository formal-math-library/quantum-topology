/-
The faces of a finite complex whose polyhedron is a three-manifold with boundary.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.PiecewiseLinear.WeakTopology
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Topology.PiecewiseLinear.LocallyFinite

/-!
# The faces of a finite complex triangulating a three-manifold

A finite complex lies in the subspace spanned by its vertices, which has finite dimension.  So the
theorems on polyhedral three-manifolds apply in every normed space: every face is in a
tetrahedron, a triangle is in at most two, and the points of a face which is in no triangle of a
single tetrahedron are interior points.

## Main results

* `EquivariantSphere.exists_tetrahedron_superset`
* `EquivariantSphere.ncard_tetrahedra_le_two`
* `EquivariantSphere.exists_chart_of_forall_ncard_ne_one`
-/

open Set Topology Canon
open Canon.TriangleSurface (IsBoundaryFace degree)
open Geometry (SimplicialComplex)

noncomputable section

namespace EquivariantSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {K : SimplicialComplex ℝ E}

/-- The space of a finite complex, as a subset of the normed space, is its polyhedron. -/
theorem exists_spaceHomeomorph (hK : K.faces.Finite) (φ : K.Polyhedron ≃ₜ M) :
    ∃ e : K.space ≃ₜ M, ∀ y, e y = φ y :=
  ⟨φ.ofTopologyEq (SimplicialComplex.iSup_coinduced_eq_of_finite hK).symm rfl,
    fun y => Homeomorph.ofTopologyEq_apply _ _ _ y⟩

/-- The subspace spanned by the vertices of a complex. -/
def vertexSpan (K : SimplicialComplex ℝ E) : Submodule ℝ E :=
  Submodule.span ℝ (⋃ s ∈ K.faces, (s : Set E))

/-- The subspace spanned by the vertices of a finite complex has finite dimension. -/
theorem finiteDimensional_vertexSpan (hK : K.faces.Finite) :
    FiniteDimensional ℝ (vertexSpan K) :=
  FiniteDimensional.span_of_finite ℝ (hK.biUnion fun s _ => s.finite_toSet)

/-- A complex as a complex of the subspace spanned by its vertices. -/
def spanComplex (K : SimplicialComplex ℝ E) : SimplicialComplex ℝ (vertexSpan K) where
  faces := {t | t.map (Function.Embedding.subtype _) ∈ K.faces}
  isRelLowerSet_faces := fun t ht => ⟨Finset.map_nonempty.1 (K.nonempty_of_mem_faces ht),
    fun _ hu hne => K.down_closed ht (Finset.map_subset_map.2 hu) (hne.map)⟩
  indep := fun {t} ht => AffineIndependent.of_comp (vertexSpan K).subtype.toAffineMap
    ((K.indep ht).comp_embedding
      (⟨fun x => ⟨(x.1 : E), Finset.mem_map_of_mem _ x.2⟩,
        fun x y h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩ :
          t ↪ ↥(t.map (Function.Embedding.subtype (· ∈ vertexSpan K)))))
  inter_subset_convexHull := fun {t u} ht hu x hx => by
    let L := (vertexSpan K).subtype
    have him : ∀ r : Finset (vertexSpan K),
        L '' convexHull ℝ (r : Set (vertexSpan K)) =
          convexHull ℝ (r.map (Function.Embedding.subtype _) : Set E) := fun r => by
      rw [L.image_convexHull, Finset.coe_map]
      rfl
    have h := K.inter_subset_convexHull ht hu
      ⟨(him t).le (mem_image_of_mem _ hx.1), (him u).le (mem_image_of_mem _ hx.2)⟩
    rw [Finset.coe_map, Finset.coe_map, Function.Embedding.coe_subtype,
      ← image_inter Subtype.val_injective] at h
    have h' : (x : E) ∈ L '' convexHull ℝ ((t : Set (vertexSpan K)) ∩ u) := by
      rw [L.image_convexHull]
      exact h
    obtain ⟨y, hy, hyx⟩ := h'
    rwa [← Subtype.ext (show (y : E) = x from hyx)]

/-- The faces of the complex in the span are those with a face as image. -/
theorem mem_faces_spanComplex {t : Finset (vertexSpan K)} :
    t ∈ (spanComplex K).faces ↔ t.map (Function.Embedding.subtype _) ∈ K.faces :=
  Iff.rfl

/-- Every face is the image of a face in the span. -/
theorem exists_map_eq {s : Finset E} (hs : s ∈ K.faces) :
    ∃ t ∈ (spanComplex K).faces, t.map (Function.Embedding.subtype _) = s := by
  classical
  have hmem : ∀ v ∈ s, v ∈ vertexSpan K := fun v hv =>
    Submodule.subset_span (mem_iUnion₂.2 ⟨s, hs, hv⟩)
  have h : (s.subtype (· ∈ vertexSpan K)).map (Function.Embedding.subtype _) = s :=
    Finset.subtype_map_of_mem hmem
  exact ⟨_, (mem_faces_spanComplex).2 (h.symm ▸ hs), h⟩

/-- The complex in the span has finitely many faces. -/
theorem finite_spanComplex (hK : K.faces.Finite) : (spanComplex K).faces.Finite :=
  hK.preimage (Finset.map_injective _).injOn

/-- A point lies in the space of the complex in the span exactly when it lies in that of the
complex. -/
theorem mem_space_spanComplex {x : vertexSpan K} :
    x ∈ (spanComplex K).space ↔ (x : E) ∈ K.space := by
  constructor <;> intro h
  · obtain ⟨t, ht, hx⟩ := SimplicialComplex.mem_space_iff.1 h
    refine SimplicialComplex.mem_space_iff.2 ⟨_, ht, ?_⟩
    have := mem_image_of_mem (vertexSpan K).subtype hx
    rw [(vertexSpan K).subtype.image_convexHull] at this
    rwa [Finset.coe_map]
  · obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 h
    obtain ⟨t, ht, rfl⟩ := exists_map_eq hs
    refine SimplicialComplex.mem_space_iff.2 ⟨t, ht, ?_⟩
    have hx' : (x : E) ∈ (vertexSpan K).subtype '' convexHull ℝ (t : Set (vertexSpan K)) := by
      rw [(vertexSpan K).subtype.image_convexHull]
      rwa [Finset.coe_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx'
    rwa [← Subtype.ext (show (y : E) = x from hyx)]

/-- The space of a complex lies in the subspace spanned by its vertices. -/
theorem space_subset_vertexSpan : K.space ⊆ (vertexSpan K : Set E) := fun y hy => by
  obtain ⟨s, hs, hy⟩ := SimplicialComplex.mem_space_iff.1 hy
  exact convexHull_min (fun v hv => Submodule.subset_span (mem_iUnion₂.2 ⟨s, hs, hv⟩))
    (Submodule.convex _) hy

/-- The space of the complex in the span is the space of the complex. -/
def spanHomeomorph (K : SimplicialComplex ℝ E) : (spanComplex K).space ≃ₜ K.space where
  toFun x := ⟨x.1.1, mem_space_spanComplex.1 x.2⟩
  invFun y := ⟨⟨y.1, space_subset_vertexSpan y.2⟩, mem_space_spanComplex.2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The tetrahedra at a face are the images of those in the span. -/
theorem setOf_tetrahedra_eq [DecidableEq (vertexSpan K)] (hK : K.faces.Finite)
    (u : Finset (vertexSpan K)) :
    {q ∈ K.faces | q.card = 4 ∧ u.map (Function.Embedding.subtype _) ⊆ q} =
      Finset.map (Function.Embedding.subtype _) ''
        (((topFaces (finite_spanComplex hK) 3).filter (u ⊆ ·) : Finset (Finset (vertexSpan K))) :
          Set (Finset (vertexSpan K))) := by
  ext q
  constructor
  · rintro ⟨hq, hc, huq⟩
    obtain ⟨t, ht, rfl⟩ := exists_map_eq hq
    exact ⟨t, Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨(mem_topFaces _).2 ⟨ht, by simpa using hc⟩, Finset.map_subset_map.1 huq⟩), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ht, hut⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    exact ⟨((mem_topFaces _).1 ht).1, by simpa using ((mem_topFaces _).1 ht).2,
      Finset.map_subset_map.2 hut⟩

section Manifold

variable (hM : TopManifold.IsTopologicalManifold 3 M) (hK : K.faces.Finite)
  (φ : K.Polyhedron ≃ₜ M)

include hM hK φ

/-- The space of the complex in the span is a manifold with boundary. -/
theorem isManifold_spanComplex :
    IsTopologicalManifoldWithBoundary 3 (spanComplex K).space := by
  obtain ⟨e, -⟩ := exists_spaceHomeomorph hK φ
  exact hM.toOther.of_homeomorph ((spanHomeomorph K).trans e).symm

/-- Every face lies in a tetrahedron. -/
theorem exists_tetrahedron_superset {r : Finset E} (hr : r ∈ K.faces) :
    ∃ q ∈ K.faces, q.card = 4 ∧ r ⊆ q := by
  have := finiteDimensional_vertexSpan hK
  obtain ⟨t, ht, rfl⟩ := exists_map_eq hr
  obtain ⟨q, hq, htq⟩ :=
    exists_topFace_superset_of_manifold (finite_spanComplex hK) (isManifold_spanComplex hM hK φ) ht
  obtain ⟨hq, hc⟩ := (mem_topFaces _).1 hq
  exact ⟨_, hq, by rw [Finset.card_map, hc], Finset.map_subset_map.2 htq⟩

/-- A triangle lies in at most two tetrahedra. -/
theorem ncard_tetrahedra_le_two {u : Finset E} (hu : u.card = 3) :
    {q ∈ K.faces | q.card = 4 ∧ u ⊆ q}.ncard ≤ 2 := by
  classical
  have := finiteDimensional_vertexSpan hK
  by_cases h : u ∈ K.faces
  · obtain ⟨t, ht, rfl⟩ := exists_map_eq h
    rw [setOf_tetrahedra_eq hK t, ncard_image_of_injective _ (Finset.map_injective _),
      ncard_coe_finset]
    exact card_filter_topFaces_le_two (finite_spanComplex hK) (isManifold_spanComplex hM hK φ) ht
      (by simpa using hu)
  · rw [show {q ∈ K.faces | q.card = 4 ∧ u ⊆ q} = ∅ from eq_empty_of_forall_notMem fun q hq =>
      h (K.down_closed hq.1 hq.2.2 (Finset.card_pos.1 (by omega))), ncard_empty]
    exact Nat.zero_le _

/-- A point of a face which is in no triangle of a single tetrahedron is an interior point. -/
theorem exists_chart_of_forall_ncard_ne_one {s : Finset E} (hs : s ∈ K.faces) (y : K.space)
    (hy : (y : E) ∈ openFace s)
    (hne : ∀ u : Finset E, u.card = 3 → s ⊆ u → {q ∈ K.faces | q.card = 4 ∧ u ⊆ q}.ncard ≠ 1) :
    ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), φ y ∈ c.source := by
  classical
  have := finiteDimensional_vertexSpan hK
  obtain ⟨e, he⟩ := exists_spaceHomeomorph hK φ
  obtain ⟨t, ht, rfl⟩ := exists_map_eq hs
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary (finite_spanComplex hK)
    (isManifold_spanComplex hM hK φ)
  set x := (spanHomeomorph K).symm y
  have hx : x.1 ∈ openFace t := by
    obtain ⟨w, hw, hw₁, hwy⟩ := hy
    refine ⟨fun v => w v.1, fun v hv => hw _ (Finset.mem_map_of_mem _ hv), ?_, Subtype.ext ?_⟩
    · rwa [Finset.sum_map] at hw₁
    · rw [Finset.sum_map] at hwy
      simpa [x, spanHomeomorph] using hwy
  have hint : x ∈ manifoldInterior 3 (spanComplex K).space := by
    by_contra hb
    obtain ⟨u, hu, htu, hd⟩ := (mem_plBoundary_iff_isBoundaryFace_topFaces
      (finite_spanComplex hK) hX ht hx).1 ((mem_plBoundary_iff_mem_manifoldBoundary hX x).2 hb)
    refine hne _ (by simpa using hu) (Finset.map_subset_map.2 htu) ?_
    rw [setOf_tetrahedra_eq hK u, ncard_image_of_injective _ (Finset.map_injective _),
      ncard_coe_finset]
    exact hd
  obtain ⟨c, hc⟩ := (OpenPartialHomeomorph.mem_manifoldInterior_iff
    ((spanHomeomorph K).trans e).toOpenPartialHomeomorph (mem_univ x)).1 hint
  exact ⟨c, by simpa [x, he] using hc⟩

end Manifold

end EquivariantSphere
