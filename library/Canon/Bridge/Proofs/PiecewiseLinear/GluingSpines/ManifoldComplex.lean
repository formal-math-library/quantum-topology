/-
Triangulated three-manifolds: piecewise linear charts, boundary and interior.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LinkCone
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# The boundary of a triangulated three-manifold

The boundary of a complex, formed by its free triangles, is the manifold boundary of its space, so
the rest has charts in space.  A combinatorial ball is a ball with that boundary as its sphere.

## Main results

* `Canon.GluingSpines.isPLManifoldSet_of_links`, `plBoundary_eq_space_boundary`,
  `mem_manifoldBoundary_iff_mem_space_boundary`.
* `Canon.GluingSpines.nonempty_chartedSpace_interior`, `exists_homeomorph_ball`.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex Metric
open Canon.TriangleSurface

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E}

/-- A combinatorial three-manifold with boundary is a polyhedral one. -/
theorem isPLManifoldSet_of_links (hK : K.IsCombinatorialManifoldWithBoundary 3) :
    IsPLManifoldSet 3 K.space :=
  isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK.1
    (isTopologicalManifoldWithBoundary_of_links hK)

/-- The boundary of a polyhedral three-manifold is formed by the free triangles. -/
theorem plBoundary_eq_space_boundary (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) :
    plBoundary 3 K.space = (K.boundary 3).space := by
  have hdeg : ∀ u : Finset E, degree (topFaces hK 3) u = 1 ↔
      ∃! w, w ∈ K.faces ∧ u ⊆ w ∧ w.card = 3 + 1 := fun u => by
    simp only [degree, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem, Finset.mem_filter,
      mem_topFaces, ExistsUnique]
    refine exists_congr fun w => ?_
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h⟩
      exact ⟨⟨h1, h3, h2⟩, fun y hy => h y ⟨⟨hy.1, hy.2.2⟩, hy.2.1⟩⟩
    · rintro ⟨⟨h1, h3, h2⟩, h⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, fun y hy => h y ⟨hy.1.1, hy.2, hy.1.2⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
    obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset hK hX hs hxs hx
    obtain ⟨huK, hu3, -⟩ := (mem_boundaryTriangles_topFaces hK).1 hu
    exact mem_space_iff.2 ⟨s,
      ⟨hs, u, huK, hsu, hu3, (hdeg u).1 (mem_boundaryTriangles.1 hu).2⟩,
      openFace_subset_convexHull _ hxs⟩
  · intro hx
    obtain ⟨s, ⟨-, u, -, hsu, hu3, huw⟩, hxs⟩ := mem_space_iff.1 hx
    exact convexHull_subset_plBoundary hK hX (mem_boundaryTriangles.2 ⟨hu3, (hdeg u).2 huw⟩)
      (convexHull_mono (Finset.coe_subset.2 hsu) hxs)

/-- The boundary complex covers exactly the manifold boundary of the space. -/
theorem mem_manifoldBoundary_iff_mem_space_boundary (hK : K.faces.Finite)
    (hT : IsTopologicalManifoldWithBoundary 3 K.space) (x : K.space) :
    x ∈ manifoldBoundary 3 K.space ↔ (x : E) ∈ (K.boundary 3).space := by
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hT
  rw [← plBoundary_eq_space_boundary hK hX, mem_plBoundary_iff_mem_manifoldBoundary hX]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] in
/-- An open part of the interior of a space has charts in space. -/
theorem nonempty_chartedSpace_of_subset {X S : Set E} (hSX : S ⊆ X) {n : ℕ}
    (hS : IsOpen (Subtype.val ⁻¹' S : Set X))
    (hint : ∀ x : X, x.1 ∈ S → x ∈ manifoldInterior n X) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) S) := by
  rcases isEmpty_or_nonempty S with h | h
  · exact ⟨{ atlas := ∅, chartAt := fun x => isEmptyElim x,
             mem_chart_source := fun x => isEmptyElim x,
             chart_mem_atlas := fun x => isEmptyElim x }⟩
  have hi : IsOpenEmbedding (inclusion hSX) :=
    ⟨IsEmbedding.inclusion hSX, by rwa [range_inclusion]⟩
  have hmem : ∀ x : S, x ∈ manifoldInterior n S := fun x =>
    (OpenPartialHomeomorph.mem_manifoldInterior_iff (hi.toOpenPartialHomeomorph _)
      (by simp)).2 (by simpa using hint (inclusion hSX x) x.2)
  choose c hc using hmem
  exact ⟨{ atlas := range c, chartAt := c, mem_chart_source := hc,
           chart_mem_atlas := mem_range_self }⟩

/-- Off its boundary complex a triangulated manifold has charts in space. -/
theorem nonempty_chartedSpace_interior (hK : K.faces.Finite)
    (hT : IsTopologicalManifoldWithBoundary 3 K.space) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(K.space \ (K.boundary 3).space)) := by
  have hS : (Subtype.val ⁻¹' (K.space \ (K.boundary 3).space) : Set K.space) =
      manifoldInterior 3 K.space := by
    ext x
    rw [← compl_compl (manifoldInterior 3 K.space), mem_compl_iff]
    simpa [x.2, manifoldBoundary] using
      not_congr (mem_manifoldBoundary_iff_mem_space_boundary hK hT x).symm
  exact nonempty_chartedSpace_of_subset sdiff_subset (hS ▸ isOpen_manifoldInterior)
    fun x hx => hS.subset hx

omit [DecidableEq E] in
/-- A combinatorial ball is a closed ball with its boundary complex on the sphere. -/
theorem exists_homeomorph_ball [DecidableEq E] (hK : K.IsCombinatorialBall 3) :
    IsTopologicalManifoldWithBoundary 3 K.space ∧
      ∃ φ : K.space ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ x : K.space, ‖(φ x).1‖ = 1 ↔ (x : E) ∈ (K.boundary 3).space := by
  obtain ⟨e⟩ := hK
  have hfin : K.faces.Finite := e.isPLMap_toFun.1
  obtain ⟨f, hfc, hfi, hfr⟩ := exists_coordinates_of_plEquiv e
  have himg : f '' K.space = _root_.stdSimplex ℝ (Fin 4) := by
    rw [hfr]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, -, h1, -, h3⟩ := (mem_space_onFinsupp_iff _).1 hz
      exact ⟨h1, h3⟩
    · intro hy
      exact ⟨Finsupp.equivFunOnFinite.symm y, (mem_space_onFinsupp_iff _).2
        ⟨Finset.univ, Finset.univ_nonempty, hy.1, by simp, hy.2⟩, by simp⟩
  have : CompactSpace K.space := isCompact_iff_compactSpace.1
    (hfin.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  let σ : K.space ≃ₜ _root_.stdSimplex ℝ (Fin (3 + 1)) :=
    (hfc.domRestrict.isClosedEmbedding hfi.injective).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_domRestrict, himg]))
  obtain ⟨φ, hφ⟩ := exists_homeomorph_closedBall_of_convex (n := 3) convex_cornerSimplex
    isClosed_cornerSimplex nonempty_interior_cornerSimplex isBounded_cornerSimplex
  let Φ := (σ.trans stdSimplexHomeomorphCorner).trans φ
  have hT : IsTopologicalManifoldWithBoundary 3 K.space :=
    isTopologicalManifoldWithBoundary_closedBall.of_homeomorph Φ.symm
  refine ⟨hT, Φ, fun x => ?_⟩
  rw [← mem_manifoldBoundary_iff_mem_space_boundary hfin hT,
    OpenPartialHomeomorph.mem_manifoldBoundary_iff Φ.toOpenPartialHomeomorph (mem_univ x),
    Homeomorph.toOpenPartialHomeomorph_apply, mem_manifoldBoundary_closedBall_iff]

end Canon.GluingSpines
