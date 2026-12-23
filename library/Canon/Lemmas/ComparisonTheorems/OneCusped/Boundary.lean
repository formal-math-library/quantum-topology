/-
The boundary of an oriented ideal triangulation.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Boundary
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Surface
import Canon.Lemmas.ThreeDIndex.EdgeEnds

/-!
# The boundary of an oriented ideal triangulation

A space with an oriented ideal triangulation is a 3-manifold, and the truncation triangles make up
its boundary.  The surfaces at the cusps are the components of the boundary, so the boundary is
connected exactly when all vertices of the tetrahedra are glued into one class.

## Main results

* `ComparisonTheorems.OneCusped.truncationSurface_eq_boundary`: the truncation triangles are the boundary.
* `ComparisonTheorems.OneCusped.isConnected_boundary_iff`: connected boundary and one class of vertices.
-/

open Set TuraevViro TuraevViro.GluedTetrahedra SpineCalculus

namespace ComparisonTheorems.OneCusped

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsOrientedIdeal)
include hT

/-- In an oriented gluing no edge is glued to itself with its ends exchanged. -/
theorem not_eqvGen_directedEdgeStep (t : T.Tet) (b c : Fin 4) (h : b ≠ c) :
    ¬Relation.EqvGen T.DirectedEdgeStep (t, b, c) (t, c, b) := fun e =>
  hT.not_hasReversedEdge ⟨t, b, c, h, e⟩

/-- A space with an oriented ideal triangulation is a 3-manifold. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 M :=
  IdealTriangulation.isTopologicalManifold_of_forall_not_eqvGen T hT.1
    (not_eqvGen_directedEdgeStep hT)

/-- The truncation triangles make up the boundary. -/
theorem truncationSurface_eq_boundary : T.truncationSurface = TopManifold.boundary 3 M := by
  have key (t : T.Tet) (p : TuraevViro.truncatedTetrahedron (T.ideal t)) :=
    IdealTriangulation.mem_boundary_iff_of_forall_not_eqvGen T hT.1
      (not_eqvGen_directedEdgeStep hT) p
  ext x
  constructor
  · rintro ⟨t, a, p, -, hp, rfl⟩
    exact (key t p).2 ⟨a, hp⟩
  · intro hx
    obtain ⟨q, rfl⟩ := T.homeo.surjective x
    obtain ⟨⟨t, p⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨a, ha⟩ := (key t p).1 hx
    exact ⟨t, a, p, hT.1 t a, ha, rfl⟩

/-- The surfaces at the cusps make up the boundary. -/
theorem iUnion_cuspTorus : ⋃ h, T.cuspTorus h = TopManifold.boundary 3 M :=
  (Peripheral.iUnion_cuspTorus hT.1).trans (truncationSurface_eq_boundary hT)

/-- With a connected boundary there is at most one cusp. -/
theorem subsingleton_cusp (hb : IsPreconnected (TopManifold.boundary 3 M)) :
    Subsingleton T.Cusp := by
  have hcov := iUnion_cuspTorus hT
  refine ⟨fun h h' => ?_⟩
  by_contra hne
  have hrest : IsClosed (⋃ k ∈ ({h}ᶜ : Set T.Cusp), T.cuspTorus k) :=
    (Set.toFinite _).isClosed_biUnion fun k _ => Peripheral.isClosed_cuspTorus hT.1 k
  have hsub : ∀ k, T.cuspTorus k ⊆ TopManifold.boundary 3 M := fun k =>
    hcov ▸ subset_iUnion T.cuspTorus k
  obtain ⟨x, hx⟩ := (Peripheral.isPathConnected_cuspTorus hT.1 h).nonempty
  obtain ⟨y, hy⟩ := (Peripheral.isPathConnected_cuspTorus hT.1 h').nonempty
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hb _ _
    (Peripheral.isClosed_cuspTorus hT.1 h) hrest (fun z hz => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov.superset hz)
      rcases eq_or_ne k h with rfl | hkh
      · exact Or.inl hk
      · exact Or.inr (mem_biUnion hkh hk)) ⟨x, hsub _ hx, hx⟩
    ⟨y, hsub _ hy, mem_biUnion (Ne.symm hne) hy⟩
  simp only [mem_iUnion] at hz'
  obtain ⟨k, hkh, hk⟩ := hz'
  exact Set.disjoint_left.1 (Peripheral.pairwise_disjoint_cuspTorus hT.1 hkh) hk hz

/-- If all vertices are glued to the vertex `x`, the surface at its cusp is the whole boundary. -/
theorem cuspTorus_eq_boundary {x : T.Tet × Fin 4} (hx : ∀ y, Relation.EqvGen T.VertexStep x y) :
    T.cuspTorus (T.cuspAt x.1 x.2) = TopManifold.boundary 3 M := by
  rw [← iUnion_cuspTorus hT]
  refine (subset_iUnion T.cuspTorus _).antisymm (iUnion_subset fun k => ?_)
  obtain ⟨y, rfl⟩ := Quot.exists_rep k
  exact (congrArg T.cuspTorus (Quot.eqvGen_sound (hx y))).superset

/-- **Connected boundary**: the boundary is connected exactly when all truncated vertices of the
tetrahedra are glued into one class. -/
theorem isConnected_boundary_iff :
    IsConnected (TopManifold.boundary 3 M) ↔ ∃ x, ∀ y, Relation.EqvGen T.VertexStep x y := by
  constructor
  · intro hb
    have := subsingleton_cusp hT hb.isPreconnected
    obtain ⟨y, hy⟩ := hb.nonempty
    obtain ⟨k, -⟩ := mem_iUnion.1 ((iUnion_cuspTorus hT).superset hy)
    obtain ⟨x, rfl⟩ := Quot.exists_rep k
    exact ⟨x, fun z => Quot.eqvGen_exact (Subsingleton.elim (T.cuspAt x.1 x.2) (T.cuspAt z.1 z.2))⟩
  · rintro ⟨x, hx⟩
    rw [← cuspTorus_eq_boundary hT hx]
    exact (Peripheral.isPathConnected_cuspTorus hT.1 _).isConnected

end ComparisonTheorems.OneCusped
