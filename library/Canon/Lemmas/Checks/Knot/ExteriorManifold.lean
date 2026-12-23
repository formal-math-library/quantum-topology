/-
The exterior of a knot is a compact 3-manifold bounded by a torus.
-/
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.TopManifold.Basic

/-!
# The exterior of a knot as a manifold with boundary

The complement of the open solid torus of a tube around a knot of the 3-sphere is a compact
3-manifold.  Its boundary is a torus, and its interior is homeomorphic to the complement of the
knot.

## Main results

* `Checks.KnotExterior.isTopologicalManifold`: the exterior of a link in a 3-manifold is a
  3-manifold with boundary.
* `Checks.KnotExterior.compact_boundary_interior`: compactness, boundary and interior for a knot
  of the 3-sphere.
-/

open scoped Manifold
open Knot Metric Set TopManifold Topology

namespace Checks.KnotExterior

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The points off the closed solid tori lie in the exterior. -/
theorem compl_closedTube_subset (T : Tube L) : T.closedTubeᶜ ⊆ T.exterior :=
  compl_subset_compl.2 (T.closedTube_eq ▸ subset_union_left)

/-- The exterior of a link in a 3-manifold without boundary is a 3-manifold with boundary. -/
theorem isTopologicalManifold [T2Space M] [SecondCountableTopology M] (T : Tube L) :
    IsTopologicalManifold 3 T.exterior := by
  refine isTopologicalManifold_iff.2 ⟨inferInstance, inferInstance, fun y => ?_⟩
  by_cases hy : (y : M) ∈ T.closedTube
  · -- a point of a boundary torus
    have h : (y : M) ∈ ⋃ i, T.boundaryTorus i := T.exterior_inter_closedTube ▸ ⟨y.2, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact Or.inr (T.mem_boundary_exterior hi)
  · -- around the other points the exterior is open in the ambient manifold
    have hU : IsOpen T.closedTubeᶜ := T.isClosed_closedTube.isOpen_compl
    have hf : IsOpenEmbedding (inclusion (compl_closedTube_subset T)) :=
      IsOpenEmbedding.inclusion _ (hU.preimage continuous_subtype_val)
    have : Nonempty ↥T.closedTubeᶜ := ⟨⟨y, hy⟩⟩
    let Ψ := (hf.toOpenPartialHomeomorph _).symm.trans
      (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)
    have hΨ : Ψ y = (y : M) := by
      have h := (hf.toOpenPartialHomeomorph _).left_inv (x := ⟨(y : M), hy⟩) (by simp)
      exact congrArg Subtype.val h
    refine Or.inl ⟨Ψ.trans (chartAt (EuclideanSpace ℝ (Fin 3)) (y : M)), ?_⟩
    have h : y ∈ range (inclusion (compl_closedTube_subset T)) := ⟨⟨y, hy⟩, rfl⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simpa [Ψ] using h, ?_⟩
    rw [mem_preimage, hΨ]
    exact mem_chart_source _ _

/-- **The exterior of a knot.**  For every tube around a knot `K` of the 3-sphere the exterior is
a compact 3-manifold with boundary, its boundary is homeomorphic to the torus `S¹ × S¹`, and its
interior is homeomorphic to the complement of `K`. -/
theorem compact_boundary_interior
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) :
    CompactSpace T.exterior ∧ IsTopologicalManifold 3 T.exterior ∧
      Nonempty (boundary 3 T.exterior ≃ₜ Circle × Circle) ∧
      Nonempty (↥(boundary 3 T.exterior)ᶜ ≃ₜ K.complement) := by
  have hb : Subtype.val '' boundary 3 T.exterior = T.boundaryTorus 0 := by
    rw [T.boundary_exterior_knot, Subtype.image_preimage_coe,
      inter_eq_right.2 (T.boundaryTorus_subset_exterior 0)]
  have hi : Subtype.val '' (boundary 3 T.exterior)ᶜ = interior T.exterior := by
    have hu : ⋃ i, T.boundaryTorus i = T.boundaryTorus 0 := ciSup_unique
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, hb, Subtype.range_coe,
      T.interior_exterior, T.closedTube_eq, compl_union, hu]
    rfl
  obtain ⟨e⟩ := T.nonempty_homeomorph_boundaryTorus 0
  obtain ⟨f⟩ := T.nonempty_complement_homeomorph_interior_exterior
  exact ⟨isCompact_iff_compactSpace.1 T.isCompact_exterior, isTopologicalManifold T,
    ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr hb).trans e)⟩,
    ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr hi).trans f.symm)⟩⟩

end Checks.KnotExterior
