/-
The Euler chains of the circle `ℝ / ℤ`: one vertex and one edge, and the boundary of a triangle.
-/
import Canon.EulerStructure.Torsion
import Canon.Lemmas.CWComplex.CircleCovering
import Canon.Lemmas.EulerStructure.CircleValue
import Canon.Lemmas.EulerStructure.TriangulatedCircleChain
import Canon.Lemmas.EulerStructure.UnitCircle

/-!
# Euler chains of the circle `ℝ / ℤ` and of its triangulation

The circle `ℝ / ℤ` triangulated by the boundary of a triangle is a cellular subdivision of the
circle with one vertex and one edge.  This file identifies, among the Euler structures of the
triangulated circle, the image of the Euler structure of a fundamental family of cells of the
line: for the vertex `1` and the edge `[0, 1]` it is the Euler structure of the three half-edges
running from the midpoint of each edge of the triangle to its end point, in the direction of
increasing angles.

All the chains involved are projections of chains of segments of the line, where a chain
without boundary bounds; so two of them with the same points define the same Euler structure.

## Main definitions

* `UnitAddCircle.spiderEulerChain`: the Euler chain of the circle with one vertex and one edge
  given by the spider of the line with centre `1`.
* `UnitAddCircle.triangulationCW`: the CW structure of the triangulated circle.
* `UnitAddCircle.triangulationEulerChain`: the Euler chain of the three half-edges; its points
  are the barycentres of the simplices.

## Main results

* `UnitAddCircle.isFamilyOf_spiderEulerChain`: the Euler structure of `spiderEulerChain` is that
  of the fundamental family formed by the vertex `1` and the edge `[0, 1]`.
* `UnitAddCircle.isSubdivision_triangulationCW`: the triangulated circle is a cellular
  subdivision of the circle with one vertex and one edge.
* `UnitAddCircle.isSubdivisionImage_triangulationEulerChain`: the Euler structure of the three
  half-edges is the image of the Euler structure of `spiderEulerChain`.
-/

open Set Topology Metric
open scoped Manifold

namespace UnitAddCircle

open Manifold.FlatTorus AbstractSimplicialComplex Topology.CWComplex AlgebraicTopology

/-- A segment of the line from `a` to `b` with `a ≤ b` runs through the interval `[a, b]`. -/
theorem segment_mem_Icc {a b : ℝ} (h : a ≤ b) (w : stdSimplex ℝ (Fin 2)) :
    segment a b w ∈ Icc a b := by
  have ht := (stdSimplexHomeomorphUnitInterval w).2
  have hval : segment a b w = a + (stdSimplexHomeomorphUnitInterval w : ℝ) * (b - a) := rfl
  rw [hval]
  constructor
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h)]

section OneCell

attribute [local instance] cwComplex finite_cwComplex

open Topology.RelCWComplex

/-- The class of the real number `1` is the point `0` of the circle. -/
theorem coe_one : ((1 : ℝ) : UnitAddCircle) = 0 :=
  AddCircle.coe_period 1

/-- The projection to the circle of the spider of the line with centre `1`, formed by the
constant arc at the vertex `1` and the arc from `1` to the midpoint `1 / 2` of the edge `[0, 1]`:
the first arc minus the second. -/
noncomputable def spiderChain : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).X 1 :=
  simplexChain (coeMap.comp (segment 1 1)) - simplexChain (coeMap.comp (segment 1 2⁻¹))

/-- The boundary of the chain `spiderChain` is the point `0` minus the point `1 / 2`. -/
theorem d_spiderChain :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 1 0).hom spiderChain =
      simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (0 : UnitAddCircle)) -
        simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
          ((2⁻¹ : ℝ) : UnitAddCircle)) := by
  unfold spiderChain
  rw [map_sub, d_simplexChain_one, d_simplexChain_one]
  simp only [ContinuousMap.comp_apply, segment_vertex_zero, segment_vertex_one, coeMap_apply,
    coe_one]
  abel

/-- The Euler chain of the circle with one vertex and one edge given by the chain `spiderChain`;
its points are the vertex and the midpoint `1 / 2` of the edge. -/
noncomputable def spiderEulerChain : EulerChain UnitAddCircle where
  chain := spiderChain
  point c := match c with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => ((2⁻¹ : ℝ) : UnitAddCircle)
    | ⟨_ + 2, i⟩ => i.elim
  point_mem c := match c with
    | ⟨0, i⟩ => by rw [openCell_vertex]; rfl
    | ⟨1, i⟩ => by rw [openCell_edge]; exact half_ne_zero
    | ⟨_ + 2, i⟩ => i.elim
  d_chain := by rw [signedCellSum_eq, d_spiderChain]

/-- The Euler structure of the Euler chain `spiderEulerChain` is that of the fundamental family
of cells of the line formed by the vertex `1` and the edge `[0, 1]`. -/
theorem isFamilyOf_spiderEulerChain :
    IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily 1 0)
      (EulerStructure.mk spiderEulerChain) := by
  refine ⟨1, fun c => match c with
    | ⟨0, _⟩ => segment 1 1
    | ⟨1, _⟩ => segment 1 2⁻¹
    | ⟨_ + 2, i⟩ => i.elim, spiderEulerChain, ?_, ?_, ?_, rfl⟩
  · rintro ⟨_ | _ | n, i⟩
    · exact segment_vertex_zero _ _
    · exact segment_vertex_zero _ _
    · exact (i : Empty).elim
  · rintro ⟨_ | _ | n, i⟩
    · refine ⟨⟨0, by simp⟩, by simp, ?_⟩
      show vertexLift 1 _ = segment 1 1 (stdSimplex.vertex 1)
      rw [segment_vertex_one, vertexLift_apply]
      simp
    · refine ⟨⟨0, by simp⟩, by simp, ?_⟩
      show edgeLift 0 _ = segment 1 2⁻¹ (stdSimplex.vertex 1)
      rw [segment_vertex_one, edgeLift_apply]
      simp
    · exact (i : Empty).elim
  · rw [finsum_cell]
    show _ = ((-1 : ℤ) ^ 0) • simplexChain (coeMap.comp (segment 1 1)) +
      ((-1 : ℤ) ^ 1) • simplexChain (coeMap.comp (segment 1 2⁻¹))
    rw [pow_zero, one_smul, pow_one, neg_one_zsmul, ← sub_eq_add_neg]
    rfl

end OneCell

section Triangulated

/-- The CW structure of the circle `ℝ / ℤ` triangulated by the boundary of a triangle: three
vertices and three edges. -/
@[reducible] noncomputable def triangulationCW :
    Topology.CWComplex (univ : Set UnitAddCircle) :=
  triangulation.cwComplex

attribute [local instance] triangulationCW

/-- The CW structure of the triangulated circle `ℝ / ℤ` is finite. -/
theorem finite_triangulationCW : Topology.RelCWComplex.Finite (univ : Set UnitAddCircle) :=
  triangulation.finite_cwComplex

attribute [local instance] finite_triangulationCW

/-- The real number whose class is the vertex `v` of the triangulated circle: `1`, `1 / 3` and
`2 / 3` for the vertices `0`, `1` and `2`. -/
noncomputable def vertexAngle (v : Fin 3) : ℝ := ![1, 1 / 3, 2 / 3] v

/-- The real number whose class is the midpoint of the edge opposite to the vertex `j` of the
triangulated circle: `1 / 2`, `5 / 6` and `1 / 6` for `j = 0`, `1` and `2`. -/
noncomputable def edgeAngle (j : Fin 3) : ℝ := ![1 / 2, 5 / 6, 1 / 6] j

/-- The barycentre of a simplex of the triangulated circle which misses the vertex `j` and has
the vertex `j + 2`. -/
theorem triangulation_barycentre {s : Finset (Fin 3)} (hs : s ∈ hollowTriangle.faces)
    {j : Fin 3} (hj : j ∉ s) (hj2 : j + 2 ∈ s) :
    triangulation.barycentre s hs =
      (((((j + 1 : Fin 3) : ℕ) + ((s.card : ℝ))⁻¹) / 3 : ℝ) : UnitAddCircle) :=
  congrArg toFlatTorus.symm (hollowTriangleCircle_barycentre hs hj hj2)

/-- The vertex `v` of the triangulated circle is the class of `vertexAngle v`. -/
theorem triangulation_barycentre_singleton (v : Fin 3) :
    triangulation.barycentre {v} (hollowTriangle.singleton_mem v) =
      (vertexAngle v : UnitAddCircle) := by
  rw [triangulation_barycentre (j := v + 1) _ (by revert v; decide) (by revert v; decide),
    Finset.card_singleton]
  congr 1
  fin_cases v <;> simp [vertexAngle] <;> norm_num

/-- The midpoint of the edge opposite to the vertex `j` of the triangulated circle is the class
of `edgeAngle j`. -/
theorem triangulation_barycentre_pair (j : Fin 3) :
    triangulation.barycentre {j + 1, j + 2} (pair_mem_hollowTriangle _ _) =
      (edgeAngle j : UnitAddCircle) := by
  rw [triangulation_barycentre (j := j) _ (by revert j; decide) (by simp),
    Finset.card_pair (by revert j; decide)]
  congr 1
  fin_cases j <;> simp [edgeAngle] <;> norm_num

/-- The path on the triangulated circle along the edge opposite to the vertex `j`, from the
midpoint of the edge to its end point, the vertex `j + 2`, as a singular simplex. -/
noncomputable def triangulationHalfEdge (j : Fin 3) : C(stdSimplex ℝ (Fin 2), UnitAddCircle) :=
  coeMap.comp (segment (edgeAngle j) (vertexAngle (j + 2)))

/-- The path `triangulationHalfEdge j` starts at the barycentre of the edge opposite to `j`. -/
theorem triangulationHalfEdge_vertex_zero (j : Fin 3) :
    triangulationHalfEdge j (stdSimplex.vertex 0) =
      triangulation.barycentre {j + 1, j + 2} (pair_mem_hollowTriangle _ _) := by
  rw [triangulation_barycentre_pair]
  show ((segment _ _ (stdSimplex.vertex 0) : ℝ) : UnitAddCircle) = _
  rw [segment_vertex_zero]

/-- The path `triangulationHalfEdge j` ends at the vertex `j + 2`. -/
theorem triangulationHalfEdge_vertex_one (j : Fin 3) :
    triangulationHalfEdge j (stdSimplex.vertex 1) =
      triangulation.barycentre {j + 2} (hollowTriangle.singleton_mem _) := by
  rw [triangulation_barycentre_singleton]
  show ((segment _ _ (stdSimplex.vertex 1) : ℝ) : UnitAddCircle) = _
  rw [segment_vertex_one]

/-- The path `triangulationHalfEdge j` lies in the image of the open unit ball under
`ballMap`. -/
theorem triangulationHalfEdge_mem (j : Fin 3) (w : stdSimplex ℝ (Fin 2)) :
    triangulationHalfEdge j w ∈ ballMap '' ball 0 1 := by
  have h : edgeAngle j ≤ vertexAngle (j + 2) ∧ (1 / 6 : ℝ) ≤ edgeAngle j ∧
      vertexAngle (j + 2) ≤ 1 := by
    fin_cases j <;> simp [edgeAngle, vertexAngle] <;> norm_num
  have h' := segment_mem_Icc h.1 w
  exact coe_mem_image_ballMap ⟨h.2.1.trans h'.1, h'.2.trans h.2.2⟩

/-- The Euler chain of the triangulated circle `ℝ / ℤ` formed by the three paths from the
midpoint of an edge to its end point in the direction of increasing angles; its points are the
barycentres of the simplices. -/
noncomputable def triangulationEulerChain : EulerChain UnitAddCircle where
  chain := ∑ j : Fin 3, simplexChain (triangulationHalfEdge j)
  point c := triangulation.barycentre c.2.down.1 c.2.down.2.1
  point_mem c := TriangulationB.Simplex.barycentre_mem_openCell c.2.down
  d_chain := by
    rw [map_sum]
    simp only [d_simplexChain_one, triangulationHalfEdge_vertex_zero,
      triangulationHalfEdge_vertex_one]
    unfold signedCellSum
    rw [finsum_hollowTriangleCell (hollowTriangleHomeomorph.trans toFlatTorus.symm),
      Finset.sum_sub_distrib]
    have h0 : ∀ v : Fin 3, ((-1 : ℤ) ^
        (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) v).1) = 1 :=
      fun _ => rfl
    have h1 : ∀ j : Fin 3, ((-1 : ℤ) ^
        (hollowTriangleEdgeCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) j).1) = -1 :=
      fun _ => rfl
    simp only [h0, h1, one_smul, neg_one_zsmul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (2 : Fin 3)) fun v : Fin 3 =>
      simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
        (triangulation.barycentre {v} (hollowTriangle.singleton_mem v)))

/-- On the triangulated circle, the alternating sum over the cells has the terms of the three
vertices with the sign `+` and the terms of the three edges with the sign `-`. -/
theorem signedCellSum_triangulationCW {M : Type*} [AddCommGroup M]
    (f : (Σ n, Topology.RelCWComplex.cell (univ : Set UnitAddCircle) n) → M) :
    signedCellSum f =
      ∑ v, f (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) v) -
        ∑ j, f (hollowTriangleEdgeCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) j) := by
  unfold signedCellSum
  rw [finsum_hollowTriangleCell (hollowTriangleHomeomorph.trans toFlatTorus.symm)]
  have h0 : ∀ v : Fin 3, ((-1 : ℤ) ^
      (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) v).1) = 1 :=
    fun _ => rfl
  have h1 : ∀ j : Fin 3, ((-1 : ℤ) ^
      (hollowTriangleEdgeCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) j).1) = -1 :=
    fun _ => rfl
  simp only [h0, h1, one_smul, neg_one_zsmul, Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg]

/-- The open cell of the vertex `0` of the triangulated circle is the point `0`, and the other
open cells do not contain this point. -/
theorem openCell_triangulationCW
    (c : Σ n, Topology.RelCWComplex.cell (univ : Set UnitAddCircle) n) :
    (c = hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) 0 ∧
        Topology.RelCWComplex.openCell c.1 c.2 = {(0 : UnitAddCircle)}) ∨
      (c ≠ hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) 0 ∧
        Topology.RelCWComplex.openCell c.1 c.2 ⊆ {(0 : UnitAddCircle)}ᶜ) := by
  have h0 : (0 : UnitAddCircle) ∈ Topology.RelCWComplex.openCell
      (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) 0).1
      (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) 0).2 := by
    have h := triangulationEulerChain.point_mem
      (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) 0)
    have h2 : triangulationEulerChain.point
        (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) 0) = 0 :=
      (triangulation_barycentre_singleton 0).trans (by simp [vertexAngle, coe_one])
    rwa [h2] at h
  by_cases hc : c = hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) 0
  · refine Or.inl ⟨hc, ?_⟩
    subst hc
    obtain ⟨x, hx⟩ : ∃ x : UnitAddCircle, Topology.RelCWComplex.openCell
        (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) 0).1
        (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) 0).2 = {x} :=
      ⟨_, Topology.RelCWComplex.openCell_zero_eq_singleton⟩
    rw [hx] at h0 ⊢
    rw [mem_singleton_iff.1 h0]
  · refine Or.inr ⟨hc, fun x hx hx0 => ?_⟩
    rw [mem_singleton_iff.1 hx0] at hx
    exact Set.disjoint_left.1 (Topology.RelCWComplex.disjoint_openCell_of_ne hc) hx h0

/-- The path in the circle from the point `0` or `1 / 2` to the barycentre of a cell of the
triangulated circle: constant for the vertex `0`, and otherwise the projection of the segment of
the line from `1 / 2` to the number in `(0, 1)` whose class is the barycentre. -/
noncomputable def subdivisionPath
    (c : Σ n, Topology.RelCWComplex.cell (univ : Set UnitAddCircle) n) :
    C(stdSimplex ℝ (Fin 2), UnitAddCircle) :=
  Sum.elim (fun v : Fin 3 => coeMap.comp (segment (if v = 0 then 1 else 2⁻¹) (vertexAngle v)))
    (fun j : Fin 3 => coeMap.comp (segment 2⁻¹ (edgeAngle j)))
    ((hollowTriangleCellEquiv (hollowTriangleHomeomorph.trans toFlatTorus.symm)).symm c)

/-- The path to the vertex `v`. -/
theorem subdivisionPath_vertexCell (v : Fin 3) :
    subdivisionPath (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) v) =
      coeMap.comp (segment (if v = 0 then 1 else 2⁻¹) (vertexAngle v)) := by
  unfold subdivisionPath
  rw [← hollowTriangleCellEquiv_inl, Equiv.symm_apply_apply]
  rfl

/-- The path to the midpoint of the edge opposite to the vertex `j`. -/
theorem subdivisionPath_edgeCell (j : Fin 3) :
    subdivisionPath (hollowTriangleEdgeCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) j) =
      coeMap.comp (segment 2⁻¹ (edgeAngle j)) := by
  unfold subdivisionPath
  rw [← hollowTriangleCellEquiv_inr, Equiv.symm_apply_apply]
  rfl

/-- The paths `subdivisionPath` end at the barycentres of the cells. -/
theorem subdivisionPath_vertex_one
    (c : Σ n, Topology.RelCWComplex.cell (univ : Set UnitAddCircle) n) :
    subdivisionPath c (stdSimplex.vertex 1) = triangulationEulerChain.point c := by
  rcases hollowTriangleCell_cases (hollowTriangleHomeomorph.trans toFlatTorus.symm) c with
    ⟨v, rfl⟩ | ⟨j, rfl⟩
  · rw [subdivisionPath_vertexCell]
    show ((segment _ _ (stdSimplex.vertex 1) : ℝ) : UnitAddCircle) = _
    rw [segment_vertex_one]
    exact (triangulation_barycentre_singleton v).symm
  · rw [subdivisionPath_edgeCell]
    show ((segment _ _ (stdSimplex.vertex 1) : ℝ) : UnitAddCircle) = _
    rw [segment_vertex_one]
    exact (triangulation_barycentre_pair j).symm

/-- The path `subdivisionPath` of the vertex `0` is constant at the point `0`; the others start
at the point `1 / 2` and do not meet the point `0`. -/
theorem subdivisionPath_range
    (c : Σ n, Topology.RelCWComplex.cell (univ : Set UnitAddCircle) n) :
    (range (subdivisionPath c) ⊆ {(0 : UnitAddCircle)} ∧
        subdivisionPath c (stdSimplex.vertex 0) = 0) ∨
      (range (subdivisionPath c) ⊆ {(0 : UnitAddCircle)}ᶜ ∧
        subdivisionPath c (stdSimplex.vertex 0) = ((2⁻¹ : ℝ) : UnitAddCircle)) := by
  have hhalf : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key : ∀ θ : ℝ, θ ∈ Ioo (0 : ℝ) 1 →
      range (coeMap.comp (segment 2⁻¹ θ)) ⊆ {(0 : UnitAddCircle)}ᶜ ∧
        coeMap.comp (segment 2⁻¹ θ) (stdSimplex.vertex 0) = ((2⁻¹ : ℝ) : UnitAddCircle) := by
    intro θ hθ
    refine ⟨?_, ?_⟩
    · have h := range_coeMap_comp_segment_subset hhalf hθ
      rwa [openCell_edge] at h
    · show ((segment _ _ (stdSimplex.vertex 0) : ℝ) : UnitAddCircle) = _
      rw [segment_vertex_zero]
  rcases hollowTriangleCell_cases (hollowTriangleHomeomorph.trans toFlatTorus.symm) c with
    ⟨v, rfl⟩ | ⟨j, rfl⟩
  · rw [subdivisionPath_vertexCell]
    fin_cases v
    · left
      have hconst : ∀ w, coeMap.comp (segment 1 (vertexAngle 0)) w = 0 := by
        intro w
        show ((segment 1 (vertexAngle 0) w : ℝ) : UnitAddCircle) = 0
        have hval : segment 1 (vertexAngle 0) w =
            1 + (stdSimplexHomeomorphUnitInterval w : ℝ) * (vertexAngle 0 - 1) := rfl
        rw [hval, show vertexAngle 0 = 1 by simp [vertexAngle], sub_self, mul_zero, add_zero,
          coe_one]
      refine ⟨?_, hconst _⟩
      rintro _ ⟨w, rfl⟩
      exact hconst w
    · right
      exact key _ ⟨by simp [vertexAngle], by simp [vertexAngle]; norm_num⟩
    · right
      exact key _ ⟨by simp [vertexAngle], by simp [vertexAngle]; norm_num⟩
  · rw [subdivisionPath_edgeCell]
    right
    refine key _ ?_
    fin_cases j <;> simp [edgeAngle] <;> norm_num

/-- The Euler chain of the triangulated circle obtained from the chain `spiderChain` by adding
the paths `subdivisionPath` to the barycentres of the cells. -/
noncomputable def subdividedEulerChain : EulerChain UnitAddCircle where
  chain := spiderChain + signedCellSum fun c => simplexChain (subdivisionPath c)
  point := triangulationEulerChain.point
  point_mem := triangulationEulerChain.point_mem
  d_chain := by
    have hstart : ∀ v : Fin 3, coeMap (if v = 0 then 1 else 2⁻¹) =
        if v = 0 then (0 : UnitAddCircle) else ((2⁻¹ : ℝ) : UnitAddCircle) := by
      intro v
      split_ifs
      · exact coe_one
      · rfl
    rw [map_add, d_spiderChain, signedCellSum_triangulationCW, signedCellSum_triangulationCW,
      map_sub, map_sum, map_sum]
    simp only [subdivisionPath_vertexCell, subdivisionPath_edgeCell, d_simplexChain_one,
      ContinuousMap.comp_apply, segment_vertex_zero, segment_vertex_one, hstart]
    have hv : ∀ v : Fin 3, triangulationEulerChain.point
        (hollowTriangleVertexCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) v) =
        coeMap (vertexAngle v) := triangulation_barycentre_singleton
    have he : ∀ j : Fin 3, triangulationEulerChain.point
        (hollowTriangleEdgeCell (hollowTriangleHomeomorph.trans toFlatTorus.symm) j) =
        coeMap (edgeAngle j) := triangulation_barycentre_pair
    simp only [hv, he, Fin.sum_univ_three]
    simp only [coeMap_apply, one_ne_zero, if_true, if_false,
      show ((2 : Fin 3) = 0) = False from eq_false (by decide)]
    abel

/-- The Euler chain `subdividedEulerChain` of the triangulated circle defines the same Euler
structure as the Euler chain of the three half-edges: both are projections of chains of segments
of the line, with the same boundary there. -/
theorem mk_subdividedEulerChain :
    EulerStructure.mk subdividedEulerChain = EulerStructure.mk triangulationEulerChain := by
  refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range rfl ?_)
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_contractibleSpace coeMap
    (simplexChain (segment 1 1) - simplexChain (segment 1 2⁻¹) +
      (∑ v : Fin 3, simplexChain (segment (if v = 0 then 1 else 2⁻¹) (vertexAngle v)) -
        ∑ j : Fin 3, simplexChain (segment 2⁻¹ (edgeAngle j))) -
      ∑ j : Fin 3, simplexChain (segment (edgeAngle j) (vertexAngle (j + 2)))) (by
    rw [map_sub, map_add, map_sub, map_sub, map_sum, map_sum, map_sum]
    simp only [d_simplexChain_one, segment_vertex_zero, segment_vertex_one]
    have hre : ∑ j : Fin 3, simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
          (vertexAngle (j + 2))) =
        ∑ v : Fin 3, simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (vertexAngle v)) :=
      Equiv.sum_comp (Equiv.addRight (2 : Fin 3)) fun v : Fin 3 =>
        simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (vertexAngle v))
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hre]
    simp only [Fin.sum_univ_three, one_ne_zero, if_true, if_false,
      show ((2 : Fin 3) = 0) = False from eq_false (by decide)]
    abel)
  refine ⟨w, hw.trans ?_⟩
  rw [map_sub, map_add, map_sub, map_sub, map_sum, map_sum, map_sum]
  simp only [map_simplexChain]
  show _ = spiderChain + signedCellSum (fun c => simplexChain (subdivisionPath c)) -
    ∑ j : Fin 3, simplexChain (triangulationHalfEdge j)
  rw [signedCellSum_triangulationCW]
  simp only [subdivisionPath_vertexCell, subdivisionPath_edgeCell]
  rfl


end Triangulated



section Subdivision

attribute [local instance] cwComplex finite_cwComplex

open Topology.RelCWComplex

/-- The circle `ℝ / ℤ` triangulated by the boundary of a triangle is a cellular subdivision of
the circle with one vertex and one edge. -/
theorem isSubdivision_triangulationCW : IsSubdivision triangulationCW cwComplex := by
  intro n' i'
  rcases openCell_triangulationCW ⟨n', i'⟩ with ⟨-, h⟩ | ⟨-, h⟩
  · refine ⟨0, vertex, ?_⟩
    change _ ⊆ openCell 0 vertex
    rw [openCell_vertex]
    exact h.subset
  · refine ⟨1, edge, ?_⟩
    change _ ⊆ openCell 1 edge
    rw [openCell_edge]
    exact h

/-- The Euler structure of the three half-edges of the triangulated circle `ℝ / ℤ` is the image
of the Euler structure of the Euler chain `spiderEulerChain` of the circle with one vertex and
one edge. -/
theorem isSubdivisionImage_triangulationEulerChain :
    EulerStructure.IsSubdivisionImage (cw' := triangulationCW) (cw := cwComplex)
      (fin' := finite_triangulationCW) (fin := finite_cwComplex)
      (EulerStructure.mk spiderEulerChain)
      (@EulerStructure.mk UnitAddCircle _ triangulationCW finite_triangulationCW
        triangulationEulerChain) := by
  refine ⟨isSubdivision_triangulationCW, spiderEulerChain, subdividedEulerChain, subdivisionPath,
    rfl, mk_subdividedEulerChain.symm, fun c' => ?_, rfl⟩
  rcases subdivisionPath_range c' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨0, vertex⟩, ?_, h2, subdivisionPath_vertex_one c'⟩
    change _ ⊆ openCell 0 vertex
    rw [openCell_vertex]
    exact h1
  · refine ⟨⟨1, edge⟩, ?_, h2, subdivisionPath_vertex_one c'⟩
    change _ ⊆ openCell 1 edge
    rw [openCell_edge]
    exact h1

end Subdivision

end UnitAddCircle
