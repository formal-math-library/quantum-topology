/-
The Euler chain of the circle triangulated by the boundary of a triangle.
-/
import Canon.EulerStructure.Combinatorial
import Canon.Lemmas.EulerStructure.CircleField
import Canon.Lemmas.Triangulation.CellBarycentre

/-!
# The Euler chain of the triangulated circle

The circle `ℝ / ℤ` triangulated by the boundary of a triangle is a CW complex with three vertices
and three edges.  The three paths running along each edge from its midpoint to its end point, in
the direction of increasing angles, form an Euler chain whose points are the barycentres of the
simplices.
-/

universe u

open Set Topology
open scoped Manifold

namespace AlgebraicTopology

/-- A sum of chains of singular simplices which all lie in a subset `U` is the image of a
singular chain of `U`. -/
theorem exists_map_eq_sum_simplexChain {X : Type u} [TopologicalSpace X] (U : Set X)
    {ι : Type*} [Fintype ι] {n : ℕ} (σ : ι → C(stdSimplex ℝ (Fin (n + 1)), X))
    (h : ∀ i, range (σ i) ⊆ U) :
    ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥U)).X n,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).f n).hom ζ =
        ∑ i, simplexChain (σ i) := by
  refine ⟨∑ i, simplexChain
    (⟨fun w => ⟨σ i w, h i ⟨w, rfl⟩⟩, by fun_prop⟩ : C(stdSimplex ℝ (Fin (n + 1)), U)), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_simplexChain]
  rfl

end AlgebraicTopology

namespace AbstractSimplicialComplex

open Manifold.FlatTorus Topology.CWComplex AlgebraicTopology

/-- The circle `ℝ / ℤ` triangulated by the boundary of a triangle, with vertices at the angles
`0`, `1 / 3` and `2 / 3`. -/
noncomputable abbrev hollowTriangleCircle : TriangulationB (Manifold.FlatTorus 1) :=
  TriangulationB.ofHomeomorph hollowTriangle hollowTriangleHomeomorph

/-- The CW structure of the triangulated circle: three vertices and three edges. -/
@[reducible] noncomputable def hollowTriangleCircleCW :
    Topology.CWComplex (univ : Set (Manifold.FlatTorus 1)) :=
  hollowTriangleCircle.cwComplex

attribute [local instance] hollowTriangleCircleCW

/-- The CW structure of the triangulated circle is finite. -/
theorem finite_hollowTriangleCircleCW :
    Topology.RelCWComplex.Finite (univ : Set (Manifold.FlatTorus 1)) :=
  hollowTriangleCircle.finite_cwComplex

attribute [local instance] finite_hollowTriangleCircleCW

end AbstractSimplicialComplex

namespace AbstractSimplicialComplex

open Topology.CWComplex AlgebraicTopology

section Cells

variable {X : Type u} [TopologicalSpace X] (e : hollowTriangle.stdRealization ≃ₜ X)

/-- The cell at the vertex `v` of a space triangulated by the boundary of a triangle. -/
noncomputable def hollowTriangleVertexCell (v : Fin 3) :
    letI := (TriangulationB.ofHomeomorph hollowTriangle e).cwComplex
    Σ n, Topology.RelCWComplex.cell (univ : Set X) n :=
  ⟨0, ULift.up ⟨{v}, hollowTriangle.singleton_mem v, Finset.card_singleton v⟩⟩

/-- The cell at the edge opposite to the vertex `j` of a space triangulated by the boundary of a
triangle. -/
noncomputable def hollowTriangleEdgeCell (j : Fin 3) :
    letI := (TriangulationB.ofHomeomorph hollowTriangle e).cwComplex
    Σ n, Topology.RelCWComplex.cell (univ : Set X) n :=
  ⟨1, ULift.up ⟨{j + 1, j + 2}, pair_mem_hollowTriangle _ _,
    Finset.card_pair ((by decide : ∀ j : Fin 3, j + 1 ≠ j + 2) j)⟩⟩

/-- The vertices of the simplex of a cell of a space triangulated by the boundary of a
triangle. -/
def hollowTriangleCellFace :
    letI := (TriangulationB.ofHomeomorph hollowTriangle e).cwComplex
    (Σ n, Topology.RelCWComplex.cell (univ : Set X) n) → Finset (Fin 3) :=
  fun c => c.2.down.1

/-- Every cell of a space triangulated by the boundary of a triangle is a vertex or an edge. -/
theorem hollowTriangleCell_cases :
    letI := (TriangulationB.ofHomeomorph hollowTriangle e).cwComplex
    ∀ c : Σ n, Topology.RelCWComplex.cell (univ : Set X) n,
      (∃ v, c = hollowTriangleVertexCell e v) ∨ ∃ j, c = hollowTriangleEdgeCell e j := by
  rintro ⟨n, ⟨⟨s, hs, hcard⟩⟩⟩
  have hle : s.card ≤ 3 := by
    have := Finset.card_le_univ s
    simpa using this
  rcases n with _ | _ | n
  · left
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard
    exact ⟨v, rfl⟩
  · right
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, s = {j + 1, j + 2} :=
      (by decide : ∀ s : Finset (Fin 3), s.card = 2 → ∃ j : Fin 3, s = {j + 1, j + 2}) s hcard
    exact ⟨j, rfl⟩
  · exfalso
    have h3 : s.card = Fintype.card (Fin 3) := by
      rw [Fintype.card_fin]
      omega
    exact hs.2 (Finset.eq_univ_of_card s h3)

/-- The cells of a space triangulated by the boundary of a triangle: three vertices and three
edges. -/
noncomputable def hollowTriangleCellEquiv :
    letI := (TriangulationB.ofHomeomorph hollowTriangle e).cwComplex
    Fin 3 ⊕ Fin 3 ≃ Σ n, Topology.RelCWComplex.cell (univ : Set X) n :=
  Equiv.ofBijective (Sum.elim (hollowTriangleVertexCell e) (hollowTriangleEdgeCell e)) (by
    constructor
    · rintro (v | j) (v' | j') h
      · have h2 : ({v} : Finset (Fin 3)) = {v'} := congrArg (hollowTriangleCellFace e) h
        rw [Finset.singleton_inj.1 h2]
      · exact absurd (congrArg Sigma.fst h) (by simp [hollowTriangleVertexCell,
          hollowTriangleEdgeCell])
      · exact absurd (congrArg Sigma.fst h) (by simp [hollowTriangleVertexCell,
          hollowTriangleEdgeCell])
      · have h2 : ({j + 1, j + 2} : Finset (Fin 3)) = {j' + 1, j' + 2} :=
          congrArg (hollowTriangleCellFace e) h
        have h3 : j = j' :=
          (by decide : ∀ j j' : Fin 3,
            ({j + 1, j + 2} : Finset (Fin 3)) = {j' + 1, j' + 2} → j = j') j j' h2
        rw [h3]
    · intro c
      rcases hollowTriangleCell_cases e c with ⟨v, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Sum.inl v, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩)

/-- The numbering of the cells sends the vertex `v` to its cell. -/
theorem hollowTriangleCellEquiv_inl (v : Fin 3) :
    hollowTriangleCellEquiv e (Sum.inl v) = hollowTriangleVertexCell e v := rfl

/-- The numbering of the cells sends the index `j` to the cell of the edge opposite to the
vertex `j`. -/
theorem hollowTriangleCellEquiv_inr (j : Fin 3) :
    hollowTriangleCellEquiv e (Sum.inr j) = hollowTriangleEdgeCell e j := rfl

/-- A sum over the cells of a space triangulated by the boundary of a triangle has six terms:
three vertices and three edges. -/
theorem finsum_hollowTriangleCell {M : Type*} [AddCommMonoid M] :
    letI := (TriangulationB.ofHomeomorph hollowTriangle e).cwComplex
    ∀ f : (Σ n, Topology.RelCWComplex.cell (univ : Set X) n) → M,
      ∑ᶠ c, f c =
        ∑ v, f (hollowTriangleVertexCell e v) + ∑ j, f (hollowTriangleEdgeCell e j) := by
  intro f
  rw [← finsum_comp_equiv (hollowTriangleCellEquiv e), finsum_eq_sum_of_fintype,
    Fintype.sum_sum_type]
  rfl

end Cells

end AbstractSimplicialComplex

namespace AbstractSimplicialComplex

open Manifold.FlatTorus Topology.CWComplex AlgebraicTopology

attribute [local instance] hollowTriangleCircleCW finite_hollowTriangleCircleCW

/-- The barycentre of a simplex of the triangulated circle which misses the vertex `j` and has
the vertex `j + 2`: its angle is `(j + 1) / 3` plus a third of the barycentric coordinate. -/
theorem hollowTriangleCircle_barycentre {s : Finset (Fin 3)} (hs : s ∈ hollowTriangle.faces)
    {j : Fin 3} (hj : j ∉ s) (hj2 : j + 2 ∈ s) :
    hollowTriangleCircle.barycentre s hs =
      angle ((((j + 1 : Fin 3) : ℕ) + ((s.card : ℝ))⁻¹) / 3) := by
  show hollowTriangleHomeomorph (hollowTriangleCircle.barycentreCoord s hs) = _
  rw [hollowTriangleHomeomorph_eq hj _ (TriangulationB.barycentre_mem_closedFace hs.1)]
  unfold hollowTriangleEdgeAngle
  show angle ((_ + (if j + 2 ∈ s then _ else 0)) / 3) = _
  rw [if_pos hj2]

/-- The path on the triangulated circle along the edge opposite to the vertex `j`, from the
midpoint of the edge to its end point, the vertex `j + 2`, as a singular simplex. -/
noncomputable def hollowTriangleHalfEdge (j : Fin 3) :
    C(stdSimplex ℝ (Fin 2), Manifold.FlatTorus 1) :=
  ⟨fun w => angle ((((j + 1 : Fin 3) : ℕ) + (1 + (w : Fin 2 → ℝ) 1) / 2) / 3),
    continuous_angle.comp ((continuous_const.add ((continuous_const.add
      ((continuous_apply 1).comp continuous_subtype_val)).div_const 2)).div_const 3)⟩

/-- The path `hollowTriangleHalfEdge j` starts at the barycentre of the edge opposite to `j`. -/
theorem hollowTriangleHalfEdge_vertex_zero (j : Fin 3) :
    hollowTriangleHalfEdge j (stdSimplex.vertex 0) =
      hollowTriangleCircle.barycentre {j + 1, j + 2} (pair_mem_hollowTriangle _ _) := by
  rw [hollowTriangleCircle_barycentre (j := j) _ (by revert j; decide) (by simp),
    Finset.card_pair (by revert j; decide)]
  show angle ((_ + (1 + (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1) / 2) / 3) = _
  norm_num

/-- The path `hollowTriangleHalfEdge j` ends at the vertex `j + 2`. -/
theorem hollowTriangleHalfEdge_vertex_one (j : Fin 3) :
    hollowTriangleHalfEdge j (stdSimplex.vertex 1) =
      hollowTriangleCircle.barycentre {j + 2} (hollowTriangle.singleton_mem _) := by
  rw [hollowTriangleCircle_barycentre (j := j) _ (by revert j; decide) (by simp),
    Finset.card_singleton]
  show angle ((_ + (1 + (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1) / 2) / 3) = _
  norm_num

/-- The path `hollowTriangleHalfEdge j` runs through points of angles between `1 / 6` and `1`. -/
theorem hollowTriangleHalfEdge_mem (j : Fin 3) (w : stdSimplex ℝ (Fin 2)) :
    hollowTriangleHalfEdge j w ∈ angle '' Icc (1 / 6 : ℝ) 1 := by
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · have h0 : (0 : ℝ) ≤ ((j + 1 : Fin 3) : ℕ) := Nat.cast_nonneg _
    have h1 : 0 ≤ (w : Fin 2 → ℝ) 1 := w.2.1 1
    linarith
  · have h0 : (((j + 1 : Fin 3) : ℕ) : ℝ) ≤ 2 := by
      have : ((j + 1 : Fin 3) : ℕ) ≤ 2 := by omega
      exact_mod_cast this
    have h1 : (w : Fin 2 → ℝ) 1 ≤ 1 := by
      have h := w.2.2
      rw [← h]
      exact Finset.single_le_sum (fun i _ => w.2.1 i) (Finset.mem_univ (1 : Fin 2))
    linarith

/-- The Euler chain of the triangulated circle formed by the three paths from the midpoint of an
edge to its end point in the direction of increasing angles; its points are the barycentres of
the simplices. -/
noncomputable def hollowTriangleEulerChain : EulerChain (Manifold.FlatTorus 1) where
  chain := ∑ j : Fin 3, simplexChain (hollowTriangleHalfEdge j)
  point c := hollowTriangleCircle.barycentre c.2.down.1 c.2.down.2.1
  point_mem c := TriangulationB.Simplex.barycentre_mem_openCell c.2.down
  d_chain := by
    rw [map_sum]
    simp only [d_simplexChain_one, hollowTriangleHalfEdge_vertex_zero,
      hollowTriangleHalfEdge_vertex_one]
    unfold signedCellSum
    rw [finsum_hollowTriangleCell hollowTriangleHomeomorph, Finset.sum_sub_distrib]
    have h0 : ∀ v : Fin 3,
        ((-1 : ℤ) ^ (hollowTriangleVertexCell hollowTriangleHomeomorph v).1) = 1 := fun _ => rfl
    have h1 : ∀ j : Fin 3,
        ((-1 : ℤ) ^ (hollowTriangleEdgeCell hollowTriangleHomeomorph j).1) = -1 := fun _ => rfl
    simp only [h0, h1, one_smul, neg_one_zsmul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (2 : Fin 3)) fun v : Fin 3 =>
      simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
        (hollowTriangleCircle.barycentre {v} (hollowTriangle.singleton_mem v)))

end AbstractSimplicialComplex
