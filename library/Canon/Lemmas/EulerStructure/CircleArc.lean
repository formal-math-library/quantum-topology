/-
Arcs as Euler chains of the circle, and their quotients.
-/
import Canon.Lemmas.CWComplex.CircleSubdivision
import Canon.Lemmas.EulerStructure.CircleValue

/-!
# Arcs as Euler chains of the circle

The circle `ℝ / ℤ` with one vertex and one edge has, for every point `t` of the open interval
`(0, 1)` and every integer `m`, the Euler chain given by the projection of the segment of the
line from `t` to `m`; its points are the vertex and the point `t` of the edge.  The quotient of
two of these chains, for `(s, m)` and `(t, n)`, is computed with the path along the edge from
`s` to `t`: it is the class of `H₁(S¹)` of winding number `m - n`.

## Main results

* `UnitAddCircle.arcEulerChain`: the Euler chain of the arc from `t` to `m`.
* `UnitAddCircle.isQuotient_arcEulerChain`: the quotient of the arc from `s` to `m` by the arc
  from `t` to `n` has winding number `m - n`.
-/

namespace UnitAddCircle

open Set CategoryTheory AlgebraicTopology Topology.CWComplex Topology.RelCWComplex

attribute [local instance] cwComplex finite_cwComplex

/-- The class of an integer is the point `0` of the circle. -/
theorem coe_intCast (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff _).2 ⟨m, by simp⟩

/-- The Euler chain of the circle with one vertex and one edge given by the projection of the
segment of the line from a point `t` of the open interval `(0, 1)` to an integer `m`.  Its
points are the vertex and the point `t` of the edge; the arc starts at the point of the edge and
ends at the vertex, after running through the projection of the segment from `t` to `m`. -/
noncomputable def arcEulerChain (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (m : ℤ) :
    EulerChain UnitAddCircle where
  chain := simplexChain (coeMap.comp (segment t m))
  point c := match c with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => (t : UnitAddCircle)
    | ⟨_ + 2, i⟩ => i.elim
  point_mem c := match c with
    | ⟨0, i⟩ => by rw [openCell_vertex]; rfl
    | ⟨1, i⟩ => by rw [openCell_edge]; exact coe_ne_zero_of_mem_Ioo ht
    | ⟨_ + 2, i⟩ => i.elim
  d_chain := by
    rw [signedCellSum_eq, d_simplexChain_one]
    simp only [ContinuousMap.comp_apply, segment_vertex_zero, segment_vertex_one, coeMap_apply,
      coe_intCast]

/-- **The quotient of two arcs.** The quotient of the Euler chain of the arc from `s` to the
integer `m` by the Euler chain of the arc from `t` to the integer `n` is the class of winding
number `m - n`: with the path along the edge from `s` to `t`, the cycle of the quotient is
homologous to the projection of the segment from `n` to `m`. -/
theorem isQuotient_arcEulerChain {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (m n : ℤ) :
    (arcEulerChain s hs m).IsQuotient (arcEulerChain t ht n) (homologyOneEquiv.symm (m - n)) := by
  -- the paths: constant in the vertex, along the edge from `s` to `t`
  let γ : (Σ k, cell (univ : Set UnitAddCircle) k) → C(stdSimplex ℝ (Fin 2), UnitAddCircle) :=
    fun c => match c with
      | ⟨0, _⟩ => ContinuousMap.const _ 0
      | ⟨1, _⟩ => coeMap.comp (segment s t)
      | ⟨_ + 2, i⟩ => i.elim
  have hc : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 1 0).hom
        ((arcEulerChain s hs m).chain - (arcEulerChain t ht n).chain +
          signedCellSum fun c => simplexChain (γ c)) = 0 := by
    rw [signedCellSum_eq]
    show ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 1 0).hom
        (simplexChain (coeMap.comp (segment s m)) - simplexChain (coeMap.comp (segment t n)) +
          (simplexChain (ContinuousMap.const _ 0) - simplexChain (coeMap.comp (segment s t)))) =
      0
    simp only [map_add, map_sub, d_simplexChain_one, ContinuousMap.comp_apply,
      ContinuousMap.const_apply, segment_vertex_zero, segment_vertex_one, coeMap_apply,
      coe_intCast]
    abel
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ hc
  refine ⟨γ, ?_, ?_, ?_, z, hz, ?_⟩
  · rintro ⟨_ | _ | k, i⟩
    · rintro _ ⟨w, rfl⟩
      rw [openCell_vertex]
      rfl
    · rw [eq_edge i]
      exact range_coeMap_comp_segment_subset hs ht
    · exact (isEmpty_cell_add_two k).elim i
  · rintro ⟨_ | _ | k, i⟩
    · rfl
    · show coeMap (segment s t (stdSimplex.vertex 0)) = (s : UnitAddCircle)
      rw [segment_vertex_zero, coeMap_apply]
    · exact (isEmpty_cell_add_two k).elim i
  · rintro ⟨_ | _ | k, i⟩
    · rfl
    · show coeMap (segment s t (stdSimplex.vertex 1)) = (t : UnitAddCircle)
      rw [segment_vertex_one, coeMap_apply]
    · exact (isEmpty_cell_add_two k).elim i
  · -- the loop from `n` to `m`
    obtain ⟨y, hy, hk⟩ := exists_cycles_coeMap_comp (segment n m) (m - n)
      (by rw [segment_vertex_zero, segment_vertex_one]; push_cast; ring)
    obtain ⟨w₂, hw₂⟩ := exists_d_eq_coeMap_triangle s t m
    obtain ⟨w₃, hw₃⟩ := exists_d_eq_coeMap_triangle t n m
    have h0 : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom
          (z - y) = 0 := by
      rw [Torsion.homologyπ_eq_zero_iff]
      refine ⟨w₂ + w₃ + simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 3)) 0), ?_⟩
      rw [map_add, map_add, hw₂, hw₃, ← simplexChain_const_one, map_sub, hz, hy, signedCellSum_eq]
      show _ = simplexChain (coeMap.comp (segment s m)) -
        simplexChain (coeMap.comp (segment t n)) +
          (simplexChain (ContinuousMap.const _ 0) - simplexChain (coeMap.comp (segment s t))) -
        simplexChain (coeMap.comp (segment n m))
      abel
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans ((LinearEquiv.eq_symm_apply _).2 hk)

end UnitAddCircle
