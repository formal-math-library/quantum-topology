/-
Triangles of ordered triangulations.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.Triangulation.Purity

/-!
# Triangles of ordered triangulations

## Main results

* `DefectTQFT.exists_triangle`: every edge of a triangulated bordism lies in a triangle.
* `DefectTQFT.coordinates_triangleLine`: the barycentric coordinates of the points of the line
  through the barycentre of a triangle.
-/

open BordismB Set

namespace DefectTQFT

/-- **Every edge of a triangulated bordism lies in a triangle.** -/
theorem exists_triangle {X Y : ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')
    (e : t.toTriangulation.Simplex 1) : ∃ F : t.toTriangulation.Simplex 2, e.1 ⊆ F.1 := by
  obtain ⟨s, hs, hc, hes⟩ := t.isOfClass.exists_top_containing e.2.1
  obtain ⟨F, heF, hFs, hF⟩ := Finset.exists_subsuperset_card_eq hes
    (show e.1.card ≤ 3 by rw [e.2.2]; norm_num) (by rw [hc]; simp)
  exact ⟨⟨F, t.toTriangulation.complex.isRelLowerSet_faces.mem_of_le hs hFs
    (Finset.card_pos.1 (by rw [hF]; norm_num)), hF⟩, heF⟩

/-- **The coordinates of the line through the barycentre of a triangle** `a < b < c`: that of `a`
falls, that of `b` is constant and that of `c` grows. -/
theorem coordinates_triangleLine {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (s : T.Simplex 2) {u : ℝ} (hu : u ∈ Icc (-1 / 3 : ℝ) (1 / 3)) :
    coordinates T (triangleLine s u) = Pi.single (s.vertex 0) (1 / 3 - u) +
      Pi.single (s.vertex 1) (1 / 3) + Pi.single (s.vertex 2) (1 / 3 + u) := by
  have hcl : max (-1 / 3 : ℝ) (min (1 / 3) u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  have hi : ∀ i j : Fin 3, s.vertex i = s.vertex j ↔ i = j := fun i j =>
    (Finset.orderEmbOfFin s.1 s.2.2).injective.eq_iff
  funext v
  simp only [coordinates, triangleLine, TriangulationB.Simplex.toSingular, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply]
  by_cases hv : v ∈ s.1
  · obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = v := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
    refine (map_vertex_apply s _ j).trans ?_
    show (![1 / 3 - max (-1 / 3) (min (1 / 3) u), 1 / 3,
      1 / 3 + max (-1 / 3) (min (1 / 3) u)] : Fin 3 → ℝ) j = _
    rw [hcl]
    fin_cases j <;> simp [hi]
  · rw [map_vertex_apply_of_notMem s _ hv]
    have h : ∀ j, v ≠ s.vertex j := fun j h => hv (h ▸ Finset.orderEmbOfFin_mem s.1 s.2.2 j)
    simp [h]

end DefectTQFT
