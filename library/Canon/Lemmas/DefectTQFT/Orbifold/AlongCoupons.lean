/-
Where the coupons of a ribbon graph along the dual of a triangulation are.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Picture
import Canon.Lemmas.Triangulation.FixedFacets

/-!
# Dual points and tetrahedra

The coupon of a tetrahedron, in a ribbon graph along the dual of a triangulation, is inside this
tetrahedron.

## Main results

* `DefectTQFT.IsAlongDual.chart_plaque_mem`
-/

open BordismB CategoryTheory RibbonGraphB Set TriangulationB

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {G : DGGPR.CobordismGraph (S := R) (S' := R') W}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3}

/-- **The coupons of a graph along the dual of a triangulation are inside their tetrahedra.** -/
theorem IsAlongDual.chart_plaque_mem (h : IsAlongDual t G line point) (hn : G.nhd.Nonempty)
    (c : Fin G.diagram.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    G.chart hn (G.diagram.plaque c q) ∈ t.toTriangulation.simplex (point c).1 := by
  obtain ⟨φ, r, -, hφ, -, -, hc, -⟩ := h
  have hx := (hc hn c q hq).1
  rw [← Simplex.range_toSingular_eq_simplex] at hx ⊢
  obtain ⟨x, hx⟩ := hx
  exact mem_of_eq_of_mem hx.symm (apply_mem_range_toSingular
    (exists_simplex_containing t.isOfClass finrank_euclideanSpace_fin) hφ (point c) x)

end DefectTQFT
