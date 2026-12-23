import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Basic

universe u

open CategoryTheory Simplicial

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Ambidexterity.Basic

open SSet

/-- The vertex `i` of `Δ[2]`. -/
def vertex (i : Fin 3) : (Δ[2] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

/-- The edge `i ⟶ j` of `Δ[2]` for `i ≤ j`. -/
def edge (i j : Fin 3) (h : i ≤ j) : Edge (vertex.{u} i) (vertex.{u} j) :=
  Edge.mk (stdSimplex.edge 2 i j h) (stdSimplex.obj₀Equiv.injective rfl)
    (stdSimplex.obj₀Equiv.injective rfl)

/-- The span `1 ← 0 → 2` of `Δ[2]`: apex the vertex `0`, legs the nondegenerate edges
`0 ⟶ 1` and `0 ⟶ 2`. A 1-morphism `1 ⟶ 2` of the correspondence 2-category.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.2.5 (b). -/
def spanΔ2 : Correspondence (Δ[2] : SSet.{u}) (vertex 1) (vertex 2) where
  apex := vertex 0
  left := edge 0 1 (by decide)
  right := edge 0 2 (by decide)

/-- The legs of `spanΔ2` are not identities: they are distinct 1-simplices of `Δ[2]`. -/
theorem spanΔ2_left_ne_right :
    (spanΔ2.{u}.left.edge : (Δ[2] : SSet.{u}) _⦋1⦌) ≠ spanΔ2.right.edge := by
  decide

end HT.Witnesses.AlgebraicTopology.Quasicategory.Ambidexterity.Basic

