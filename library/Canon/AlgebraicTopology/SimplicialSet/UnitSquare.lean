import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The square `Δ¹ × Δ¹`

The corners of `Δ¹ × Δ¹`, the edges between comparable corners and the two non-degenerate
`2`-simplices into which the diagonal cuts the square.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace SSet

/-- The corner `(i, j)` of the square `Δ¹ × Δ¹`. -/
def unitSquareVertex (i j : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- The edge of `Δ¹ × Δ¹` between two corners `(i, j) ≤ (k, l)`. -/
def unitSquareEdge (i j k l : Fin 2) (h₁ : i ≤ k := by decide) (h₂ : j ≤ l := by decide) :
    Edge (unitSquareVertex.{u} i j) (unitSquareVertex k l) :=
  Edge.mk (stdSimplex.edge 1 i k h₁, stdSimplex.edge 1 j l h₂)
    (Prod.ext (stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl)
      (stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl))
    (Prod.ext (stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl)
      (stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl))

/-- The half of `Δ¹ × Δ¹` through the corner `(i, j)`: the triangle `(0, 0), (i, j), (1, 1)`. -/
def unitSquareTriangle (i j : Fin 2) :
    Edge.CompStruct (unitSquareEdge.{u} 0 0 i j (Fin.zero_le _) (Fin.zero_le _))
      (unitSquareEdge i j 1 1 (Fin.le_last _) (Fin.le_last _)) (unitSquareEdge 0 0 1 1) :=
  Edge.CompStruct.mk
    (stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _),
      stdSimplex.triangle 0 j 1 (Fin.zero_le _) (Fin.le_last _))
    (Prod.ext (stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl)
      (stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl))
    (Prod.ext (stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl)
      (stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl))
    (Prod.ext (stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl)
      (stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl))

end SSet
