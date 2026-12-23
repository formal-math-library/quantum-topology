/-
The resolved conifold as a toric Calabi–Yau threefold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricThreefold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# The resolved conifold

The total space of `O(-1) ⊕ O(-1)` over the projective line is the smooth toric Calabi–Yau
threefold of the unit square cut along a diagonal. Its only compact invariant curve is the zero
section.

## Main definitions

* `GromovWitten.resolvedConifold`: the two triangles.
* `GromovWitten.conifoldCurve`: the zero section as an oriented interior side.
-/

noncomputable section

namespace GromovWitten

/-- The vertices of the two triangles of the unit square on either side of the diagonal from
`(1, 0)` to `(0, 1)`. -/
def conifoldVertex : Fin 2 → Fin 3 → ℤ × ℤ :=
  ![![(0, 0), (1, 0), (0, 1)], ![(1, 1), (0, 1), (1, 0)]]

/-- The **resolved conifold**, the total space of `O(-1) ⊕ O(-1)` over `ℙ¹`
(`GromovWitten.exists_toricCharts_resolvedConifold`): the toric threefold of the unit square
`(0,0), (1,0), (1,1), (0,1)` cut along the diagonal from `(1, 0)` to `(0, 1)`. Its two charts, glued
by the monomials of the fan, make up this total space, with the zero section over the diagonal.

See more: aganagic-vafa-large-n-duality p.4
Convention: the threefold is given by its fan, as the triangulation at height one. -/
def resolvedConifold : ToricTriangulation where
  numTriangles := 2
  numTriangles_pos := Nat.two_pos
  vertex := conifoldVertex
  det_eq_one := by decide
  range_injective σ τ h := by
    have key : ∀ σ τ : Fin 2, (∀ i, ∃ j, conifoldVertex τ j = conifoldVertex σ i) → σ = τ := by
      decide
    exact key σ τ fun i => by
      have hi : conifoldVertex σ i ∈ Set.range (conifoldVertex σ) := ⟨i, rfl⟩
      simp only at h
      rw [h] at hi
      exact hi
  exists_height := ⟨fun p => if p = (0, 0) ∨ p = (1, 1) then 1 else 0, fun σ => by
    fin_cases σ
    · exact ⟨-1, -1, 1, by decide, by simp [conifoldVertex, Fin.forall_fin_succ]⟩
    · exact ⟨1, 1, -1, by decide, by simp [conifoldVertex, Fin.forall_fin_succ]⟩⟩

/-- The diagonal from `(1, 0)` to `(0, 1)` is the second side of both triangles, in opposite
directions. -/
theorem conifoldVertex_diagonal :
    conifoldVertex 0 1 = conifoldVertex 1 2 ∧ conifoldVertex 0 2 = conifoldVertex 1 1 :=
  ⟨rfl, rfl⟩

/-- The zero section `ℙ¹` of the resolved conifold, as the diagonal seen from the triangle at the
origin to the opposite triangle.  In the toric chart of either triangle the points of the zero
section are those at which the coordinates of both ends of this side vanish:
`SharedLemmasB.toricChart_mem_zeroSection_iff`.

See more: aganagic-vafa-large-n-duality p.4 -/
def conifoldCurve : resolvedConifold.InteriorSide :=
  ⟨((⟨0, Nat.two_pos⟩, 1), (⟨1, Nat.one_lt_two⟩, 1)), conifoldVertex_diagonal⟩

/-- The **class `d [ℙ¹]`** of curves of degree `d` in the resolved conifold.  The class of `ℙ¹`
generates the second homology group (`GopakumarVafa.secondHomology_resolvedConifold`).  Its
multiples are the classes of all curves (`GopakumarVafa.exists_eq_conifoldClass`), one for each `d`
(`GopakumarVafa.conifoldClass_injective`).

See more: fang-zong-topological-recursion-conifold p.10
See more: faber-pandharipande-hodge-integrals-gromov p.3
Convention: a class is written as its vector of charges, a linear relation among the rays. -/
def conifoldClass (d : ℕ) : ℤ × ℤ →₀ ℤ :=
  d • ToricTriangulation.curveClass conifoldCurve

end GromovWitten
