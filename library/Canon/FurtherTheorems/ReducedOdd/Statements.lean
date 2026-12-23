/-
Reduced odd Khovanov homology is a link invariant: statement.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Diagram.Presents
import Canon.Khovanov.Odd.SignAssignment
import Canon.LinkPoly.UnnormalizedJones
import Canon.FurtherTheorems.ReducedOdd

/-!
# Reduced odd Khovanov homology

The reduced odd Khovanov homology of a link depends on no diagram, signs or component, two copies of
it make up the odd Khovanov homology, and its graded Euler characteristic is the Jones polynomial.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial

namespace FurtherTheorems.ReducedOdd

open OddKhovanov

/-- **Reduced odd Khovanov homology.**  Let `L` be an oriented link in the 3-sphere with at least
one component.  Then `L` has a diagram, and for every diagram `(D, o)` of `L` with any arrows `a`
there are sign assignments of both types.  For each of them the reduced groups `Khr'_{i,j}` of `D`
are finitely generated, only finitely many of them are non-zero, and:

1. They are an invariant of `L`.  For any diagram of a link isotopic to `L`, with any arrows and any
   sign assignment of either type, the groups of each bidegree are isomorphic.  They do not depend
   on a component either: if a point is marked on an arc `p`, of whatever component, the homology of
   the multiples of the circle through that point is the same.
2. The odd Khovanov homology `Kh'_{i,j}` is `Khr'_{i,j-1} ⊕ Khr'_{i,j+1}`.
3. Their graded Euler characteristic `∑ (-1) ^ i * rank Khr'_{i,j} * q ^ j` is the Jones polynomial
   `J` with `(q + q⁻¹) * J` the unnormalised Jones polynomial of `L`, computed from any diagram.

Catalogue: qt-thm-w-part-odd-khovanov-homology-1

See more: ors-odd-khovanov-homology p.7
Convention: `L` has a component, since for the empty link `Kh'` is one copy of ℤ and (2), as we formalise it, fails; the unnormalised Jones polynomial has the exact normalisation `(-1)^n₋ q^(n₊ - 2n₋) ⟨D⟩`, where the source allows a unit `± q^j`; the rank is `Module.finrank ℤ`. -/
theorem nonempty_reducedHomology_addEquiv_of_isDiagramOfSphere (n : ℕ) (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L → ∀ a : Arrows D,
      ((∃ ε, IsTypeXAssignment a ε) ∧ ∃ ε, IsTypeYAssignment a ε) ∧
      ∀ ε : Edge D → ℤˣ, IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε →
        ((∀ i j : ℤ, Module.Finite ℤ (reducedHomology ℤ D o a ε i j)) ∧
          {b : ℤ × ℤ | Nontrivial (reducedHomology ℤ D o a ε b.1 b.2)}.Finite) ∧
        (∀ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
          L.IsotopicB L' → ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' L' →
            ∀ (a' : Arrows D') (ε' : Edge D' → ℤˣ),
              IsTypeXAssignment a' ε' ∨ IsTypeYAssignment a' ε' → ∀ i j : ℤ,
                Nonempty (reducedHomology ℤ D o a ε i j ≃+ reducedHomology ℤ D' o' a' ε' i j)) ∧
        (∀ (p : D.Edge) (i j : ℤ),
          Nonempty (pointedHomology ℤ D o a ε p i j ≃+ reducedHomology ℤ D o a ε i j)) ∧
        (∀ i j : ℤ, Nonempty (homology ℤ D o a ε i j ≃+
          reducedHomology ℤ D o a ε i (j - 1) × reducedHomology ℤ D o a ε i (j + 1))) ∧
        ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' L → ∀ J : ℤ[T;T⁻¹],
          (T 1 + T (-1)) * J = LinkPoly.unnormalizedJones D' o' ↔
            J = Module.gradedEulerChar ℤ fun i j => reducedHomology ℤ D o a ε i j :=
  sorry

end FurtherTheorems.ReducedOdd
