/-
The graded Euler characteristic of odd Khovanov homology: proof.
-/
import Canon.Khovanov.Odd.EulerCharacteristic.Statements
import Canon.Lemmas.Khovanov.Odd.DifferentialSquare
import Canon.Lemmas.Khovanov.Odd.EulerChar
import Canon.Lemmas.Khovanov.Odd.TypeAssignments

/-!
# Proof that odd Khovanov homology categorifies the Jones polynomial

The chain groups of the odd complex have the ranks of those of Khovanov's complex, and the Euler
characteristic of a complex of finitely generated abelian groups is that of its chain groups.
-/

open scoped Manifold LaurentPolynomial

namespace OddKhovanov

/-- **The graded Euler characteristic of odd Khovanov homology**, proved.

Route: anticommuting signs exist, the source's Lemma on the existence of edge assignments
(`OddKhovanov.exists_isAnticommuting`); they make the differential square to zero
(`KhovanovOdd.differential_comp_differential`), and every edge map has bidegree `(1, 0)`
(`KhovanovOdd.map_differential_chainPiece_le`).  The chains have the basis of enhanced states, so
the alternating sum of the ranks of the homology is the state sum of the Kauffman bracket
(`KhovanovOdd.gradedEulerChar_homology`), and the unnormalized Jones polynomial does not depend
on the diagram (`KhovanovOdd.unnormalizedJones_eq_of_isDiagramOfSphere`). Departure: the state
sum is read off the chain groups at once; the source reduces modulo two, to even Khovanov homology
and its Euler characteristic, and neither is used here. -/
theorem gradedEulerChar_eq_unnormalizedJones_proved (n : ℕ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o L) (a : Arrows D) :
    (∃ ε, IsAnticommuting a ε) ∧
      ∀ ε, IsAnticommuting a ε →
        differential ℤ a ε ∘ₗ differential ℤ a ε = 0 ∧
        (∀ i j : ℤ, (chainPiece ℤ D o i j).map (differential ℤ a ε) ≤
          chainPiece ℤ D o (i + 1) j) ∧
        (∀ i j : ℤ, Module.Finite ℤ (homology ℤ D o a ε i j)) ∧
        {p : ℤ × ℤ | Nontrivial (homology ℤ D o a ε p.1 p.2)}.Finite ∧
        ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' L →
          (Module.gradedEulerChar ℤ fun i j => homology ℤ D o a ε i j) =
            LinkPoly.unnormalizedJones D' o' := by
  refine ⟨exists_isAnticommuting a, fun ε hε => ?_⟩
  have hdd := KhovanovOdd.differential_comp_differential hε
  exact ⟨hdd, KhovanovOdd.map_differential_chainPiece_le o a ε,
    KhovanovOdd.finite_homology o a ε, KhovanovOdd.finite_setOf_nontrivial_homology o a ε,
    fun D' o' hD' => (KhovanovOdd.gradedEulerChar_homology o a ε hdd).trans
      (KhovanovOdd.unnormalizedJones_eq_of_isDiagramOfSphere hD hD')⟩

end OddKhovanov
