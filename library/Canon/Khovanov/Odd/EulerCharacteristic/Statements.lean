/-
The graded Euler characteristic of odd Khovanov homology: statement.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Diagram.Presents
import Canon.Khovanov.Odd.SignAssignment
import Canon.LinkPoly.UnnormalizedJones

/-!
# Odd Khovanov homology categorifies the Jones polynomial

The alternating sum of the graded ranks of odd Khovanov homology is the unnormalised Jones
polynomial.
-/

open scoped Manifold LaurentPolynomial

namespace OddKhovanov

/-- **The graded Euler characteristic of odd Khovanov homology.**  Let `L` be an oriented link in
the 3-sphere, `(D, o)` a diagram of `L` and `a` arrows at its crossings.  There are signs on the
edges for which every square face anticommutes.  For any such signs the differential squares to
zero, keeps the quantum degree and raises the homological degree by one, every group
`Kh'^{i,j}` is finitely generated, only finitely many are non-zero, and
`∑ (-1) ^ i * q ^ j * rank Kh'^{i,j}` is the unnormalised Jones polynomial of `L`, computed from
any diagram `(D', o')` of `L`.

Catalogue: qt-thm-w-graded-euler-characteristic-of-odd-khovanov-homo

First proved or stated (we believe): Ozsváth, Rasmussen, Szabó (2013), Odd Khovanov homology.
See more: ors-odd-khovanov-homology p.7
Convention: the signs are any for which all faces anticommute, which includes both types of the source; the Jones polynomial has the exact normalisation `(-1)^n₋ q^(n₊ - 2n₋) ⟨D⟩`, where the source allows a unit `± q^j`; the rank is `Module.finrank ℤ`. -/
theorem gradedEulerChar_eq_unnormalizedJones (n : ℕ)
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
            LinkPoly.unnormalizedJones D' o' :=
  sorry

end OddKhovanov
