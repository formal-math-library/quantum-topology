/-
Odd and even Khovanov homology with rational coefficients: statement.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Khovanov.Odd.SignAssignment

/-!
# Odd and even Khovanov homology differ over the rationals

There is a link whose odd and even Khovanov homologies with rational coefficients are not
isomorphic as bigraded vector spaces.
-/

open scoped Manifold

namespace OddKhovanov

/-- **Odd and even Khovanov homology differ over `ℚ`.**

1. Every diagram, with any arrows, has signs that make every face anticommute; every oriented
   link in the 3-sphere has a diagram.
2. Over `ℚ` the two homologies are invariants of oriented links: diagrams of isotopic links have
   isomorphic even homology in every bidegree and, for any arrows and any signs that make every
   face anticommute, isomorphic odd homology in every bidegree.
3. There is an oriented link `L` in the 3-sphere whose two homologies are not isomorphic as
   bigraded vector spaces: on every diagram of `L`, for all arrows and all signs that make every
   face anticommute, in some bidegree they are not isomorphic.

Catalogue: qt-thm-w-odd-and-even-khovanov-homology-differ-over-the-r

First proved or stated (we believe): Ozsváth, Rasmussen, Szabó (2013), Odd Khovanov homology [difference over Q, trefoil example]; Khovanov (2000), A categorification of the Jones polynomial [invariance of the even theory].
See more: ors-odd-khovanov-homology p.3
Convention: odd homology is formed with any signs that make every square face anticommute, among them the assignments of types X and Y of the source; a bigraded isomorphism is one in every bidegree. -/
theorem exists_link_homology_rat_not_linearEquiv :
    (∀ (D : Diagram.PD) (a : Arrows D), ∃ ε, IsAnticommuting a ε) ∧
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
    (∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      L.IsotopicB L' → ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o L → D'.IsDiagramOfSphere o' L' →
          (∀ i j : ℤ,
            Nonempty (KhovanovB.homology ℚ D o i j ≃ₗ[ℚ] KhovanovB.homology ℚ D' o' i j)) ∧
          ∀ (a : Arrows D) (a' : Arrows D') (ε : Edge D → ℤˣ) (ε' : Edge D' → ℤˣ),
            IsAnticommuting a ε → IsAnticommuting a' ε' → ∀ i j : ℤ,
              Nonempty (homology ℚ D o a ε i j ≃ₗ[ℚ] homology ℚ D' o' a' ε' i j)) ∧
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L →
        ∀ (a : Arrows D) (ε : Edge D → ℤˣ), IsAnticommuting a ε →
          ∃ i j : ℤ, IsEmpty (homology ℚ D o a ε i j ≃ₗ[ℚ] KhovanovB.homology ℚ D o i j) :=
  sorry

end OddKhovanov
