/-
The Maslov index of a class of Whitney discs in terms of its domain: the statement.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain

/-!
# The index formula for domains

Lipshitz's formula: on a pointed Heegaard diagram the Maslov index of a class of Whitney discs
is read off from its domain alone, as the Euler measure plus the point measures at the two ends.

## Main statement

* `FloerAnalysis.existsUnique_isMaslovIndex_and_index_formula`.
-/

namespace FloerAnalysis

/-- The index formula.  For a pointed Heegaard diagram and two generators `x`, `y`, every class
`φ` of Whitney discs from `x` to `y` has exactly one Maslov index and has a domain, and this
index is `e(f) + n_x(f) + n_y(f)` for the domain `f`, where `e` is the Euler measure and `n_x`,
`n_y` are the point measures.

Catalogue: qt-thm-w-step-floer-index-formula
Convention: stated for every pointed diagram, without data for almost complex structures, which the formula does not involve; a domain is any function with the multiplicities of the class off the circles, and the identity is claimed for each. -/
theorem existsUnique_isMaslovIndex_and_index_formula (D : PointedDiagram) (x y : D.Generator)
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) x.1 y.1) :
    (∃! μ : ℤ, HeegaardFloer.IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ) ∧
      (∃ f : D.Surface → ℤ, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f) ∧
      ∀ (μ : ℤ) (f : D.Surface → ℤ),
        HeegaardFloer.IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ →
        IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f →
          (μ : ℚ) = eulerMeasure (Set.range ∘ D.lower) (Set.range ∘ D.upper) f +
            pointMeasure (Set.range ∘ D.lower) (Set.range ∘ D.upper) f x.1 +
            pointMeasure (Set.range ∘ D.lower) (Set.range ∘ D.upper) f y.1 :=
  sorry

end FloerAnalysis
