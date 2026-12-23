/-
The index formula for domains: the proof.
-/
import Canon.FloerAnalysis.IndexFormula.Statements
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula

/-!
# The index formula for domains: the proof

Every class of discs between generators has one Maslov index and a domain, and the formula holds
on a representative.

## Main statement

* `FloerAnalysis.existsUnique_isMaslovIndex_and_index_formula_proved`.
-/

open HeegaardFloer

namespace FloerAnalysis

/-- The index formula.

Route: `HeegaardFloer.DiagramClasses.existsUnique_hasClassMaslovIndex` gives the index and
`FloerAnalysis.exists_isDomain` the domain.  The formula is
`FloerAnalysis.PointedDiagram.maslovIndex_eq_measures`, that is
`FloerAnalysis.IND.index_formula_of_section` at the section of
`FloerAnalysis.RegionIndex.exists_quarticSection`.  This departs from Lipshitz's proof, which
computes the index of a curve in `Σ × [0, 1] × ℝ` by Riemann–Hurwitz and counts double points:
here `FloerAnalysis.IND.maslovIndex_eq` splits the index of a disc, for a field transverse to the
circles, into the winding of the self-incidence and that of the field;
`FloerAnalysis.IND.exists_hasWinding_selfIncidence` and
`FloerAnalysis.Index.eventually_sum_push_average` give the point measures from the first, and
`FloerAnalysis.IND.four_mul_winding_field` gives the Euler measure from the second. -/
theorem existsUnique_isMaslovIndex_and_index_formula_proved (D : PointedDiagram)
    (x y : D.Generator)
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) x.1 y.1) :
    (∃! μ : ℤ, HeegaardFloer.IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ) ∧
      (∃ f : D.Surface → ℤ, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f) ∧
      ∀ (μ : ℤ) (f : D.Surface → ℤ),
        HeegaardFloer.IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ →
        IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f →
          (μ : ℚ) = eulerMeasure (Set.range ∘ D.lower) (Set.range ∘ D.upper) f +
            pointMeasure (Set.range ∘ D.lower) (Set.range ∘ D.upper) f x.1 +
            pointMeasure (Set.range ∘ D.lower) (Set.range ∘ D.upper) f y.1 := by
  exact ⟨DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses φ, exists_isDomain φ,
    fun _ _ hμ hf => D.maslovIndex_eq_measures x y hμ hf⟩

end FloerAnalysis
