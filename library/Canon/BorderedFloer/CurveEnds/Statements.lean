/-
Degenerations of holomorphic strips of a bordered diagram to east infinity.
-/
import Canon.BorderedFloer.CurveEnds

/-!
# Degenerations to east infinity

For a generic admissible almost complex structure a moduli space of embedded curves of index one
is finite, and one of index two has an even number of ends of the four kinds that matter.
-/

namespace BorderedFloer

open AnalyticBorderedDiagram
open scoped Manifold

/-- **Degenerations of strips to east infinity.**  On a provincially admissible bordered diagram,
for a generic admissible almost complex structure, any two generators `x`, `y`, any class `B` with
multiplicities `n` and any sequence `ρs` of non-empty sets of Reeb chords that is strongly
boundary monotone from `x`: if the moduli space has expected dimension zero it is finite; if it
has expected dimension one, the two-story ends, the join curve ends, the odd shuffle curve ends
and the collisions of levels are finite in number and their total number is even.

Catalogue: qt-thm-w-step-degenerations-of-strips-to-east-infinity
See more: lot-bordered-heegaard-floer p.70 ; lot-bordered-heegaard-floer p.72
Convention: the expected dimension modulo translation is the embedded index less one; every function of multiplicities is allowed, those of no class having neither curves nor ends. -/
theorem finite_moduliSpace_and_even_ends {k : ℕ} {Z : PointedMatchedCircle k}
    (H : AnalyticBorderedDiagram Z) (hH : H.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun
        (J : ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a) =>
      ∀ (x y : {a : Set H.Surface // H.IsGenerator a}) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      (∀ ρ ∈ ρs, ρ.Nonempty) → IsStronglyBoundaryMonotone Z (H.occupied x) ρs →
        (H.embeddedIndex x y n ρs = 1 → (H.moduliSpace J x y n ρs).Finite) ∧
        (H.embeddedIndex x y n ρs = 2 →
          ((H.twoStoryEnds J x y n ρs).Finite ∧ (H.joinCurveEnds J x y n ρs).Finite ∧
            (H.oddShuffleEnds J x y n ρs).Finite ∧ (H.collisionEnds J x y n ρs).Finite) ∧
          Even ((H.twoStoryEnds J x y n ρs).ncard + (H.joinCurveEnds J x y n ρs).ncard +
            (H.oddShuffleEnds J x y n ρs).ncard + (H.collisionEnds J x y n ρs).ncard)) := sorry

end BorderedFloer
