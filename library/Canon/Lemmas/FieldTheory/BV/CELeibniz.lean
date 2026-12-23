/-
The Chevalley–Eilenberg differential is a derivation.
-/
import Canon.Lemmas.FieldTheory.BV.CESquare
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets
import Canon.Lemmas.FieldTheory.BV.Insertion.Leibniz

/-!
# The Leibniz rule for the Chevalley–Eilenberg differential

The differential is the coderivation of the brackets, insertions of degree one, so it is a
derivation of the product.

## Main results

* `BVTheory.LInfinityTheory.ceDifferential_observableMul`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] {U : Set M} {p q : ℤ}

/-- **The Chevalley–Eilenberg differential is a derivation.** -/
theorem LInfinityTheory.ceDifferential_observableMul (T : LInfinityTheory n M) {A B : Jet T.bundle}
    (hA : IsClassicalObservable U p A) (hB : IsClassicalObservable U q B) :
    T.ceDifferential (observableMul A B) =
      observableMul (T.ceDifferential A) B +
        p.negOnePow • observableMul A (T.ceDifferential B) := by
  simp only [T.ceDifferential_eq_coderivation]
  rw [coderivation_observableMul T.isInsertion_bracket T.exists_compact_bracket hA hB, one_mul]

end BVTheory
