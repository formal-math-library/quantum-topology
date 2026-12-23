/-
The bracket with an observable is a derivation of the product.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Leibniz
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Basic

/-!
# The Leibniz rule for the bracket

The bracket with an observable with smooth first derivative is the coderivation of insertions,
hence a derivation of the product of all observables, of degree `p + 1`.

## Main results

* `BVTheory.LInfinityTheory.poissonBracket_observableMul`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

namespace LInfinityTheory

variable {T : LInfinityTheory n M} {U V : Set M} {p q r : ℤ} {A B C : Jet T.bundle}

/-- **The bracket with `A` is a derivation of the product.** -/
theorem poissonBracket_observableMul (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B)
    (hC : IsClassicalObservable V r C) :
    T.poissonBracket A (observableMul B C) =
      observableMul (T.poissonBracket A B) C +
        ((p + 1) * q).negOnePow • observableMul B (T.poissonBracket A C) := by
  have hW : ∀ {d : ℤ} {X : Jet T.bundle}, IsClassicalObservable V d X →
      IsClassicalObservable (U ∪ V) d X := fun hX =>
    isClassicalObservable_of_coeff fun j => observableTerms_mono subset_union_right (hX.coeff j)
  rw [poissonBracket_eq_coderivation hA hA2 (observableMul_mem hB hC),
    poissonBracket_eq_coderivation hA hA2 hB, poissonBracket_eq_coderivation hA hA2 hC]
  refine coderivation_observableMul (isInsertion_hamiltonianField hA hA2) (fun k => ?_) (hW hB)
    (hW hC)
  obtain ⟨K, hKU, hK, h⟩ := exists_compact_hamiltonianField hA hA2 k
  exact ⟨K, hKU.trans subset_union_left, hK, h⟩

end LInfinityTheory

end BVTheory
