/-
The functional of an integral expression is regular.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.PermutedFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional

/-!
# Integral expressions are regular

On composite fields of given words an integral expression in composite fields is a combination of
configuration integrals.

## Main results

* `FieldTheoryResults.BVBFV.isConfigurationSum_expressionValue`: its values on fields.
* `FieldTheoryResults.BVBFV.IsExpression.isConfigurationSum`: **its functional.**
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N} {k m d : ℕ} {I : Fin k → WordKind ι} {place : Fin k → Fin m}
  {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}

/-- The value of an expression on fields of given words is a combination of configuration
integrals. -/
theorem isConfigurationSum_expressionValue (hL : IsFreeForm oN L) {k' : ℕ}
    (c : Fin k' → WordKind ι) :
    IsConfigurationSum (aPart := aPart) oN c (expressionValue oN I place L c) := by
  by_cases hk : k' = k
  · subst hk
    refine isConfigurationSum_finsetSum Finset.univ fun π _ => ?_
    have h := (isConfigurationSum_placed (aPart := aPart) (place := place ∘ π) hL c).const_mul
      ((((permutationExponent π fun a =>
        compositeDegree n (c a).1 (c a).2.1.length).negOnePow : ℤˣ) : ℤ) *
          ∏ a, wordWeight n (I a).1 (I a).2.1.get (c (π.symm a)))
    refine (congrArg (IsConfigurationSum oN c) (funext fun q => funext fun β => ?_)).mp h
    rw [mul_right_comm, ← placedValue_permutation, mul_right_comm]
    rfl
  · have : IsEmpty (Fin k' ≃ Fin k) := ⟨fun π => hk (by simpa using Fintype.card_congr π)⟩
    refine (congrArg (IsConfigurationSum oN c) (funext fun q => funext fun β => ?_)).mp
      (isConfigurationSum_zero oN c)
    exact (Fintype.sum_empty _).symm

/-- **The functional of an integral expression is regular.** -/
theorem IsExpression.isConfigurationSum {E : List ((Bool × ι × ρ) × ℝ) → ℂ}
    (hL : IsFreeForm oN L) {F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (h : IsExpression oN E I place L F) (r : List ((Bool × ι × ρ) × ℝ)) {k' : ℕ}
    (c : Fin k' → WordKind ι) :
    IsConfigurationSum oN c fun q β => F (variableList r (fun a => (c a).inDegree (q a)) β) := by
  simp only [h.2 r c]
  exact (isConfigurationSum_expressionValue hL c).const_mul (E r)

end FieldTheoryResults.BVBFV
