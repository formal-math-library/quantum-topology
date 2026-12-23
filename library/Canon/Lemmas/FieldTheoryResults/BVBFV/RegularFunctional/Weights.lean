/-
The parts of regular functionals on the lists of one weight.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional

/-!
# Regular functionals by weight

An integral expression vanishes on composite fields unless they have as many letters as its
multi-indices.  So a regular functional, cut down to the lists of one weight, is regular: the forms
of its expressions are cut down to lists of residual variables of one length.

## Main results

* `FieldTheoryResults.BVBFV.sum_length_eq_of_expressionValue_ne_zero`: the number of letters.
* `FieldTheoryResults.BVBFV.indicator_mem_regularFunctionals`: the part of one weight is regular.
-/

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The weight of residual variables followed by composite fields. -/
theorem listWeight_variableList (r : List ((Bool × ι × ρ) × ℝ)) {k : ℕ} (c : Fin k → WordKind ι)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    listWeight (variableList r (fun a => (c a).inDegree (q a)) β :
        List (compositeSpace n N ι ρ aPart deg).Point) =
      r.length + ∑ a, ((c a).2.1.length : ℤ) := by
  simp [listWeight, variableList, residualVariable, List.sum_ofFn, WordKind.inDegree,
    Function.comp_def]

/-- A formal function cut down to the lists of one weight is a formal function. -/
theorem indicator_mem_formalFunctions {F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hF : F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ) (w : ℤ) :
    (fun l => if listWeight l = w then F l else 0) ∈
      formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ := by
  obtain ⟨h₁, h₂, h₃⟩ := hF
  have hw (pre post : List (compositeSpace n N ι ρ aPart deg).Point)
      (i : (compositeSpace n N ι ρ aPart deg).Index) (v v') :
      listWeight (pre ++ ⟨i, v⟩ :: post) = listWeight (pre ++ ⟨i, v'⟩ :: post) := by
    simp [listWeight]
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [hw pre post i (v + v') v, hw pre post i v' v, h₁]
    split_ifs <;> simp
  · simp only [hw pre post i (c • v) v, h₂]
    split_ifs <;> simp
  · have h : listWeight (pre ++ x :: y :: post) = listWeight (pre ++ y :: x :: post) := by
      simp only [listWeight, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      ring
    simp only [h, h₃ pre post x y]
    split_ifs <;> simp

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **The number of letters**: an integral expression vanishes on fields whose words have not as
many letters together as its multi-indices. -/
theorem sum_length_eq_of_expressionValue_ne_zero {k m d : ℕ} {I : Fin k → WordKind ι}
    {place : Fin k → Fin m} {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} {k' : ℕ}
    {c : Fin k' → WordKind ι} {q : Fin k' → ℕ}
    {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    (h : expressionValue oN I place L c q β ≠ 0) :
    ∑ b, ((c b).2.1.length : ℤ) = ∑ a, ((I a).2.1.length : ℤ) := by
  classical
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hw := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hπ))
  rw [← Equiv.sum_comp π.symm]
  refine Finset.sum_congr rfl fun a ha => congrArg _ ?_
  by_contra hl
  refine hw a ha ?_
  unfold wordWeight
  split_ifs
  · rw [Finset.sum_eq_zero fun σ _ => if_neg fun he => hl ?_, mul_zero]
    rw [← he, List.length_ofFn]
  · rfl

/-- **The part of a regular functional on the lists of one weight is regular.** -/
theorem indicator_mem_regularFunctionals (w : ℤ)
    {H : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hH : H ∈ regularFunctionals ι ρ aPart deg oN) :
    (fun l => if listWeight l = w then H l else 0) ∈ regularFunctionals ι ρ aPart deg oN := by
  induction hH using Submodule.span_induction with
  | mem F h =>
    obtain ⟨E, k, m, d, I, place, L, hL, hF, h⟩ := h
    refine Submodule.subset_span
      ⟨fun r => if (r.length : ℤ) + ∑ a, ((I a).2.1.length : ℤ) = w then E r else 0, k, m, d, I,
        place, L, hL, indicator_mem_formalFunctions hF w, fun r k' c q β => ?_⟩
    by_cases h0 : expressionValue oN I place L c q β = 0
    · simp [h, h0]
    · beta_reduce
      rw [listWeight_variableList, sum_length_eq_of_expressionValue_ne_zero h0, h]
      split_ifs <;> simp
  | zero =>
    convert Submodule.zero_mem _ using 1
    ext l
    simp
  | add F G _ _ hF hG =>
    convert Submodule.add_mem _ hF hG using 1
    ext l
    simp only [Pi.add_apply]
    split_ifs <;> simp
  | smul a F _ hF =>
    convert Submodule.smul_mem _ a hF using 1
    ext l
    simp

end FieldTheoryResults.BVBFV
