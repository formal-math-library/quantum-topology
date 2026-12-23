/-
Regular functionals as integrals over products of configuration spaces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.ProductTerms
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.FreePoints

/-!
# Regular functionals of fields on the two parts of the boundary

The source integrates over the product of the configuration spaces of the two parts of the boundary,
with the fields `𝔸` at points of the first and the fields `𝔹` at points of the second part.  These
integrals have the same linear combinations as those over the configurations of all points of the
boundary numbered together.

## Main results

* `FieldTheoryResults.BVBFV.regularFunctionals_eq_span_product`: the regular functionals as combinations of
  integrals of smooth forms over products.
* `FieldTheoryResults.BVBFV.regularFunctionals_eq_span_parts`: **the regular functionals** with a field at
  every point.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- The points with a field first, and among them first those with a field of the first kind. -/
theorem exists_sorted_places {k m : ℕ} (place : Fin k → Fin m) {s : Fin k → Bool}
    (hs : ∀ a b, place a = place b → s a = s b) :
    ∃ (m₁ m₂ j : ℕ) (e : Fin (m₁ + m₂ + j) ≃ Fin m) (p : Fin k → Fin (m₁ + m₂)), Surjective p ∧
      (∀ a, (p a : ℕ) < m₁ ↔ s a = true) ∧ place = e ∘ fun a => (p a).castAdd j := by
  classical
  let P : Bool → Finset (Fin m) := fun b => (Finset.univ.filter fun a => s a = b).image place
  have hP : ∀ a b, place a ∈ P b ↔ s a = b := fun a b => by
    simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hc, h⟩ => hs c a h ▸ hc, fun h => ⟨a, h, rfl⟩⟩
  have hd : Disjoint (P true) (P false) := Finset.disjoint_left.2 fun i hi hi' => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi'
    exact Bool.false_ne_true ((Finset.mem_filter.1 ha).2.symm.trans ((hP a true).1 hi))
  let f : Fin ((P true).card + (P false).card) ≃ {i // i ∈ P true ∪ P false} :=
    finSumFinEquiv.symm.trans (((P true).equivFin.symm.sumCongr (P false).equivFin.symm).trans
      (Equiv.Finset.union _ _ hd))
  have hf : ∀ x, (f x : Fin m) ∈ P true ↔ (x : ℕ) < (P true).card := fun x => by
    refine x.addCases (fun i => ?_) fun i => ?_
    · simp [f]
    · exact iff_of_false (fun h => Finset.disjoint_left.1 hd h (by simp [f])) (by simp)
  have hmem : ∀ a, place a ∈ P true ∪ P false := fun a => by
    cases h : s a <;> simp [hP, h]
  refine ⟨_, _, Fintype.card {i // ¬i ∈ P true ∪ P false}, finSumFinEquiv.symm.trans
    ((f.sumCongr (Fintype.equivFin _).symm).trans (Equiv.sumCompl (· ∈ P true ∪ P false))),
    fun a => f.symm ⟨place a, hmem a⟩, fun x => ?_, fun a => ?_, funext fun a => by simp⟩
  · have hx := (f x).2
    rw [Finset.mem_union] at hx
    obtain ⟨a, ha⟩ : ∃ a, place a = f x := by
      rcases hx with h | h <;> obtain ⟨a, -, h⟩ := Finset.mem_image.1 h <;> exact ⟨a, h⟩
    exact ⟨a, f.symm_apply_eq.2 (Subtype.ext ha)⟩
  · rw [← hf, Equiv.apply_symm_apply, hP]

variable {n k m d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- An expression whose integrals with fields of its own kinds are finite sums. -/
theorem expressionValue_eq_finsetSum {J : Type} [Fintype J] {I : Fin k → WordKind ι}
    {place : Fin k → Fin m} {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} {m' : J → ℕ}
    {p : ∀ j, Fin k → Fin (m' j)}
    {L' : ∀ j, (Fin (m' j) → N) → PowerVector n (m' j) [⋀^Fin d]→L[ℝ] ℝ}
    (h : ∀ c : Fin k → WordKind ι, (∀ a, (c a).1 = (I a).1) → ∀ q β,
      placedValue (aPart := aPart) oN place L c q β = ∑ j, placedValue oN (p j) (L' j) c q β)
    {k' : ℕ} (c : Fin k' → WordKind ι) (q : Fin k' → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    expressionValue oN I place L c q β = ∑ j, expressionValue oN I (p j) (L' j) c q β := by
  simp only [expressionValue]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.mul_sum]
  by_cases hc : ∀ a, (c (π.symm a)).1 = (I a).1
  · rw [h _ hc]
  · push Not at hc
    obtain ⟨a, ha⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (wordWeight_eq_zero _ _ fun h => ha h.1)]
    simp

/-- **The regular functionals as integrals over products of configuration spaces**: the combinations
of expressions with points of the first part of the boundary, at which the fields `𝔸` sit, and
points of the second part, at which the fields `𝔹` sit, whose forms are smooth on the product of the
compactified configuration spaces of the two parts. -/
theorem regularFunctionals_eq_span_product (hA : IsClopen aPart) :
    regularFunctionals ι ρ aPart deg oN =
      Submodule.span ℂ {F | ∃ (E : List ((Bool × ι × ρ) × ℝ) → ℂ) (k m₁ m₂ d : ℕ)
        (I : Fin k → WordKind ι) (place : Fin k → Fin (m₁ + m₂))
        (L : (Fin m₁ → N) → (Fin m₂ → N) →
          (PowerVector n m₁ × PowerVector n m₂) [⋀^Fin d]→L[ℝ] ℝ),
        IsSmoothOnProduct aPart L ∧ (∀ a, (place a : ℕ) < m₁ ↔ (I a).1 = true) ∧
          IsExpression oN E I place (joinedForm aPart L) F} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro F ⟨E, k, m, d, I, place, L, hL, hF⟩
    by_cases h0 : F = 0
    · exact h0 ▸ Submodule.zero_mem _
    obtain ⟨E', hE, hE', hEr⟩ := hF.exists_residualFunction h0
    obtain ⟨J, _, m₁, m₂, p, L', hL', hp, h⟩ := exists_placedValue_product (ι := ι) (oN := oN) hA
      place (fun a => (I a).1) hL
    choose G hG using fun j : J => exists_isExpression oN hE hE' I (p j)
      (isLogForm_of_isSmoothOnCompactification (isSmoothOnCompactification_joinedForm hA (hL' j)))
    have hsum : F = ∑ j, G j := by
      refine eq_of_variableList hF.1 (Submodule.sum_mem _ fun j _ => (hG j).1)
        fun r k' c q β => ?_
      rw [hF.2, expressionValue_eq_finsetSum h, Finset.mul_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ =>
        ((hG j).2 r c q β).trans (congrArg (· * _) (hEr r)) |>.symm
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span
      ⟨_, k, m₁ j, m₂ j, d, I, p j, L' j, hL' j, hp j, hG j⟩
  · rintro F ⟨E, k, m₁, m₂, d, I, place, L, hL, -, hF⟩
    exact ⟨E, k, _, d, I, place, _, isSmoothOnCompactification_joinedForm hA hL, hF⟩

/-- Fields of different kinds at one point: their product vanishes. -/
theorem expressionValue_eq_zero {I : Fin k → WordKind ι} {place : Fin k → Fin m} {a b : Fin k}
    (hab : place a = place b) (hI : (I a).1 ≠ (I b).1)
    (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) {k' : ℕ} (c : Fin k' → WordKind ι)
    (q : Fin k' → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    expressionValue oN I place L c q β = 0 := by
  refine Finset.sum_eq_zero fun π _ => ?_
  by_cases hc : ∀ a, (c (π.symm a)).1 = (I a).1
  · refine mul_eq_zero_of_right _ (placedValue_eq_zero fun y => .inr ?_)
    by_cases h : y (place a) ∈ aPart ↔ (c (π.symm a)).1 = true
    · refine ⟨b, apply_eq_zero_of_side (fun a => β (π.symm a)) fun h' => hI ?_⟩
      rw [← hc a, ← hc b, Bool.eq_iff_iff, ← h, ← h', hab]
    · exact ⟨a, apply_eq_zero_of_side (fun a => β (π.symm a)) h⟩
  · obtain ⟨a, ha⟩ := not_forall.1 hc
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (wordWeight_eq_zero _ _ fun h => ha h.1)]
    simp

/-- **The regular functionals as the source writes them**: the combinations of expressions with some
points of the first part of the boundary, at which the fields `𝔸` sit, and some points of the second
part, at which the fields `𝔹` sit, a field at every point, whose forms are smooth on the
compactified configurations or left by integrating points out of such forms. -/
theorem regularFunctionals_eq_span_parts :
    regularFunctionals ι ρ aPart deg oN =
      Submodule.span ℂ {F | ∃ (E : List ((Bool × ι × ρ) × ℝ) → ℂ) (k m₁ m₂ d : ℕ)
        (I : Fin k → WordKind ι) (place : Fin k → Fin (m₁ + m₂))
        (L : (Fin (m₁ + m₂) → N) → PowerVector n (m₁ + m₂) [⋀^Fin d]→L[ℝ] ℝ),
        Surjective place ∧ (∀ a, (place a : ℕ) < m₁ ↔ (I a).1 = true) ∧ IsFreeForm oN L ∧
          IsExpression oN E I place L F} := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    ((Submodule.span_mono ?_).trans_eq regularFunctionals_eq_span.symm)
  · rintro F ⟨E, k, m, d, I, place, L, hL, hF⟩
    by_cases hs : ∀ a b, place a = place b → (I a).1 = (I b).1
    · obtain ⟨m₁, m₂, j, e, p, hp, hpI, rfl⟩ := exists_sorted_places place hs
      obtain ⟨κ, hκ, h⟩ := exists_smooth_placedValue_comp (ι := ι) (aPart := aPart) (oN := oN) e
        (fun a => (p a).castAdd j) hL
      obtain ⟨d', δ, hδ, h'⟩ := exists_placedValue_castAdd (ι := ι) (aPart := aPart) p j
        (IsFreeForm.smooth (oN := oN) hκ)
      refine Submodule.subset_span ⟨E, k, m₁, m₂, d', I, p, δ, hp, hpI, hδ, hF.1,
        fun r k' c q β => ?_⟩
      simp only [hF.2, expressionValue, h, h']
    · push Not at hs
      obtain ⟨a, b, hab, hI⟩ := hs
      rw [show F = 0 from eq_of_variableList hF.1 (Submodule.zero_mem _) fun r k' c q β => by
        rw [hF.2, expressionValue_eq_zero hab hI, mul_zero]; rfl]
      exact Submodule.zero_mem _
  · rintro F ⟨E, k, m₁, m₂, d, I, place, L, hp, -, hL, hF⟩
    exact ⟨E, k, _, d, I, place, L, hp, hL, hF⟩

end FieldTheoryResults.BVBFV

end
