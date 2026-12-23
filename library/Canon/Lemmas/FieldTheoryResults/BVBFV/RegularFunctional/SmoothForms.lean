/-
Points without a field that cannot be integrated out of smooth forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.TestStates
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.ScaleLog
import Canon.Lemmas.FieldTheoryResults.BVBFV.PermutedFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.FreePoints

/-!
# Points without a field that cannot be integrated out of smooth forms

A point of a configuration that carries no field may be integrated out of the form of an expression.
The new form need not be smooth on the compactified configurations: on every closed manifold of
positive dimension there are expressions with smooth forms that are no combination of expressions
with smooth forms in which every point carries a field.

## Main results

* `FieldTheoryResults.BVBFV.mem_smoothSpan_of_mem_span`: combinations of expressions with smooth forms in
  which every point carries a field, as functions of their fields.
* `FieldTheoryResults.BVBFV.exists_isExpression_notMem_span`: **expressions that are none.**
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k m d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- An expression with a smooth form and a field at every point, as a function of its fields. -/
theorem expressionValue_mem_smoothSpan (I : Fin k → WordKind ι) {place : Fin k → Fin m}
    (hp : Surjective place) {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    (hL : IsSmoothOnCompactification L) {k' : ℕ} (c : Fin k' → WordKind ι) :
    expressionValue oN I place L c ∈ smoothSpan (aPart := aPart) oN c := by
  by_cases h : k' = k
  swap
  · have : IsEmpty (Fin k' ≃ Fin k) := ⟨fun π => h (by simpa using Fintype.card_congr π)⟩
    have h0 : expressionValue (aPart := aPart) oN I place L c = 0 :=
      funext fun q => funext fun β => Finset.sum_of_isEmpty _
    exact h0 ▸ Submodule.zero_mem _
  subst h
  have h1 : expressionValue (aPart := aPart) oN I place L c = ∑ π : Equiv.Perm (Fin k'),
      ((((permutationExponent π fun a =>
        compositeDegree n (c a).1 (c a).2.1.length).negOnePow : ℤˣ) : ℤ) *
          (∏ a, wordWeight n (I a).1 (I a).2.1.get (c (π.symm a))) : ℂ) •
        placedValue oN (place ∘ π) L c := by
    funext q β
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    exact (mul_right_comm _ _ _).trans ((congrArg (· * _)
      (placedValue_permutation (aPart := aPart) oN place L c π q β)).trans (mul_right_comm _ _ _))
  rw [h1]
  exact Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨m, d, _, L, hp.comp π.surjective, hL, rfl⟩)

/-- **Combinations of expressions with smooth forms in which every point carries a field**, as
functions of their fields. -/
theorem mem_smoothSpan_of_mem_span {F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hF : F ∈ Submodule.span ℂ {F | ∃ (E : List ((Bool × ι × ρ) × ℝ) → ℂ) (k m d : ℕ)
      (I : Fin k → WordKind ι) (place : Fin k → Fin m)
      (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ), Surjective place ∧
        IsSmoothOnCompactification L ∧ IsExpression oN E I place L F})
    (r : List ((Bool × ι × ρ) × ℝ)) (c : Fin k → WordKind ι) :
    (fun q β => F (variableList r (fun a => (c a).inDegree (q a)) β)) ∈
      smoothSpan (aPart := aPart) oN c := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨E, k', m, d, I, place, L, hp, hL, hF⟩ := hF
    convert Submodule.smul_mem _ (E r) (expressionValue_mem_smoothSpan I hp hL c) using 1
    exact funext fun q => funext fun β => hF.2 r c q β
  | zero => exact Submodule.zero_mem _
  | add F G _ _ hF hG => exact Submodule.add_mem _ hF hG
  | smul z F _ hF => exact Submodule.smul_mem _ z hF

/-- **A point without a field that cannot be integrated out of a smooth form**: on every closed
manifold of positive dimension there is an expression with a smooth form and a point without a field
that is no combination of expressions with smooth forms in which every point carries a field. -/
theorem exists_isExpression_notMem_span [Nontrivial ι] [Nonempty N]
    (oN : Manifold.Orientation (𝓡 n) N) (hn : n ≠ 0) (hA : IsClopen aPart) :
    ∃ (E : List ((Bool × ι × ρ) × ℝ) → ℂ) (k m d : ℕ) (I : Fin k → WordKind ι)
      (place : Fin k → Fin m) (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)
      (F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ),
      ¬ Surjective place ∧ IsSmoothOnCompactification L ∧ IsExpression oN E I place L F ∧
      F ∉ Submodule.span ℂ {F | ∃ (E : List ((Bool × ι × ρ) × ℝ) → ℂ) (k m d : ℕ)
        (I : Fin k → WordKind ι) (place : Fin k → Fin m)
        (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ), Surjective place ∧
          IsSmoothOnCompactification L ∧ IsExpression oN E I place L F} := by
  classical
  by_contra! hcon
  -- two fields of different letters against the scale of their points times its logarithm
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨x⟩ := ‹Nonempty N›
  obtain ⟨b, hb⟩ : ∃ b : Bool, x ∈ bif b then aPart else aPartᶜ := by
    by_cases hx : x ∈ aPart
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  let c : Fin 2 → WordKind ι := fun a => (b, ⟨[![i, j] a], List.cons_ne_nil _ _⟩)
  obtain ⟨γ, hγ, hmem'⟩ := exists_isFreeForm_notMem_smoothSpan oN hn hA (c := c) fun _ => hb
  obtain ⟨F, hF⟩ := exists_isExpression oN
    (E := fun l : List (compositeSpace n N ι ρ aPart deg).Point => if l = [] then 1 else 0)
    ⟨fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩
    (fun l ⟨x, hx, _⟩ => if_neg (List.ne_nil_of_mem hx)) c id hγ.isLogForm
  refine hmem' ?_
  have hmem : F ∈ regularFunctionals ι ρ aPart deg oN := by
    rw [regularFunctionals_eq_span]
    exact Submodule.subset_span ⟨_, _, _, _, _, _, _, surjective_id, hγ, hF⟩
  convert mem_smoothSpan_of_mem_span (Submodule.span_le.2 ?_ hmem) [] c using 1
  · have hi : Injective ![i, j] := by simpa [Injective, Fin.forall_fin_two] using ⟨hij, hij.symm⟩
    have hg : ∀ a, (c a).2.1.get = ![![i, j] a] := fun a => funext fun r => by
      rw [show r = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) r 0]
      rfl
    have hw : ∀ a x, wordWeight n (c a).1 (c a).2.1.get (c x) = if x = a then 1 else 0 :=
      fun a x => by
        rw [hg, wordWeight_singleton]
        simp [c, hi.eq_iff]
    refine funext fun q => funext fun β => Eq.symm ?_
    refine (hF.2 [] c q β).trans ((congrArg (· * _) (if_pos rfl)).trans ?_)
    simp only [one_mul, expressionValue, hw]
    rw [Fintype.sum_eq_single (Equiv.refl (Fin 2)) fun π hπ => ?_]
    · have h0 : matchingExponent (Equiv.refl (Fin 2)) (fun a =>
          compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun h => h.1.not_gt h.2
      simp [h0]
    · obtain ⟨a, ha⟩ : ∃ a, π.symm a ≠ a := by
        by_contra! h
        exact hπ (Equiv.ext fun a => (π.symm_apply_eq.1 (h a)).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha), mul_zero, zero_mul]
  · rintro G ⟨E, k, m, d, I, place, L, hL, hG⟩
    by_cases hp : Surjective place
    · exact Submodule.subset_span ⟨E, k, m, d, I, place, L, hp, hL, hG⟩
    · exact hcon E k m d I place L G hp hL hG

end FieldTheoryResults.BVBFV

end
