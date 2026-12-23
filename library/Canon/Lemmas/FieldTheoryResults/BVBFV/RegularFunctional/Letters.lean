/-
Integral expressions are symmetric in the letters of composite fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Formal
import Canon.Lemmas.FieldTheory.BVBFV.State.Distributional
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Sorting

/-!
# The letters of composite fields

The functional of an integral expression has the symmetry of composite fields in the letters of
their words: neighbouring letters are exchanged with the Koszul sign of the fields inserted there.

## Main results

* `FieldTheoryResults.BVBFV.expressionValue_swap`: the value on a field with exchanged letters.
* `FieldTheoryResults.BVBFV.IsExpression.isLetterSymmetric`: **the functional of an expression is symmetric in
  the letters.**
-/

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N} {k m d : ℕ} {I : Fin k → WordKind ι} {place : Fin k → Fin m}
  {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}

/-- The value of an expression on a word with exchanged letters. -/
theorem expressionValue_swap {k' : ℕ} {c c' : Fin k' → WordKind ι} {q : Fin k' → ℕ}
    {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    {β' : ∀ a, KindForms n N aPart ((c' a).inDegree (q a))} {e : Fin k'}
    {inA : Bool} {u v : List ι} {a b : ι}
    (hc : c e = (inA, ⟨u ++ a :: b :: v, by simp⟩))
    (hc' : c' e = (inA, ⟨u ++ b :: a :: v, by simp⟩))
    (h : ∀ f, f ≠ e → c f = c' f) (hβ : ∀ f, (β f).1 = (β' f).1) :
    expressionValue oN I place L c q β =
      koszulSign ℂ (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
        expressionValue oN I place L c' q β' := by
  have hside : ∀ f, compositeDegree n (c f).1 (c f).2.1.length =
      compositeDegree n (c' f).1 (c' f).2.1.length := fun f => by
    by_cases hf : f = e
    · subst hf
      rw [hc, hc']
      simp
    · rw [h f hf]
  rw [expressionValue, expressionValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hw : ∏ s, wordWeight n (I s).1 (I s).2.1.get (c (π.symm s)) =
      koszulSign ℂ (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
        ∏ s, wordWeight n (I s).1 (I s).2.1.get (c' (π.symm s)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (π e)),
      ← Finset.mul_prod_erase _ (fun s => wordWeight n (I s).1 (I s).2.1.get (c' (π.symm s)))
        (Finset.mem_univ (π e)), ← mul_assoc, Equiv.symm_apply_apply, hc, hc', wordWeight_swap]
    refine congrArg _ (Finset.prod_congr rfl fun s hs => ?_)
    rw [h _ fun he => (Finset.ne_of_mem_erase hs) (by rw [← he, Equiv.apply_symm_apply])]
  have hp : placedValue oN place L (fun a => c (π.symm a)) (fun a => q (π.symm a))
      (fun a => β (π.symm a)) = placedValue oN place L (fun a => c' (π.symm a))
        (fun a => q (π.symm a)) fun a => β' (π.symm a) := by
    simp only [placedValue, hside, hβ]
  rw [hw, hp]
  simp only [hside]
  ring

omit [T2Space N] [CompactSpace N] in
/-- Two words in front of some fields. -/
theorem exists_two_words {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) (inA : Bool)
    (J J' : {I : List ι // I ≠ []}) (p : ℕ)
    (α : sideForms n N (bif inA then aPart else aPartᶜ) p) (r : List ((Bool × ι × ρ) × ℝ)) :
    ∃ (c₁ c₂ : Fin (k + 1) → WordKind ι) (q' : Fin (k + 1) → ℕ)
      (β₁ : ∀ a, KindForms n N aPart ((c₁ a).inDegree (q' a)))
      (β₂ : ∀ a, KindForms n N aPart ((c₂ a).inDegree (q' a))),
      (variableList r (fun a => (c₁ a).inDegree (q' a)) β₁ =
          (r.map residualVariable ++ ⟨Sum.inr (inA, J, p), α⟩ ::
            List.ofFn fun a => ⟨Sum.inr ((c a).inDegree (q a)), β a⟩ :
              List (compositeSpace n N ι ρ aPart deg).Point)) ∧
      (variableList r (fun a => (c₂ a).inDegree (q' a)) β₂ =
          (r.map residualVariable ++ ⟨Sum.inr (inA, J', p), α⟩ ::
            List.ofFn fun a => ⟨Sum.inr ((c a).inDegree (q a)), β a⟩ :
              List (compositeSpace n N ι ρ aPart deg).Point)) ∧
      c₁ 0 = (inA, J) ∧ c₂ 0 = (inA, J') ∧ (∀ a, a ≠ 0 → c₁ a = c₂ a) ∧
        ∀ a, (β₁ a).1 = (β₂ a).1 :=
  ⟨Fin.cons (inA, J) c, Fin.cons (inA, J') c, Fin.cons p q,
    Fin.cons (α := fun a => KindForms n N aPart
      ((Fin.cons (α := fun _ => WordKind ι) (inA, J) c a).inDegree
        (Fin.cons (α := fun _ => ℕ) p q a))) α β,
    Fin.cons (α := fun a => KindForms n N aPart
      ((Fin.cons (α := fun _ => WordKind ι) (inA, J') c a).inDegree
        (Fin.cons (α := fun _ => ℕ) p q a))) α β,
    by rw [variableList, List.ofFn_succ]; rfl, by rw [variableList, List.ofFn_succ]; rfl, rfl, rfl,
    Fin.cases (fun h => absurd rfl h) fun _ _ => rfl, Fin.cases rfl fun _ => rfl⟩

/-- **The functional of an expression is symmetric in the letters of the composite fields.** -/
theorem IsExpression.isLetterSymmetric {E : List ((Bool × ι × ρ) × ℝ) → ℂ}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ} (h : IsExpression oN E I place L F) :
    IsLetterSymmetric F := by
  intro pre post inA u v a b q α
  obtain ⟨r, k', c, q', β, hp⟩ := exists_perm_variableList (pre ++ post)
  obtain ⟨s, hs⟩ := exists_const_perm_tail h.1 hp
  -- behind the residual coordinates, up to a factor that only the degree of the field affects
  obtain ⟨C, hC⟩ : ∃ C : ℤ → ℂ, ∀ x : (compositeSpace n N ι ρ aPart deg).Point,
      F (pre ++ x :: post) = C ((compositeSpace n N ι ρ aPart deg).degree x.1) *
        F (r.map residualVariable ++ x ::
          List.ofFn fun a => ⟨Sum.inr ((c a).inDegree (q' a)), β a⟩) := by
    refine ⟨fun t => koszulSign ℂ ((compositeSpace n N ι ρ aPart deg).listDegree pre) t *
      (s * koszulSign ℂ
        ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable)) t), fun x => ?_⟩
    rw [formalFunctionals_perm_cons h.1 pre post, formalFunctionals_perm_cons h.1 (r.map _),
      show F (x :: (pre ++ post)) = _ from hs [x], mul_assoc, mul_assoc,
      ← mul_assoc (koszulSign ℂ _ _) (koszulSign ℂ _ _), koszulSign_mul_self, one_mul]
    rfl
  obtain ⟨c₁, c₂, q₁, β₁, β₂, h₁, h₂, hc₁, hc₂, hc, hβ⟩ := exists_two_words (ρ := ρ) (deg := deg)
    c q' β inA ⟨u ++ a :: b :: v, by simp⟩ ⟨u ++ b :: a :: v, by simp⟩ q α r
  have hd : (compositeSpace n N ι ρ aPart deg).degree
      (Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q)) = (compositeSpace n N ι ρ aPart deg).degree
        (Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q)) := by
    simp [compositeSpace]
  rw [hC, hC, ← h₁, ← h₂, h.2, h.2, expressionValue_swap hc₁ hc₂ hc hβ, hd]
  ring

end FieldTheoryResults.BVBFV
