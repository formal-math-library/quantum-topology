/-
Functionals symmetric in the letters of composite fields as sums over words.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Interpolation
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualTensor

/-!
# Sums over the words of the fields

A functional of composite fields that is symmetric in the letters of each field is the sum of its
values at all words of the same lengths, weighted by the share of the permutations of letters that
lead from one word to the other.

## Main results

* `FieldTheoryResults.BVBFV.map_eq_sum_word`: the sum over the words of one field.
* `FieldTheoryResults.BVBFV.map_variableList_eq_sum_words`: **the sum over the words of all fields.**
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The weight of a word given as a list. -/
theorem wordWeight_get {inA : Bool} {m : ℕ} (K : Fin m → ι) (c : WordKind ι) :
    wordWeight n inA (List.ofFn K).get c = wordWeight n inA K c := by
  have key : ∀ (l : List ι) (m : ℕ) (K : Fin m → ι), l = List.ofFn K →
      wordWeight n inA l.get c = wordWeight n inA K c := by
    intro l m K h
    obtain rfl : l.length = m := by rw [h, List.length_ofFn]
    rw [List.ofFn_injective ((List.ofFn_get l).trans h)]
  exact key _ _ K rfl

/-- **A function symmetric in the letters**, in one field: the weighted sum over the words. -/
theorem map_eq_sum_word [Finite ι] {φ : List (boundarySpace n N ι aPart).Point → ℂ}
    (hφ : IsLetterSymmetric φ) (T : Finset {I : List ι // I ≠ []})
    (pre post : List (boundarySpace n N ι aPart).Point) (c : WordKind ι)
    (hT : ∀ J : {I : List ι // I ≠ []}, J.1.length = c.2.1.length → J ∈ T) {q : ℕ}
    (α : sideForms n N (bif c.1 then aPart else aPartᶜ) q) :
    φ (pre ++ ⟨Sum.inr (c.1, c.2, q), α⟩ :: post) =
      ∑ J : T, wordWeight n c.1 J.1.1.get c * φ (pre ++ ⟨Sum.inr (c.1, J.1, q), α⟩ :: post) := by
  classical
  obtain ⟨a, I⟩ := c
  obtain ⟨p, hp⟩ : ∃ p, I.1.length = p + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_iff.2 I.2)).symm⟩
  obtain ⟨f, rfl⟩ : ∃ f : Fin (p + 1) → ι, I = ⟨List.ofFn f, by simp⟩ :=
    ⟨fun i => I.1.get (i.cast hp.symm), Subtype.ext (List.ext_getElem (by simp [hp])
      fun i _ _ => by rw [List.getElem_ofFn]; rfl)⟩
  have := Fintype.ofFinite ι
  have h := map_eq_sum_wordWeight (φ := fun l => HahnSeries.C (φ l))
    (fun pre post inA u v a b q α => (congrArg HahnSeries.C (hφ pre post inA u v a b q α)).trans
      (by rw [map_mul, koszulSign, map_intCast]; rfl)) pre post f α
  simp only [← map_mul, ← map_sum] at h
  refine (HahnSeries.C_injective h).trans ?_
  refine Finset.sum_of_injOn
    (fun K : Fin (p + 1) → ι => (⟨⟨List.ofFn K, by simp⟩, hT _ (by simp)⟩ : T))
    (fun K _ K' _ h => List.ofFn_injective (congrArg (fun J : T => J.1.1) h))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun J _ hJ => ?_) fun K _ => ?_
  · refine mul_eq_zero_of_left (wordWeight_eq_zero _ _ fun hc => hJ ?_) _
    have hl : J.1.1.length = p + 1 := by simpa using hc.2.symm
    refine ⟨fun i => J.1.1.get (i.cast hl.symm), Finset.mem_coe.2 (Finset.mem_univ _),
      Subtype.ext (Subtype.ext (List.ext_getElem (by simp [hl]) fun i _ _ => ?_))⟩
    rw [List.getElem_ofFn]
    rfl
  · rw [wordWeight_get]

/-- The same in all fields of a list. -/
theorem map_eq_sum_words [Finite ι] {φ : List (boundarySpace n N ι aPart).Point → ℂ}
    (hφ : IsLetterSymmetric φ) (T : Finset {I : List ι // I ≠ []}) :
    ∀ {k : ℕ} (pre : List (boundarySpace n N ι aPart).Point) (c : Fin k → WordKind ι),
      (∀ a (J : {I : List ι // I ≠ []}), J.1.length = (c a).2.1.length → J ∈ T) →
      ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        φ (pre ++ variableList [] (fun a => (c a).inDegree (q a)) β) =
          ∑ J : Fin k → T, (∏ a, wordWeight n (c a).1 (J a).1.1.get (c a)) *
            φ (pre ++ variableList []
              (fun a => WordKind.inDegree ((c a).1, (J a).1) (q a)) β)
  | 0, pre, c, _, q, β => by simp [variableList]
  | k + 1, pre, c, hT, q, β => by
    have hcons : ∀ (c : Fin (k + 1) → WordKind ι)
        (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        (variableList [] (fun a => (c a).inDegree (q a)) β :
          List (boundarySpace n N ι aPart).Point) = ⟨Sum.inr ((c 0).1, (c 0).2, q 0), β 0⟩ ::
            variableList [] (fun a => (c a.succ).inDegree (q a.succ)) fun a => β a.succ :=
      fun c β => by
        simp only [variableList, List.map_nil, List.nil_append, List.ofFn_succ]
    rw [hcons, map_eq_sum_word hφ T pre _ (c 0) (hT 0) (β 0),
      ← (Fin.consEquiv fun _ => (T : Type)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ => ?_
    have h := map_eq_sum_words hφ T (pre ++ [⟨Sum.inr ((c 0).1, J.1, q 0), β 0⟩])
      (fun a => c a.succ) (fun a => hT a.succ) (fun a => q a.succ) fun a => β a.succ
    rw [List.append_assoc, List.singleton_append] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J' _ => ?_
    rw [Fin.prod_univ_succ, hcons (fun a => ((c a).1, _)), List.append_assoc,
      List.singleton_append, mul_assoc]
    rfl

/-- **A functional symmetric in the letters is the weighted sum over the words**, in the fields
behind some residual coordinates. -/
theorem map_variableList_eq_sum_words [Finite ι]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ} (hF : IsLetterSymmetric F)
    (T : Finset {I : List ι // I ≠ []}) (r : List ((Bool × ι × ρ) × ℝ)) {k : ℕ}
    (c : Fin k → WordKind ι)
    (hT : ∀ a (J : {I : List ι // I ≠ []}), J.1.length = (c a).2.1.length → J ∈ T)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    F (variableList r (fun a => (c a).inDegree (q a)) β) =
      ∑ J : Fin k → T, (∏ a, wordWeight n (c a).1 (J a).1.1.get (c a)) *
        F (variableList r (fun a => WordKind.inDegree ((c a).1, (J a).1) (q a)) β) := by
  have h := map_eq_sum_words (φ := fun l => F (r.map residualVariable ++ l.map fieldPoint))
    (fun pre post inA u v a b q α => by
      have h := hF (r.map residualVariable ++ pre.map fieldPoint) (post.map fieldPoint) inA u v a b
        q α
      simp only [List.append_assoc] at h
      simp only [List.map_append, List.map_cons]
      exact h) T [] c hT q β
  simp only [List.nil_append] at h
  simp only [variableList_eq_append r]
  exact h

end FieldTheoryResults.BVBFV
