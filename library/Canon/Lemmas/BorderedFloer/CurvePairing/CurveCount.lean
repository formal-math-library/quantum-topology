/-
The pairing of two words as one sum over classes of translations.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.LiftedClasses

/-!
# One sum over classes

A class of translations adds twice the fixed values if it has a common period, the product of
the ranks if not and the axes cross, and nothing else.  The sum over all classes is the dimension
of the homology of morphisms of the two words, and it can be read on the classes of any two lifted
curves freely homotopic to the curves of the words.

## Main definitions

* `BorderedFloer.CurvePairing.classRank`: what one class adds.

## Main statements

* `BorderedFloer.CurvePairing.finrank_morphismHomology_eq_finsum`: words with axes.
* `BorderedFloer.CurvePairing.finrank_morphismHomology_eq_finsum_of_isTurning`: turning words.
* `BorderedFloer.CurvePairing.finsum_classRank_eq`: the sum read on lifted curves.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurvePosition CurveUniqueness PuncturedTorus CurveFloer

variable {k k' : ℕ} {r r' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

open Classical in
/-- The share of a translation: twice the fixed values at a common period, otherwise the product
of the ranks if the translation is linked. -/
def classRank (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4) (Φ : GL (Fin r) (ZMod 2))
    (Φ' : GL (Fin r') (ZMod 2)) (Linked : FreeGroup (Fin 2) → Prop) (g : FreeGroup (Fin 2)) : ℕ :=
  if HasCommonPeriod w w' g then 2 * Module.finrank (ZMod 2) (periodicFixed w w' Φ Φ' g)
  else if Linked g then r * r' else 0

/-- Only finitely many classes meet a square of both words. -/
theorem finite_labelled_classes (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4) :
    {q : PeriodQuotient w w' | ∃ n m, periodClass w w' (label w w' n m) = q}.Finite := by
  refine Set.Finite.subset (Set.finite_range fun p : Fin (k + 1) × Fin (k' + 1) =>
    periodClass w w' (label w w' (p.1 : ℕ) (p.2 : ℕ))) ?_
  rintro _ ⟨n, m, rfl⟩
  refine ⟨(stepIdx k n, stepIdx k' m), ?_⟩
  simpa using periodClass_stepIdx (w := w) (w' := w') n m 0 0

/-- A common period belongs to the class. -/
theorem hasCommonPeriod_iff_of_class {g g' : FreeGroup (Fin 2)}
    (h : periodClass w w' g = periodClass w w' g') :
    HasCommonPeriod w w' g ↔ HasCommonPeriod w w' g' :=
  exists_congr fun a => exists_congr fun c => and_congr_right fun _ => commonPeriod_iff h a c

/-- Crossing axes have no common period. -/
theorem not_hasCommonPeriod_of_crosses {A : Axis (periodWord w)} {A' : Axis (periodWord w')}
    {g : FreeGroup (Fin 2)} (hg : Crosses A A' g) : ¬ HasCommonPeriod w w' g := by
  rintro ⟨a, c, ha, h⟩
  rcases ha.lt_or_gt with h' | h'
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
    refine not_crosses_of_fixed A A' (q := q) (c := -c) (by omega) ?_ hg
    rw [← hq, zpow_neg, zpow_neg, inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h'.le
    exact not_crosses_of_fixed A A' (q := q) (by omega) h hg

/-- The classes that add something are those with a property or with a common period. -/
theorem finsum_classRank (hw : IsReducedWord w) (hw' : IsReducedWord w')
    (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2)) (Linked : FreeGroup (Fin 2) → Prop)
    (hclass : ∀ g g', periodClass w w' g = periodClass w w' g' → Linked g → Linked g')
    (hlabel : ∀ g, Linked g → ∃ n m, label w w' n m = g)
    (hperiod : ∀ g, Linked g → ¬ HasCommonPeriod w w' g) :
    ∑ᶠ q : PeriodQuotient w w', classRank w w' Φ Φ' Linked q.out =
      Nat.card {q : PeriodQuotient w w' // ∃ g, periodClass w w' g = q ∧ Linked g} * (r * r') +
        2 * ∑ᶠ q : {q : PeriodQuotient w w' //
              ∃ g, periodClass w w' g = q ∧ HasCommonPeriod w w' g},
          Module.finrank (ZMod 2) (periodicFixed w w' Φ Φ' q.1.out) := by
  classical
  have hfin := finite_labelled_classes w w'
  set S := hfin.toFinset
  have hlinked : ∀ q : PeriodQuotient w w',
      Linked q.out ↔ ∃ g, periodClass w w' g = q ∧ Linked g :=
    fun q => ⟨fun h => ⟨_, Quotient.out_eq q, h⟩,
      fun ⟨g, hg, h⟩ => hclass g _ (hg.trans (Quotient.out_eq q).symm) h⟩
  have hcommon : ∀ q : PeriodQuotient w w',
      HasCommonPeriod w w' q.out ↔ ∃ g, periodClass w w' g = q ∧ HasCommonPeriod w w' g :=
    fun q => ⟨fun h => ⟨_, Quotient.out_eq q, h⟩,
      fun ⟨g, hg, h⟩ => (hasCommonPeriod_iff_of_class (hg.trans (Quotient.out_eq q).symm)).1 h⟩
  have hmem : ∀ q : PeriodQuotient w w',
      Linked q.out ∨ HasCommonPeriod w w' q.out → q ∈ S := fun q h => by
    obtain ⟨n, m, e⟩ : ∃ n m, label w w' n m = q.out :=
      h.elim (hlabel _) (exists_label_of_hasCommonPeriod hw hw')
    exact hfin.mem_toFinset.2 ⟨n, m, by rw [e]; exact Quotient.out_eq q⟩
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => hmem q (by
    rw [Function.mem_support, classRank] at hq
    by_contra hn
    push Not at hn
    rw [if_neg hn.2, if_neg hn.1] at hq
    exact hq rfl)]
  have hl : Nat.card {q : PeriodQuotient w w' // ∃ g, periodClass w w' g = q ∧ Linked g} =
      (S.filter fun q => Linked q.out).card := by
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)).trans
      (Nat.card_eq_finsetCard (S.filter fun q : PeriodQuotient w w' => Linked q.out))
    rw [Finset.mem_filter, ← hlinked]
    exact ⟨fun h => ⟨hmem q (Or.inl h), h⟩, fun h => h.2⟩
  rw [hl, finsum_subtype_eq_finsum_cond (f := fun q : PeriodQuotient w w' =>
    Module.finrank (ZMod 2) (periodicFixed w w' Φ Φ' q.out)),
    finsum_cond_eq_sum_of_cond_iff (t := S.filter fun q => HasCommonPeriod w w' q.out)
      _ fun {q} _ => by simpa [← hcommon] using fun h => hmem q (Or.inr h),
    Finset.card_filter, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : HasCommonPeriod w w' q.out
  · have hn : ¬ Linked q.out := fun e => hperiod _ e h
    simp [classRank, h, hn]
  · by_cases hg : Linked q.out <;> simp [classRank, h, hg]

/-- The pairing of two words with axes as one sum. -/
theorem finrank_morphismHomology_eq_finsum (hw : IsReducedWord w) (hw' : IsReducedWord w')
    (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2)) (A : Axis (periodWord w))
    (A' : Axis (periodWord w'))
    (N : TypeD (Fin (k + 1) × Fin r)) (hidem : ∀ x, N.idem x = ((w x.1).val : ZMod 2) + 1)
    (hδ : N.δ = wordArrows w Φ)
    (N' : TypeD (Fin (k' + 1) × Fin r')) (hidem' : ∀ x, N'.idem x = ((w' x.1).val : ZMod 2) + 1)
    (hδ' : N'.δ = wordArrows w' Φ') :
    Module.finrank (ZMod 2) (homology (morphismDiff N N')) =
      ∑ᶠ q : PeriodQuotient w w', classRank w w' Φ Φ' (Crosses A A') q.out := by
  rw [finsum_classRank hw hw' Φ Φ' _ (fun _ _ => crosses_of_periodClass_eq A A')
    (fun _ => exists_label_of_crosses A A' hw hw') fun _ => not_hasCommonPeriod_of_crosses]
  exact finrank_morphismHomology_classes Φ Φ' hw hw' A A' N hidem hδ N' hidem' hδ'

/-- The pairing with a turning word as one sum. -/
theorem finrank_morphismHomology_eq_finsum_of_isTurning (hw : IsReducedWord w)
    (hw' : IsReducedWord w') (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2))
    (h : IsTurning w ∨ IsTurning w')
    (N : TypeD (Fin (k + 1) × Fin r)) (hidem : ∀ x, N.idem x = ((w x.1).val : ZMod 2) + 1)
    (hδ : N.δ = wordArrows w Φ)
    (N' : TypeD (Fin (k' + 1) × Fin r')) (hidem' : ∀ x, N'.idem x = ((w' x.1).val : ZMod 2) + 1)
    (hδ' : N'.δ = wordArrows w' Φ') :
    Module.finrank (ZMod 2) (homology (morphismDiff N N')) =
      ∑ᶠ q : PeriodQuotient w w', classRank w w' Φ Φ' (fun _ => False) q.out := by
  rw [finsum_classRank hw hw' Φ Φ' (fun _ => False) (fun _ _ _ e => e) (fun _ e => e.elim)
    fun _ e => e.elim,
    finrank_morphismHomology_of_isTurning hw hw' Φ Φ' h N hidem hδ N' hidem' hδ']
  simp

/-- The sum over the classes of the words read on the classes of two lifted curves. -/
theorem finsum_classRank_eq {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ') {u v : FreeGroup (Fin 2)}
    (hu : L.period₁ = u * periodWord w * u⁻¹) (hv : L.period₂ = v * periodWord w' * v⁻¹)
    (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2)) (Linked : FreeGroup (Fin 2) → Prop)
    (F : DoubleCoset.Quotient (Subgroup.zpowers L.period₁ : Set (FreeGroup (Fin 2)))
      (Subgroup.zpowers L.period₂ : Set (FreeGroup (Fin 2))) → ℕ)
    (hF : ∀ g, F (DoubleCoset.mk _ _ (u * g * v⁻¹)) = classRank w w' Φ Φ' Linked g) :
    ∑ᶠ q : PeriodQuotient w w', classRank w w' Φ Φ' Linked q.out = ∑ᶠ q, F q := by
  rw [← finsum_comp_equiv (classEquiv L hu hv)]
  refine finsum_congr fun q => ?_
  rw [← hF q.out, ← classEquiv_periodClass L hu hv]
  exact congrArg F (congrArg _ (Quotient.out_eq q))

end BorderedFloer.CurvePairing
