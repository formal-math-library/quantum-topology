/-
Integral expressions in composite fields at ordinary fields.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional

/-!
# Integral expressions at ordinary fields

An ordinary field is a finite sum of homogeneous fields with even parameters.  There a formal
functional has a value, and the value of an integral expression is the integral with the composite
fields of this field put in.

## Main results

* `FieldTheoryResults.BVBFV.sum_expressionValue_of_even`: the value at an ordinary field.
-/

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n k m d s : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}

/-- Even entries may be put in any order without a sign. -/
theorem negOnePow_matchingExponent_of_even {k' : ℕ} (π : Fin k' ≃ Fin k) {u : Fin k' → ℤ}
    (hu : ∀ b, Even (u b)) : (matchingExponent π u).negOnePow = 1 := by
  refine Int.negOnePow_even _ (Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero
    fun b _ => Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun b' _ => ?_)
  split_ifs
  · exact (hu b).mul_right _
  · exact Even.zero

/-- **The value of an integral expression at an ordinary field** `φ = x₁ + ⋯ + xₛ`, a sum of fields
with even parameters.  The sum over all lists of `k` of these fields is `k!` times the integral of
`L` with the composite fields of `φ` at its points: the composite field of the index `I a` is the
sum of the `xⱼ`, each with its share in `I a`. -/
theorem sum_expressionValue_of_even (oN : Manifold.Orientation (𝓡 n) N) (I : Fin k → WordKind ι)
    (place : Fin k → Fin m) (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)
    (c : Fin s → WordKind ι) (q : Fin s → ℕ) (x : ∀ j, KindForms n N aPart ((c j).inDegree (q j)))
    (heven : ∀ j, Even (compositeDegree n (c j).1 (c j).2.1.length - (q j : ℤ))) :
    ∑ f : Fin k → Fin s, expressionValue oN I place L (fun a => c (f a)) (fun a => q (f a))
        (fun a => x (f a)) =
      k.factorial * ∑ f : Fin k → Fin s, (∏ a, wordWeight n (I a).1 (I a).2.1.get (c (f a))) *
        placedValue oN place L (fun a => c (f a)) (fun a => q (f a)) fun a => x (f a) := by
  let R (f : Fin k → Fin s) : ℂ := (∏ a, wordWeight n (I a).1 (I a).2.1.get (c (f a))) *
    placedValue oN place L (fun a => c (f a)) (fun a => q (f a)) fun a => x (f a)
  have h (π : Fin k ≃ Fin k) (f : Fin k → Fin s) :
      (((matchingExponent π fun b => compositeDegree n (c (f b)).1 (c (f b)).2.1.length -
        (q (f b) : ℤ)).negOnePow : ℤˣ) : ℤ) *
      (∏ a, wordWeight n (I a).1 (I a).2.1.get (c (f (π.symm a)))) *
      placedValue oN place L (fun a => c (f (π.symm a))) (fun a => q (f (π.symm a)))
        (fun a => x (f (π.symm a))) = R (f ∘ π.symm) := by
    rw [negOnePow_matchingExponent_of_even π fun b => heven (f b), Units.val_one, Int.cast_one,
      one_mul]
    rfl
  have hR (π : Fin k ≃ Fin k) : ∑ f : Fin k → Fin s, R (f ∘ π.symm) = ∑ f, R f :=
    Equiv.sum_comp (π.arrowCongr (Equiv.refl (Fin s))) R
  simp only [expressionValue, h]
  rw [Finset.sum_comm]
  simp only [hR, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rfl

end FieldTheoryResults.BVBFV
