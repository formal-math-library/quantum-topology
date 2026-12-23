import Canon.Braid.Markov.Proofs
import Canon.KnotContact.Statements
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightValue
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilSubstitution
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilValue
import Canon.Lemmas.Homfly.SymmetricColoured.UnknotQDeformed
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.KnotContact.FigureEightAugmentation
import Canon.Lemmas.KnotContact.FigureEightSubstitution
import Canon.Lemmas.KnotContact.MarkovInvariance
import Canon.Lemmas.KnotContact.TrefoilAugmentation
import Canon.Lemmas.KnotContact.UnknotAugmentation

/-!
# The proof of `KnotContact.aenv_unknot_proved`

## Main results

* `KnotContact.aenv_unknot_proved`
-/

noncomputable section

namespace KnotContact

open Polynomial
open scoped LaurentPolynomial Manifold

section Iterated

-- the iterated Laurent and polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

/-- Words whose braids close to the same knot have the same augmentation set. -/
theorem augmentationSet_eq_of_isClosure {n n' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (h' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K) :
    augmentationSet n w = augmentationSet n' w' :=
  augmentationSet_eq_of_markovEquiv
    ((Braid.equivalent_closures_iff_markovEquiv_proved h.one_le h'.one_le _ _ K K h h').1
      ⟨rfl, Knot.Link.Equivalent.refl K⟩) ⟨h.one_le, h.sameCycle_toPerm⟩

/-- Words whose braids close to the same knot have the same augmentation polynomials. -/
theorem isAugmentationPolynomial_iff_of_isClosure {n n' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (h' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K)
    (A : MvPolynomial (Fin 4) ℤ) :
    IsAugmentationPolynomial n w A ↔ IsAugmentationPolynomial n' w' A := by
  have hw : IsKnotWord n w := ⟨h.one_le, h.sameCycle_toPerm⟩
  have hw' : IsKnotWord n' w' := ⟨h'.one_le, h'.sameCycle_toPerm⟩
  simp only [IsAugmentationPolynomial, augmentationSet_eq_of_isClosure h h', hw, hw']

/-- Words whose braids close to the same knot have the same sliced augmentation polynomials. -/
theorem isSlicedAugmentationPolynomial_iff_of_isClosure {n n' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (h' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K)
    (A : MvPolynomial (Fin 3) ℤ) :
    IsSlicedAugmentationPolynomial n w A ↔ IsSlicedAugmentationPolynomial n' w' A := by
  have hw : IsKnotWord n w := ⟨h.one_le, h.sameCycle_toPerm⟩
  have hw' : IsKnotWord n' w' := ⟨h'.one_le, h'.sameCycle_toPerm⟩
  simp only [IsSlicedAugmentationPolynomial, augmentationSet_eq_of_isClosure h h', hw, hw']

/-- **The unknot.** The Q-deformed A-polynomial `A` of the coloured invariants of the unknot
exists; every braid word that closes to the unknot has the augmentation polynomials
`± (U - λ - μ + λ μ V)`, and at `U = 1`, `V = a²`, `μ = x`, `λ = a⁻¹ y⁻¹` they are `A` times a unit.

Route: the recurrence relation of the page is `Homfly.SymColour.isRecursion_unknotRecursion`.  No
other one has a smaller order, so its classical limit is the Q-deformed A-polynomial
(`Homfly.SymColour.isQDeformedAPolynomial_unknot`), the only one up to a unit
(`Homfly.SymColour.exists_unit_eq_unknotAPoly`).  The augmentation variety is computed from the
braid with one strand (`KnotContact.augmentationSet_one`,
`KnotContact.purePart_augmentationSet_one`), as Ng does it for the differential graded algebra.  The
invariance of knot contact homology under a change of braid, which the source quotes, enters
through Markov's theorem (`Braid.equivalent_closures_iff_markovEquiv_proved`).  Departure: only the
invariance of the augmentation set is proved (`KnotContact.augmentationSet_eq_of_markovEquiv`),
by carrying augmentations across conjugations and stabilisations
(`KnotContact.Augments.conj`, `KnotContact.Augments.of_stab_pos`,
`KnotContact.Augments.of_stab_neg`), not that of the DGA up to stable tame isomorphism. -/
theorem aenv_unknot_proved :
    (∃ A, Homfly.IsQDeformedAPolynomial Homfly.symmetricUnknotValue A) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) Knot.unknot →
        (∃ Aug, IsAugmentationPolynomial n w Aug) ∧
        ∀ Aug, IsAugmentationPolynomial n w Aug →
          let P : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2 - MvPolynomial.X 0 - MvPolynomial.X 1 +
            MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3
          (Aug = P ∨ Aug = -P) ∧
          ∀ A, Homfly.IsQDeformedAPolynomial Homfly.symmetricUnknotValue A →
            let a : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.C
              (LaurentPolynomial.T 1))
            let a' : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.C
              (LaurentPolynomial.T (-1)))
            let x : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.T 1)
            ∃ u : (ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹])ˣ,
              MvPolynomial.aeval ![a' * LaurentPolynomial.T (-1), x, 1, a ^ 2] Aug =
                u * toLaurent (A.map (toLaurent (R := ℤ[T;T⁻¹]))) := by
  refine ⟨⟨_, Homfly.SymColour.isQDeformedAPolynomial_unknot⟩, fun n w hw => ?_⟩
  have hone : Braid.IsClosure (Braid.BraidGroup.mk 1 (FreeGroup.mk [])) Knot.unknot := by
    rw [← FreeGroup.one_eq_mk, map_one]
    exact Braid.ClosedBraid.isClosure_one_unknot
  have key := isAugmentationPolynomial_iff_of_isClosure hw hone
  refine ⟨⟨_, (key _).2 isAugmentationPolynomial_one⟩, fun Aug hAug => ?_⟩
  have hP := eq_unknotPoly_or_eq_neg ((key _).1 hAug)
  refine ⟨hP, fun A hA => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Homfly.SymColour.exists_unit_eq_unknotAPoly hA
  obtain ⟨v', hv'⟩ : IsUnit (LaurentPolynomial.C (toLaurent v) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) :=
    (hv.map toLaurent).map LaurentPolynomial.C
  obtain ⟨t, ht⟩ := LaurentPolynomial.isUnit_T (R := ℤ[T;T⁻¹][T;T⁻¹]) (-1)
  intro a a' x
  have haa : a * a' = 1 := by
    simp only [a, a']
    rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      map_one, map_one]
  have key2 : MvPolynomial.aeval ![a' * LaurentPolynomial.T (-1), x, 1, a ^ 2] (unknotPoly ℤ) =
      -(LaurentPolynomial.T (-1) *
        toLaurent (Homfly.SymColour.unknotAPoly.map (toLaurent (R := ℤ[T;T⁻¹])))) := by
    have hT : (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    simp [unknotPoly, Homfly.SymColour.unknotAPoly, a, a', x] at haa ⊢
    linear_combination (LaurentPolynomial.C (LaurentPolynomial.C (LaurentPolynomial.T 1)) *
      LaurentPolynomial.C (LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) * haa +
      (LaurentPolynomial.C (LaurentPolynomial.T 1) - 1) * hT
  have hmul : (toLaurent ((C v * Homfly.SymColour.unknotAPoly).map
      (toLaurent (R := ℤ[T;T⁻¹]))) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) =
      v' * toLaurent (Homfly.SymColour.unknotAPoly.map (toLaurent (R := ℤ[T;T⁻¹]))) := by
    rw [Polynomial.map_mul, map_C, map_mul, toLaurent_C, hv']
  rcases hP with hP | hP <;> rw [hP]
  · refine ⟨-(t * v'⁻¹), ?_⟩
    show MvPolynomial.aeval _ (unknotPoly ℤ) = _
    rw [key2, hmul, ← ht, Units.val_neg, Units.val_mul]
    simp [mul_assoc]
  · refine ⟨t * v'⁻¹, ?_⟩
    show MvPolynomial.aeval _ (-unknotPoly ℤ) = _
    rw [map_neg, key2, neg_neg, hmul, ← ht, Units.val_mul]
    simp [mul_assoc]

end Iterated

end KnotContact

end
