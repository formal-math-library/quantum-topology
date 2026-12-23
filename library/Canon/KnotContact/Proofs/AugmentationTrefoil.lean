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
import Canon.KnotContact.Proofs.AugmentationUnknot

/-!
# The proof of `KnotContact.aenv_rightTrefoil_proved`

## Main results

* `KnotContact.aenv_rightTrefoil_proved`
-/

noncomputable section

namespace KnotContact

open Polynomial
open scoped LaurentPolynomial Manifold

section Iterated

set_option maxSynthPendingDepth 4

/-- **The right-handed trefoil.** The coloured invariants, their Q-deformed A-polynomial and the
augmentation polynomial of every braid word that closes to the trefoil exist; at `U = 1`, `V = t²`
the augmentation polynomial at `λ ↦ t⁻¹ λ`, `μ ↦ t⁻² μ` is a non-zero constant times the
A-polynomial at `a = t⁻¹`.

Route: as in the source, both polynomials are computed and compared: the augmentation variety from
`σ³` on two strands by eliminating the cord (`KnotContact.isAugmentationPolynomial_trefoilWord`),
the A-polynomial from the recursion of least order of the Rosso-Jones sum for the coloured
invariants (`Homfly.SymColour.eq_trefoilSeq`,
`Homfly.SymColour.eq_of_isQDeformedAPolynomial_trefoilSeq`), then the substitution
(`Homfly.SymColour.exists_mul_eq_map_trefoilA`). Departures: the source takes its curve from the
leading large `N` limit of that sum, which it quotes and which is not used here; of the invariance
of knot contact homology under a change of braid, which the source quotes, only that of the
augmentation set is proved (`KnotContact.augmentationSet_eq_of_isClosure`), by Markov's theorem
(`Braid.equivalent_closures_iff_markovEquiv_proved`). -/
theorem aenv_rightTrefoil_proved (K : Type*) [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] (μ t : Kˣ)
    (hμ : (μ : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (ht : (t : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    (∃! P, Homfly.IsSymmetricColouredHomfly Knot.rightTrefoil P) ∧
      ∀ P, Homfly.IsSymmetricColouredHomfly Knot.rightTrefoil P →
      (∃ A, Homfly.IsQDeformedAPolynomial P A) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) Knot.rightTrefoil →
        (∃ Aug, IsAugmentationPolynomial n w Aug) ∧
        ∀ Aug, IsAugmentationPolynomial n w Aug →
        ∀ A, Homfly.IsQDeformedAPolynomial P A →
          ∃ (ε₁ ε₂ s : ℤˣ) (b₁ b₂ : ℤ) (m : Matrix (Fin 2) (Fin 2) ℤ),
            (m.det = 1 ∨ m.det = -1) ∧ ∃ c : K, c ≠ 0 ∧ ∃ k : ℤ,
              let left : K[T;T⁻¹] := MvPolynomial.aeval
                ![LaurentPolynomial.C (((ε₁ : ℤ) : K) * ((t ^ b₁ * μ ^ m 0 1 : Kˣ) : K)) *
                    LaurentPolynomial.T (m 0 0),
                  LaurentPolynomial.C (((ε₂ : ℤ) : K) * ((t ^ b₂ * μ ^ m 1 1 : Kˣ) : K)) *
                    LaurentPolynomial.T (m 1 0),
                  1, LaurentPolynomial.C ((t : K) ^ 2)] Aug
              let right : K[T;T⁻¹] := toLaurent ((A.map (mapRingHom
                (LaurentPolynomial.eval₂ (Int.castRingHom K) (t ^ (s : ℤ))))).map
                  (evalRingHom (μ : K)))
              left = LaurentPolynomial.C c * LaurentPolynomial.T k * right := by
  refine ⟨Homfly.SymColour.existsUnique_isSymmetricColouredHomfly_rightTrefoil, fun P hP => ?_⟩
  obtain rfl := Homfly.SymColour.eq_trefoilSeq hP
  refine ⟨⟨_, Homfly.SymColour.isQDeformedAPolynomial_trefoilSeq⟩, fun n w hw => ?_⟩
  have h3 : Braid.IsClosure (Braid.BraidGroup.mk 2 (FreeGroup.mk trefoilWord))
      Knot.rightTrefoil := by
    rw [mk_trefoilWord]
    exact Braid.ClosedBraid.isClosure_rightTrefoil
  have key := isAugmentationPolynomial_iff_of_isClosure hw h3
  refine ⟨⟨_, (key _).2 isAugmentationPolynomial_trefoilWord⟩, fun Aug hAug A hA => ?_⟩
  obtain ⟨r, hr, rfl⟩ := Homfly.SymColour.eq_of_isQDeformedAPolynomial_trefoilSeq hA
  have hne : (μ : K) ^ 2 ≠ (t : K) ^ 2 := fun h => by
    rw [hμ, ht, ← map_pow, ← map_pow] at h
    have h2 := congrArg (MvPolynomial.eval ![1, 2])
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K h)
    norm_num at h2
  obtain ⟨c, hc, heq⟩ := Homfly.SymColour.exists_mul_eq_map_trefoilA hne hr
  set p : Fin 4 → K[T;T⁻¹] := ![LaurentPolynomial.C ((t⁻¹ : Kˣ) : K) * LaurentPolynomial.T 1,
    LaurentPolynomial.C ((t⁻¹ : Kˣ) ^ 2 * μ : Kˣ), 1, LaurentPolynomial.C ((t : K) ^ 2)] with hp
  have hval : MvPolynomial.aeval p (trefoilPoly ℤ) =
      -Homfly.SymColour.trefoilCordPoly (p 0) (p 1) (p 3) := by
    rw [aeval_trefoilPoly, Homfly.SymColour.trefoilCordPoly, show p 2 = 1 from rfl]
    ring
  have hm : ![LaurentPolynomial.C ((((1 : ℤˣ) : ℤ) : K) *
        ((t ^ (-1 : ℤ) * μ ^ (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : Kˣ) : K)) *
      LaurentPolynomial.T ((1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0),
    LaurentPolynomial.C ((((1 : ℤˣ) : ℤ) : K) *
        ((t ^ (-2 : ℤ) * μ ^ (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : Kˣ) : K)) *
      LaurentPolynomial.T ((1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0),
    1, LaurentPolynomial.C ((t : K) ^ 2)] = p := by
    simp [hp, zpow_neg, inv_pow]
  have hs : t ^ (((-1 : ℤˣ) : ℤ)) = t⁻¹ := by simp
  rcases eq_trefoilPoly_or_eq_neg ((key _).1 hAug) with rfl | rfl
  · refine ⟨1, 1, -1, -1, -2, 1, Or.inl Matrix.det_one, -c, neg_ne_zero.2 hc, 0, ?_⟩
    intro left right
    simp only [left, right, hm, hs, hval, map_neg, LaurentPolynomial.T_zero, mul_one, neg_mul,
      neg_inj]
    exact heq
  · refine ⟨1, 1, -1, -1, -2, 1, Or.inl Matrix.det_one, c, hc, 0, ?_⟩
    intro left right
    simp only [left, right, hm, hs, map_neg, hval, neg_neg, LaurentPolynomial.T_zero, mul_one]
    exact heq

end Iterated

end KnotContact

end
