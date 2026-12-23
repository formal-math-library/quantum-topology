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
import Canon.KnotContact.Proofs.AugmentationTrefoil

/-!
# Augmentation polynomials and Q-deformed A-polynomials: proofs

By Markov's theorem and the invariance of the augmentation set it is enough to treat one braid
word for each knot: the empty word on one strand for the unknot, `σ³` on two strands for the
right-handed trefoil, `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands for the figure-eight knot.
-/

noncomputable section

namespace KnotContact

open Polynomial
open scoped LaurentPolynomial Manifold

/-- **The figure-eight knot.** The coloured invariants, their Q-deformed A-polynomial, the sliced
augmentation polynomial of every braid word that closes to the knot and the reduced parts of both
exist; at `λ = L⁻¹ α⁻¹`, `μ = M`, `Q = α²` the reduced augmentation polynomial is the reduced
A-polynomial times a unit.

Route: as in the source, both polynomials are computed and compared. Augmentation side, quoted there
from Ng: the augmentation variety at `U = 1` is found from `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands by
eliminating the cords (`KnotContact.isSlicedAugmentationPolynomial_figureEightWord`). HOMFLY side:
in place of Kawagoe's double sum for the coloured invariants, which the source quotes, the
cyclotomic sum is proved (`Homfly.SymColour.eq_figureEightSeq`); in place of the recursion that a
program finds there, that of this sum (`Homfly.SymColour.figureEightSeq_recurrence`) is shown to
have the least order, and its limit is taken (`Homfly.SymColour.associated_figureEightCubic`). Then
comes the substitution (`KnotContact.exists_unit_aeval_figureEightPoly`).

Departure: of the invariance of knot contact homology under a change of braid, which the source
quotes, only that of the augmentation set is proved (`KnotContact.augmentationSet_eq_of_isClosure`),
by Markov's theorem (`Braid.equivalent_closures_iff_markovEquiv_proved`). -/
theorem aenv_figureEight_proved :
    (∃! P, Homfly.IsSymmetricColouredHomfly Knot.figureEight P) ∧
      ∀ P, Homfly.IsSymmetricColouredHomfly Knot.figureEight P →
      let Both : ℤ[T;T⁻¹][X][X] → Prop := fun p => 0 < p.natDegree ∧ ∃ j, 0 < (p.coeff j).natDegree
      let BothAug : MvPolynomial (Fin 3) ℤ → Prop := fun p => 0 < p.degreeOf 0 ∧ 0 < p.degreeOf 1
      (∃ A₀ A, Homfly.IsQDeformedAPolynomial P A₀ ∧ IsNontrivialPart Both A₀ A) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) Knot.figureEight →
        (∃ B₀ B, IsSlicedAugmentationPolynomial n w B₀ ∧ IsNontrivialPart BothAug B₀ B) ∧
        ∀ A₀ A B₀ B, Homfly.IsQDeformedAPolynomial P A₀ → IsNontrivialPart Both A₀ A →
          IsSlicedAugmentationPolynomial n w B₀ → IsNontrivialPart BothAug B₀ B →
          ∃ (ε₁ ε₂ : ℤˣ) (m : Matrix (Fin 2) (Fin 2) ℤ) (e₁ e₂ : ℤ), m.det ≠ 0 ∧
            let α : ℤ → ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := fun k =>
              LaurentPolynomial.C (LaurentPolynomial.C (LaurentPolynomial.T k))
            let M : ℤ → ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := fun k =>
              LaurentPolynomial.C (LaurentPolynomial.T k)
            ∃ u : (ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹])ˣ,
              MvPolynomial.aeval
                ![((ε₁ : ℤ) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) *
                    LaurentPolynomial.T (m 0 0) * M (m 0 1) * α e₁,
                  ((ε₂ : ℤ) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) *
                    LaurentPolynomial.T (m 1 0) * M (m 1 1) * α e₂,
                  α 2] B =
                u * toLaurent (A.map (toLaurent (R := ℤ[T;T⁻¹]))) := by
  -- as above, the iterated Laurent rings need one more step of pending instance search
  set_option maxSynthPendingDepth 4 in
  refine ⟨Homfly.SymColour.existsUnique_isSymmetricColouredHomfly_figureEight, fun P hP => ?_⟩
  obtain rfl := Homfly.SymColour.eq_figureEightSeq hP
  have hA₁ := Homfly.SymColour.isQDeformedAPolynomial_figureEightSeq
  refine ⟨⟨_, _, hA₁, Homfly.SymColour.figureEightA_reduces hA₁⟩, fun n w hw => ?_⟩
  have h4 : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk figureEightWord))
      Knot.figureEight := by
    rw [figureEightWord, Braid.ClosedBraid.mk_figureEightWord]
    exact Braid.ClosedBraid.isClosure_figureEight
  have key := isSlicedAugmentationPolynomial_iff_of_isClosure hw h4
  have hB₁ := isSlicedAugmentationPolynomial_figureEightWord
  refine ⟨⟨_, _, (key _).2 hB₁, figureEightPoly_reduces hB₁⟩,
    fun A₀ A B₀ B hA₀ hA hB₀ hB => ?_⟩
  obtain ⟨v, rfl⟩ := Homfly.SymColour.associated_figureEightCubic hA₀ hA.1 hA.2
  obtain ⟨v', rfl⟩ := associated_figureEightPoly ((key _).1 hB₀) hB.1 hB.2
  obtain ⟨u, hu⟩ := exists_unit_aeval_figureEightPoly
  refine ⟨1, 1, !![-1, 0; 0, 1], -1, 0, by simp [Matrix.det_fin_two], ?_⟩
  intro α M
  set p : Fin 3 → ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := ![LaurentPolynomial.T (-1) * α (-1), M 1, α 2] with hp
  have hpt : ![(((1 : ℤˣ) : ℤ) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) *
        LaurentPolynomial.T ((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0) *
        M ((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1) * α (-1),
      (((1 : ℤˣ) : ℤ) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) *
        LaurentPolynomial.T ((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0) *
        M ((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1) * α 0, α 2] = p := by
    simp [hp, α, M]
  obtain ⟨u', hu'⟩ : IsUnit (MvPolynomial.aeval p (v' : MvPolynomial (Fin 3) ℤ)) :=
    v'.isUnit.map (MvPolynomial.aeval p)
  obtain ⟨z, hz⟩ : IsUnit (toLaurent (((v : ℤ[T;T⁻¹][X][X])).map
      (toLaurent (R := ℤ[T;T⁻¹]))) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) :=
    (v.isUnit.map (mapRingHom (toLaurent (R := ℤ[T;T⁻¹])))).map toLaurent
  refine ⟨u * u' * z⁻¹, ?_⟩
  rw [hpt, map_mul, hu, ← hu', Polynomial.map_mul, map_mul, ← hz, Units.val_mul, Units.val_mul]
  rw [mul_comm (toLaurent _) (z : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹])]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  ac_rfl

end KnotContact
