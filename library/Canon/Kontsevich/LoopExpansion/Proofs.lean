/-
The part with one loop of the Kontsevich integral and S-equivalence.
-/
import Canon.Kontsevich.LoopExpansion.Statements
import Canon.Kontsevich.LoopExpansion.Proofs.OneLoopSum
import Canon.Kontsevich.LoopExpansion.Proofs.Wheels
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.StatementNotions.LoopExpansion.AnyPosition

/-!
# Proof: the part with one loop depends on the S-equivalence class alone

The part with one loop is the logarithm of the series of Alexander–Conway weights of the
integral, which depends on the knot through its Alexander polynomial alone.

## Main results

* `Kontsevich.loopPart_one_eq_of_isSEquivalent_proved`
-/

open scoped Manifold
open Metric Jacobi LaurentPolynomial

noncomputable section

namespace Kontsevich

open LoopExpansion

/-- **The one-loop part depends only on the S-equivalence class**, proved.

Route: the symmetrization is bijective (`Jacobi.completedSymmetrization_bijective`); the relations
are homogeneous for the number of loops (`Jacobi.TangleDiagram.hasLoopDegree_swapSlots`,
`Jacobi.TangleDiagram.hasLoopDegree_ihxSwap`); S-equivalent Seifert matrices have polynomials
`det (V - t Vᵀ)` that differ by a power of `t` (`Matrix.IsSEquivalent.exists_seifertAlexander_eq`),
so the knots have one normalised Alexander polynomial
(`LoopExpansion.exists_common_normalizedAlexanderPolynomial`, through
`Knot.exists_det_seifert_eq_mapDomain`), and that polynomial gives the weights of both integrals
(`LoopExpansion.mk_conwayWeight_eq_alexander`,
`LoopExpansion.mk_conwayWeight_normalized_eq_alexander`), which determine the one-loop part
(`LoopExpansion.loopPart_one_eq_of_conwayWeights_eq`); the series of weights of the normalised
integral is multiplicative under connected sum, so its logarithm, read on wheels, is additive
(`SkeinStructure.LoopExpansion.loopPart_one_normalized_add`); the logarithms are connected and
without trees as both series are group-like with nothing in degree one
(`oneLoop_symmetrizationInverse`). All this is read on Morse knots isotopic to the given ones, which
have the same integrals (`Kontsevich.openIntegral_congr`, `Kontsevich.normalizedOpenIntegral_congr`)
and the same Alexander polynomials (`Alexander.isNormalizedAlexanderPolynomial_toSphere_congr`).
Departure: neither the theorem that the parts of Euler degree `n` are invariants of null-type `n`
nor the lemma that S-equivalent knots are joined by null moves (by theorems of Matveev and of Naik
and Stanford) is used: the invariance is read off the formula by the Alexander polynomial.
Catalogue: qt-thm-w-s-equivalence-invariance-of-the-loop-parts-of-th -/
theorem loopPart_one_eq_of_isSEquivalent_proved :
    Function.Bijective (completedSymmetrization ℂ) ∧
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ((∀ d, GradedCompletion.component _ d (GradedCompletion.log (openIntegral K)) =
          ∑ n ∈ Finset.range (d + 1),
            GradedCompletion.component _ d
              (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) ∧
        loopPart ℂ 0 (GradedCompletion.log (openIntegral K)) = 0) ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (normalizedOpenIntegral K)) =
          ∑ n ∈ Finset.range (d + 1),
            GradedCompletion.component _ d
              (loopPart ℂ n (GradedCompletion.log (normalizedOpenIntegral K)))) ∧
        loopPart ℂ 0 (GradedCompletion.log (normalizedOpenIntegral K)) = 0) ∧
    (∀ (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (r s : ℕ)
        (V : Matrix (Fin r) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ),
      Knot.IsSphereSeifertMatrix K.toSphere V → Knot.IsSphereSeifertMatrix K'.toSphere W →
      V.IsSEquivalent W →
        loopPart ℂ 1 (GradedCompletion.log (openIntegral K)) =
            loopPart ℂ 1 (GradedCompletion.log (openIntegral K')) ∧
          loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K)) =
            loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K'))) ∧
      ∀ K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        Knot.IsConnectedSum K₁ K₂ K →
          loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K)) =
            loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K₁)) +
              loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K₂)) := by
  have hone : ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (finalFramedIntegral L 0 1 : ChordDiagram.Space ℂ 1) = 0 := fun L => by
    rw [finalFramedIntegral_apply_one]
    simp
  refine ⟨completedSymmetrization_bijective ℂ, fun L => ?_, fun L L' r s V W hV hW h => ?_,
    fun K₁ K₂ K h => ?_⟩
  · obtain ⟨K, hLK, hK⟩ := L.exists_isotopic_isMorse
    obtain ⟨-, hs, hz, -⟩ := oneLoop_symmetrizationInverse (finalFramedIntegral_apply_zero K 0)
      (isComulSquare_finalFramedIntegral hK 0) (hone K)
    obtain ⟨hN0, hN⟩ := isComulSquare_finalFramedIntegral_mul_inverse hK
    obtain ⟨-, hs', hz', -⟩ :=
      oneLoop_symmetrizationInverse hN0 hN (finalFramedIntegral_mul_inverse_apply_one_eq_zero K)
    rw [openIntegral_congr hLK, normalizedOpenIntegral_congr hLK,
      SkeinStructure.openIntegral_eq K hK, SkeinStructure.normalizedOpenIntegral_eq K hK]
    exact ⟨⟨hs, hz⟩, hs', hz'⟩
  · obtain ⟨A, hA, hA'⟩ := exists_common_normalizedAlexanderPolynomial hV hW h
    obtain ⟨K, hLK, hK⟩ := L.exists_isotopic_isMorse
    obtain ⟨K', hLK', hK'⟩ := L'.exists_isotopic_isMorse
    rw [Alexander.isNormalizedAlexanderPolynomial_toSphere_congr hLK] at hA
    rw [Alexander.isNormalizedAlexanderPolynomial_toSphere_congr hLK'] at hA'
    simp only [openIntegral_congr hLK, openIntegral_congr hLK', normalizedOpenIntegral_congr hLK,
      normalizedOpenIntegral_congr hLK', SkeinStructure.openIntegral_eq _ hK,
      SkeinStructure.openIntegral_eq _ hK', SkeinStructure.normalizedOpenIntegral_eq _ hK,
      SkeinStructure.normalizedOpenIntegral_eq _ hK']
    constructor
    · exact loopPart_one_eq_of_conwayWeights_eq (finalFramedIntegral_apply_zero K 0)
        (isComulSquare_finalFramedIntegral hK 0) (hone K) (finalFramedIntegral_apply_zero K' 0)
        (isComulSquare_finalFramedIntegral hK' 0) (hone K')
        ((mk_conwayWeight_eq_alexander hK hA).trans (mk_conwayWeight_eq_alexander hK' hA').symm)
    · obtain ⟨hN0, hN⟩ := isComulSquare_finalFramedIntegral_mul_inverse hK
      obtain ⟨hN0', hN'⟩ := isComulSquare_finalFramedIntegral_mul_inverse hK'
      exact loopPart_one_eq_of_conwayWeights_eq hN0 hN
        (finalFramedIntegral_mul_inverse_apply_one_eq_zero K) hN0' hN'
        (finalFramedIntegral_mul_inverse_apply_one_eq_zero K')
        ((mk_conwayWeight_normalized_eq_alexander hK hA).trans
          (mk_conwayWeight_normalized_eq_alexander hK' hA').symm)
  · obtain ⟨M₁, i₁, h₁⟩ := K₁.exists_isotopic_isMorse
    obtain ⟨M₂, i₂, h₂⟩ := K₂.exists_isotopic_isMorse
    obtain ⟨M, i, hM⟩ := K.exists_isotopic_isMorse
    rw [normalizedOpenIntegral_congr i₁, normalizedOpenIntegral_congr i₂,
      normalizedOpenIntegral_congr i]
    exact SkeinStructure.LoopExpansion.loopPart_one_normalized_add h₁ h₂ hM (h.congr i₁ i₂ i)

end Kontsevich

end
