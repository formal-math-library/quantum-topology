import Canon.Kontsevich.LoopExpansion.Proofs.Existence
import Canon.Kontsevich.LoopExpansion.Statements

/-!
# Proof: rationality of the higher loop parts

The parts with two or more loops are finite sums of graphs marked with rational functions whose
denominator is the Alexander polynomial.

## Main results

* `Kontsevich.exists_rational_loopPart_proved`
-/

open scoped Manifold
open Metric Jacobi

noncomputable section

namespace Kontsevich

open SkeinStructure.LoopExpansion (exists_rational_loopPart_of_isNormalized openIntegral_lowLoops)

/-- **Rationality of the higher loop parts**, proved.

Route: the argument of Kricker and of Garoufalidis and Kricker.  The results it cites are these.
(1) A knot is obtained from an unknot by surgery on unit-framed rings without linking round its
crossings.  In place of the surgery stands the value of the unknot with such rings, which paired
at the rings is that of the knot: `SkeinStructure.LoopExpansion.exists_ringedLink_circlesPairing`.
(2) The value of the Hopf link:
`SkeinStructure.LoopExpansion.openCircle_circleClass_hopfRing_rat`, and the paralleling formula of
Le and Murakami, here for the strands through an unknot:
`SkeinStructure.LoopExpansion.steps_ringBundleLeftMiddle`.  Together they give the value of a link
round an axis: `SkeinStructure.LoopExpansion.exists_axisSeries`.
(3) Formal Gaussian integration with the inverse of the equivariant linking matrix: the inverse is
`SkeinStructure.LoopExpansion.exists_propagator`, the graphs joined by it are
`SkeinStructure.LoopExpansion.totalValue_mem_loopGraphSpan_rationalMarks`, and
`SkeinStructure.LoopExpansion.exists_rational_of_linkingPresentation` applies both to the knot.
(4) The determinant of that matrix is the Alexander polynomial:
`SkeinStructure.LoopExpansion.laurentExp_eq_of_wheelWeights`.
(5) An associator with rational coefficients:
`SkeinStructure.LoopExpansion.exists_rationalAssociator`.
Departures: the invariance of the Århus integral under surgery is not used; that pairing the
rings gives the knot is proved on parenthesised diagrams.  In (4) the determinant is identified
through the part with one loop instead of a presentation matrix of the Alexander module.
That the logarithm is connected is `SkeinStructure.LoopExpansion.openIntegral_lowLoops`.
The knot is replaced by an isotopic Morse knot, which has the same integral and the same Alexander
polynomial (`Kontsevich.openIntegral_congr`,
`Alexander.isNormalizedAlexanderPolynomial_toSphere_congr`).
Catalogue: qt-thm-w-rationality-of-the-higher-loop-parts-of-the-kont -/
theorem exists_rational_loopPart_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component _ 0 (openIntegral K) = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (openIntegral K)) =
        ∑ n ∈ Finset.range (d + 1),
          GradedCompletion.component _ d
            (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) ∧
      (∃! A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) ∧
      ∀ A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A →
        ∀ n, 2 ≤ n → ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
          (∀ i, (M i).IsLoopGraph n) ∧
          (∀ i e, ∃ p : LaurentPolynomial ℚ,
            (M i).series e * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
                (PowerSeries.isUnit_exp ℂ).unit A =
              LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
                (PowerSeries.isUnit_exp ℂ).unit p) ∧
          ∀ d, GradedCompletion.component _ d
              (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
            ∑ i, ((M i).expand.1 d : OpenSpace ℂ) := by
  obtain ⟨K', hKK', hK⟩ := K.exists_isotopic_isMorse
  simp only [openIntegral_congr hKK', Alexander.isNormalizedAlexanderPolynomial_toSphere_congr hKK']
  obtain ⟨h0, hsum, -⟩ := openIntegral_lowLoops K' hK
  exact ⟨h0, hsum, Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K'.toSphere,
    fun _ hA _ hn => exists_rational_loopPart_of_isNormalized hK hA hn⟩

end Kontsevich

end
