import Canon.Kontsevich.LoopExpansion.Proofs.CrossingPairing
import Canon.Kontsevich.LoopExpansion.Proofs.LowLoops
import Canon.Kontsevich.LoopExpansion.Proofs.RingedRationality
import Canon.Kontsevich.LoopExpansion.Statements
import Canon.Lemmas.SkeinStructure.LoopExpansion.MarkedSpan
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.Associator
import Canon.Lemmas.StatementNotions.LoopExpansion.AnyPosition

/-!
# Proof: the loop expansion

A knot is an unknot among rings without linking, paired at the rings.  The unknot is the axis of
that link; the series round it marks the rings with Laurent polynomials in `e ^ x`, and pairing
the rings inverts the equivariant linking matrix, whose determinant is the Alexander polynomial.

## Main results

* `Kontsevich.exists_loopExpansion_proved`
* `SkeinStructure.LoopExpansion.exists_rational_loopPart_of_isNormalized`
-/

open scoped Manifold
open Metric Jacobi

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich

/-- The parts with two or more loops, over a normalised Alexander polynomial. -/
theorem exists_rational_loopPart_of_isNormalized
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    {A : LaurentPolynomial ℤ}
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
      (∀ i, (M i).IsLoopGraph n) ∧
      (∀ i e, ∃ p : LaurentPolynomial ℚ,
        (M i).series e * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit A =
          LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit p) ∧
      ∀ d, GradedCompletion.component _ d
          (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
        ∑ i, ((M i).expand.1 d : OpenSpace ℂ) := by
  obtain ⟨Φ, hΦ, h1, hsq, hcs⟩ := exists_rationalAssociator
  obtain ⟨D₀, hD₀⟩ := ParenthesizedDiagram.exists_presents
    (⟨K, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨m, D, L, a, hD, hL, hlk, ha, hpair⟩ :=
    exists_ringedLink_circlesPairing hD₀ hΦ h1 hcs
  exact exists_rational_of_ringedPairing hK hD₀ hD hL hlk hΦ h1 hsq hcs ha hpair hA hn

end SkeinStructure.LoopExpansion

namespace Kontsevich

open SkeinStructure.LoopExpansion (exists_rational_loopPart_of_isNormalized)

/-- **The loop expansion of the Kontsevich integral exists**, proved.

Route: the argument of Kricker and of Garoufalidis and Kricker.  The results it cites are these.
(1) A knot is obtained from an unknot by surgery on unit-framed rings without linking round its
crossings.  In place of the surgery stands the value of the unknot with such rings, which paired
at the rings is that of the knot: `SkeinStructure.LoopExpansion.exists_ringedLink_circlesPairing`.
(2) The value of the Hopf link, the kernel `Ω(x) · exp X` of the Wheeling theorem:
`SkeinStructure.LoopExpansion.openCircle_circleClass_hopfRing_rat`, and the paralleling formula of
Le and Murakami, here for the strands through an unknot:
`SkeinStructure.LoopExpansion.steps_ringBundleLeftMiddle`.  Together they write the link round the
unknot as a series marked with Laurent polynomials in `e ^ x`:
`SkeinStructure.LoopExpansion.edgesValue_axis`.
(3) Formal Gaussian integration with the inverse of the equivariant linking matrix: the inverse is
`SkeinStructure.LoopExpansion.exists_propagator`, the graphs joined by it are
`SkeinStructure.LoopExpansion.totalValue_mem_loopGraphSpan_rationalMarks`, and
`SkeinStructure.LoopExpansion.exists_rational_of_linkingPresentation` applies both to the knot.
The denominator, the Alexander polynomial, is `1` at `t = 1`
(`SkeinStructure.LoopExpansion.exists_polynomial_fraction_of_eval_one`).
(4) The part with one loop is the Alexander polynomial:
`Kontsevich.LoopExpansion.oneLoop_symmetrizationInverse` with
`Kontsevich.LoopExpansion.mk_conwayWeight_eq_alexander`.
(5) An associator with rational coefficients:
`SkeinStructure.LoopExpansion.exists_rationalAssociator`.
Departures: the invariance of the Århus integral under surgery is not used; that pairing the
rings gives the knot is proved on parenthesised diagrams, ring by ring, from (2).  The parts with
at most one loop are read off the Alexander–Conway weights
(`SkeinStructure.LoopExpansion.openIntegral_lowLoops`).  The knot is replaced by an isotopic Morse
knot, which has the same integral (`Kontsevich.openIntegral_congr`).
Catalogue: qt-thm-w-existence-of-the-loop-expansion-of-the-kontsevic -/
theorem exists_loopExpansion_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component _ 0 (openIntegral K) = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (openIntegral K)) =
        ∑ n ∈ Finset.range (d + 1),
          GradedCompletion.component _ d
            (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) ∧
      loopPart ℂ 0 (GradedCompletion.log (openIntegral K)) = 0 ∧
      (∃ g : PowerSeries ℚ, PowerSeries.constantCoeff g = 0 ∧ ∀ d,
        GradedCompletion.component _ d (loopPart ℂ 1 (GradedCompletion.log (openIntegral K))) =
          ((PowerSeries.coeff d g : ℚ) : ℂ) • wheel ℂ d) ∧
      ∀ n, 2 ≤ n → ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
        (∀ i, (M i).IsLoopGraph n) ∧
        (∀ i e, ∃ p q : Polynomial ℚ, q.eval 1 ≠ 0 ∧
          (M i).series e * Polynomial.aeval (PowerSeries.exp ℂ) q =
            Polynomial.aeval (PowerSeries.exp ℂ) p) ∧
        ∀ d, GradedCompletion.component _ d (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
          ∑ i, ((M i).expand.1 d : OpenSpace ℂ) := by
  obtain ⟨K', hKK', hK⟩ := K.exists_isotopic_isMorse
  rw [openIntegral_congr hKK']
  obtain ⟨h0, hsum, hzero, hone⟩ := SkeinStructure.LoopExpansion.openIntegral_lowLoops K' hK
  refine ⟨h0, hsum, hzero, hone, fun n hn => ?_⟩
  obtain ⟨A, hA, -⟩ :=
    Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K'.toSphere
  obtain ⟨r, M, hM, hMA, hval⟩ := exists_rational_loopPart_of_isNormalized hK hA hn
  refine ⟨r, M, hM, fun i e => ?_, hval⟩
  obtain ⟨p, hp⟩ := hMA i e
  exact SkeinStructure.LoopExpansion.exists_polynomial_fraction_of_eval_one hA.2.2 hp

end Kontsevich

end
