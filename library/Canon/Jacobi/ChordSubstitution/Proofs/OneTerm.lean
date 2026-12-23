/-
Poirier's comparison on the quotient by the one-term relation: the proof.
-/
import Canon.Jacobi.ChordSubstitution.Proofs.Anomaly
import Canon.Lemmas.Jacobi.ChordSubstitution.DescentComparison
import Canon.Lemmas.Knot.MorsePosition

/-!
# Poirier's comparison: proof

* `Jacobi.anomalyCorrectedSeries_eq_chordSubstitution_proved`
-/

open scoped Manifold

open StatementNotions

-- The statements are elaborated with `ℝ³` charted over itself and with `ℂ` a normed ring as a
-- field; the imports of the proof offer other paths to both.
attribute [local instance 2000] chartedSpaceSelf
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace Jacobi

/-- **Poirier's comparison**, for `Jacobi.anomalyCorrectedSeries_eq_chordSubstitution`.

Route: departs from the published proof, which takes limits of configuration space integrals of
tangles and ends with Lescop's theorem on the uniqueness of the Kontsevich integral. Of the results
that it cites, the isotopy invariance of the corrected series, due to Bott and Taubes and to
Altschuler and Freidel, is `Jacobi.anomalyCorrectedSeries_congr_of_isotopicB`, from the change of
the series along an isotopy, `Jacobi.Invariance.knotConfigurationSeries_eq_exp_mul`; the invariance
of the framed Kontsevich integral is `Kontsevich.finalFramedIntegral_eq_of_isotopic`; and the
theorem of Le and Murakami that every associator computes it, here on closed braids, is
`Kontsevich.framedLinkIntegral_eq_closurePerm`. In the place of the limits of tangles: knots in thin
rings around an unknot realise every closed braid (`Jacobi.ThinRing.exists_ring_family`), and their
series tends to the closure of a holonomy of moving points in the plane times the series of the
unknot (`Jacobi.ThinRing.exists_ring_limit`). The holonomy does not change across a triangle of
distinct feet (`Jacobi.Strands.segment_mul_segment_of_triangle`), as by IHX and STU the ends of its
pieces cancel up to the commutators at their crossings (`Jacobi.Strands.crossingIdentity`). So the
series at the collision of three points satisfies the pentagon and the hexagon
(`Jacobi.Strands.pentagon_associatorSeries`, `Jacobi.Strands.hexagon_associatorSeries`), and the
half turns of neighbouring points are conjugates of the images of the generators of the braid group
(`Jacobi.Strands.turnLetter_conj`). In the place of Lescop's theorem: a solution of these equations
is the image of an associator under a substitution for chords
(`StrandChord.exists_isAssociator_subst_eq`). With the Kontsevich integral of a closed braid
(`Jacobi.exists_kontsevich_closedBraid`) and the closures to the unknot of the trivial braid and of
one crossing (`Jacobi.eq_inverse_zigzag_of_crossing_values`) this gives the anomaly and the
comparison (`Jacobi.exists_comparison_of_polygon_limit`), which descends to the series modulo the
one-term relation (`Jacobi.oneTerm_comparison_of_comparison`). The substitution of a series exists
by `Jacobi.exists_isPerChordSubstitution`, the isotopy to a Morse knot by
`Knot.Link.exists_isotopic_isMorse`. -/
theorem anomalyCorrectedSeries_eq_chordSubstitution_proved :
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse) ∧
    (∀ β : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℂ β → ∃! Φ, IsPerChordSubstitution ℂ β Φ) ∧
    (∃ ψ : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) →
        (((n : ℕ) → ClosedSpace.FIQuotient ℂ n) →ₗ[ℂ] ((n : ℕ) → ClosedSpace.FIQuotient ℂ n)),
      (∀ (β : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk))
        (hβ : IsTwoLegged ℂ β),
        Function.Bijective (ψ β) ∧
        (∀ N x, (∀ d < N, x d = 0) → (∀ d < N, ψ β x d = 0) ∧ ψ β x N = x N) ∧
        ((∀ i, 2 ≤ i → GradedCompletion.component
            (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) i β = 0) →
          ψ β = LinearMap.id) ∧
        ∀ Φ, IsPerChordSubstitution ℂ (openStrut ℂ + (higherPart ℂ β hβ).1) Φ →
          ∀ (y : ChordDiagram.Completed ℂ 1) (x : ChordDiagram.Space.Completed ℂ 1),
            (∀ d, (x d : ChordDiagram.Space ℂ 1) = ChordDiagram.unframedSection ℂ 1 (y d)) →
              ψ β (fun n => oneTermPart ℂ n (ofCompletedChordSpace ℂ x)) =
                fun n => oneTermPart ℂ n (Φ (ofCompletedChordSpace ℂ x))) ∧
      ∃ β, IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse →
            (fun n => oneTermPart ℂ n (anomalyCorrectedSeries ℂ K)) =
              ψ β fun n => oneTermPart ℂ n
                (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0))) ∧
    ((∀ i, 2 ≤ i → oneTermPart ℂ i (bottTaubesAnomaly ℂ) = 0) →
      ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' → K'.IsMorse → ∀ n, oneTermPart ℂ n (anomalyCorrectedSeries ℂ K) =
          oneTermPart ℂ n (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0))) := by
  refine ⟨fun K => K.exists_isotopic_isMorse, fun β hβ => ?_,
    oneTerm_comparison_of_comparison exists_anomaly_comparison⟩
  obtain ⟨Φ, hΦ⟩ := exists_isPerChordSubstitution hβ
  exact ⟨Φ, hΦ, fun _ hΦ' => hΦ.unique hΦ'⟩

end Jacobi
