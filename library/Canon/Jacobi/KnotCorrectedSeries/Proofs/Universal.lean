/-
Proof of the universality of the corrected series.
-/
import Canon.Jacobi.KnotCorrectedSeries.Statements
import Canon.Lemmas.Jacobi.Universality.ChordResolution
import Canon.Lemmas.Jacobi.Universality.OrderSymbol
import Canon.Lemmas.Jacobi.Universality.Uniform
import Canon.Lemmas.Jacobi.Universality.Triangular
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The corrected series is a universal finite type invariant: the proof

* `Jacobi.anomalyCorrectedSeries_universal_proved`
-/

open MeasureTheory
open scoped Manifold

namespace Jacobi

attribute [local instance 2000] chartedSpaceSelf

/-- **Universality of the anomaly-corrected series.**

Route: the published one of Altschuler and Freidel, by localisation at the double points: on
resolutions pushed off in windows of radius `r` the configurations with a window free of legs cancel
in the alternating sum, and those with all windows met tend to zero for a diagram of smaller degree
than the number of double points, and for one of this degree with an internal vertex
(`Universality.tendsto_altSum_mul`).  A chord tends to half the sign of its crossing
(`Universality.exists_chord_limit`), so of the diagrams with as many chords as double points only
the one whose chords join the two branches of each remains
(`Universality.tendsto_altSum_chordDiagram`).  It departs from it in that the windows shrink where
the source moves the double points apart, in that the integrals on the pushed curves are bounded
uniformly in `r` through trees of closest points (`Universality.uniformBounds`), where the source
cites the integral of the graph with one trivalent vertex, and in that universality is read off from
the symbols by induction on the order (`exists_functionals_of_isSymbol`).  For the results cited:
invariance is `Invariance.knotConfigurationSeries_eq_exp_mul`, that chord diagrams give all the
diagrams on the circle is `ofChordSpace_bijective`, and weight systems become functionals on them by
`exists_functional_of_unframedWeightSystem`. -/
theorem anomalyCorrectedSeries_universal_proved :
    (∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' → anomalyCorrectedSeries ℝ K = anomalyCorrectedSeries ℝ K') ∧
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      gaussSelfLinking K = 0 → anomalyCorrectedSeries ℝ K = knotConfigurationSeries ℝ K) ∧
    (∀ n : ℕ,
      (Knot.Link.IsVassilievOfOrderLE n
        fun K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
          GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n
            (anomalyCorrectedSeries ℝ K)) ∧
      Vassiliev.IsSymbol n (fun K => oneTermPart ℝ n (anomalyCorrectedSeries ℝ K))
        (oneTermChordClass ℝ n)) ∧
    ∀ (n : ℕ), ∀ v ∈ Vassiliev.invariantsOfOrderLE ℝ 1 n, ∃ w : ℕ → ClosedSpace ℝ →ₗ[ℝ] ℝ,
      ∀ K, v K = ∑ m ∈ Finset.range (n + 1), w m
        (GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) m
          (anomalyCorrectedSeries ℝ K)) := by
  have hV := Universality.isVassilievOfOrderLE_component fun _ _ hl => Universality.uniformBounds hl
  have hS := Universality.isSymbol_oneTermPart (fun _ _ hl => Universality.uniformBounds hl)
    fun _ => Universality.exists_chordResolution
  exact ⟨fun _ _ h => Universality.anomalyCorrectedSeries_congr h,
    fun K hK => by
      rw [anomalyCorrectedSeries, hK, correctByAnomaly]
      simp [GradedCompletion.exp_zero],
    fun n => ⟨hV n, hS n⟩,
    exists_componentMaps_of_isSymbol (fun m => isVassilievOfOrderLE_oneTermPart (hV m)) hS⟩

end Jacobi
