/-
Proof of the universality of the corrected series modulo the one-term relation.
-/
import Canon.Jacobi.KnotCorrectedSeries.Universality.Statements
import Canon.Lemmas.Jacobi.Universality.ChordResolution
import Canon.Lemmas.Jacobi.Universality.OrderSymbol
import Canon.Lemmas.Jacobi.Universality.Uniform
import Canon.Lemmas.Jacobi.Universality.Triangular

/-!
# The corrected series modulo the one-term relation is universal: the proof

* `Jacobi.oneTermPart_anomalyCorrectedSeries_universal_proved`
-/

open MeasureTheory
open scoped Manifold

namespace Jacobi

attribute [local instance 2000] chartedSpaceSelf

/-- **Universality of the anomaly-corrected Chern–Simons series.**

Route: the published one of Altschuler and Freidel, by localisation at the double points: on
resolutions pushed off in windows of radius `r` the configurations with a window free of legs cancel
in the alternating sum, and those with all windows met tend to zero if the diagram has a degree less
than the number of double points, or this degree and an internal vertex
(`Jacobi.Universality.tendsto_altSum_mul`).  A chord tends to half the sign of its crossing
(`Jacobi.Universality.exists_chord_limit`), so of the diagrams of as many chords as double points
only the one that joins the branches of each remains
(`Jacobi.Universality.tendsto_altSum_chordDiagram`). Departures: the integrals on the pushed curves
are bounded uniformly in `r` through trees of closest points (`Jacobi.Universality.uniformBounds`),
in place of the cited explicit form of the diagram with one internal vertex and of double points
that move far apart; the framings are not chosen such that the correction is the same for all
resolutions, but its powers of the Gauss integral count as further chords, which vanish modulo the
one-term relation (`Jacobi.Universality.chord_mul_eq_zero`); and universality is read off from the
symbols by induction on the order (`Jacobi.exists_functionals_of_isSymbol`).  For the results cited:
invariance is `Jacobi.Invariance.knotConfigurationSeries_eq_exp_mul`, that chord diagrams give all
the diagrams on the circle is `Jacobi.ofChordSpace_bijective`, and weight systems become functionals
on them by `Jacobi.exists_functional_of_unframedWeightSystem`. -/
theorem oneTermPart_anomalyCorrectedSeries_universal_proved :
    (∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' → ∀ n : ℕ,
        oneTermPart ℝ n (anomalyCorrectedSeries ℝ K) =
          oneTermPart ℝ n (anomalyCorrectedSeries ℝ K')) ∧
    (∀ n : ℕ, Knot.Link.IsVassilievOfOrderLE n
      fun K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
        oneTermPart ℝ n (anomalyCorrectedSeries ℝ K)) ∧
    ∀ (n : ℕ), ∀ v ∈ Vassiliev.invariantsOfOrderLE ℝ 1 n,
      ∃ W : ((m : ℕ) → ClosedSpace.FIQuotient ℝ m) →ₗ[ℝ] ℝ,
        (∀ z, (∀ m ≤ n, z m = 0) → W z = 0) ∧
        Vassiliev.IsSymbol n v (fun D => W (Pi.single n (oneTermChordClass ℝ n D))) ∧
        ∀ K, v K = W fun m => oneTermPart ℝ m (anomalyCorrectedSeries ℝ K) := by
  have hV := Universality.isVassilievOfOrderLE_component fun _ _ hl => Universality.uniformBounds hl
  have hS := Universality.isSymbol_oneTermPart (fun _ _ hl => Universality.uniformBounds hl)
    fun _ => Universality.exists_chordResolution
  exact ⟨fun _ _ h n => congrArg (oneTermPart ℝ n) (Universality.anomalyCorrectedSeries_congr h),
    fun n => isVassilievOfOrderLE_oneTermPart (hV n),
    exists_linearMap_of_isSymbol (fun m => isVassilievOfOrderLE_oneTermPart (hV m)) hS⟩

end Jacobi
