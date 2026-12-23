/-
Finitely many trajectories of index one for an admissible perturbation.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryIsolation
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.InstantonFloer.Closed.Proofs.Trajectory.Continuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FiniteOrbits
import Canon.InstantonFloer.Closed.Proofs.Trajectory.JetBound

/-!
# Finitely many trajectories of index one for an admissible perturbation

An admissible perturbation has finitely many classes and gaps at all of them, and its solutions have
jet bounds and continue across bad times.  Its trajectories of index one are
isolated up to translation.  So a potential that gives moving trajectories an index of at least
one and those of index one the index one leaves finitely many orbits between two classes.

## Main results

* `FarTopology.InstantonClosed.finite_trajectoryOrbits_of_isAdmissible`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **Finitely many orbits of index one**, for an admissible perturbation. -/
theorem finite_trajectoryOrbits_of_isAdmissible (hπ : IsAdmissible P π) (d : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) {f : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hindex : ∀ p ∈ indexOneTrajectories d a b,
      f (d.rep a) - f (gaugeTransform e p.2 (d.rep b)) + 8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P π (gaugeTransform e p.2 (d.rep b))) = 1) :
    (trajectoryOrbits d a b).Finite := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_criticalClass P π hπ
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 _ hA
  exact finite_trajectoryOrbits d a b hinv hone hindex
    (hasBubbleLimits_of_isFlowLine (hasJetBounds P π) (hasContinuations P π)
      (exists_gap_of_isGeneric P π hπ.2))
    (hasJetBounds P π) (exists_gap_of_isGeneric P π hπ.2)
    fun g hg L hL _ A hA hdec huni => eventually_mem_translationOrbit d hπ hδ hg hL hA hdec huni

end FarTopology.InstantonClosed

end
