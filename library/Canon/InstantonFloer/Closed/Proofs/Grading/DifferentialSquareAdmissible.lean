/-
The differential of admissible data squares to zero, from curves at the trajectories.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoCurves
import Canon.InstantonFloer.Closed.Proofs.Gluing.PositiveTangentExists
import Canon.InstantonFloer.Closed.Proofs.Gluing.PositiveTangentNear
import Canon.InstantonFloer.Closed.Proofs.Grading.DifferentialSquarePairs

/-!
# The differential of admissible data

Curves of trajectories along the positive tangents give each space of normalised trajectories of
index two its charts.  So the differential squares to zero given these curves.

## Main results

* `FarTopology.InstantonClosed.differential_comp_differential_of_rawCurves`: the law.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **The differential squares to zero** for admissible data on an integral homology sphere, given
curves of trajectories along the positive tangents at the normalised trajectories of index two. -/
theorem differential_comp_differential_of_rawCurves
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hS : HasSwitchTheory P π) (d : OrientationData P π)
    (hraw : ∀ η : ℝ, 0 < η →
      (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
        0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
          2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k) →
      ∀ a c (y : trajectoryModuli d η a c) (k : PairPath M), IsPositiveTangent d a c y.1 k →
      ∃ (Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (s : ℝ), 0 < s ∧ Z 0 = y.1 ∧
        ContinuousOn Z (Icc (-s) s) ∧
        (∀ r ∈ Icc (-s) s, ∃ g ∈ gaugeGroup M,
          IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) (pathForm (Z r)) ∧
            η < perturbedChernSimons P π (d.rep a) -
              perturbedChernSimons P π (gaugeTransform e g (d.rep c))) ∧
        (∀ ε > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i z,
          ‖vectorField P π (pathForm (Z r) t) i z - vectorField P π (pathForm y.1 t) i z‖ ≤ ε) ∧
        (∀ K, ∃ L : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-K) K, ∀ i z,
          ‖pathForm (Z r) t i z - pathForm y.1 t i z‖ ≤ L * |r|) ∧
        ∀ t h, IsConnection h →
          (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner e (covDeriv e (pathForm y.1 t) ψ) h = 0) →
          HasDerivAt (fun r => l2Inner e (pathForm (Z r) t) h) (l2Inner e (k t).2 h) 0) :
    differential d ∘ₗ differential d = 0 := by
  obtain ⟨f, hinv, hone, -, -, hindexTwo⟩ := exists_trajectoryPotential hM hπ
  exact differential_comp_differential_of_indexTwoCurves hM hπ hS d
    (fun η hη _ hquantum a c => exists_indexTwoCurves d hπ hinv hone hindexTwo hη hquantum hS
      (exists_isPositiveTangent hS hπ hη) (hraw η hη hquantum a c) fun x k hk ε hε =>
        let ⟨δ, hδ, h⟩ := exists_isPositiveTangent_near hS hπ hk hε
        ⟨δ, hδ, fun y hy => h y fun p i => hy p.1 p.2 i⟩)

end FarTopology.InstantonClosed

end
