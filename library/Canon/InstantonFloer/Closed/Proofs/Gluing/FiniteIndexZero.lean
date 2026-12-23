/-
Finitely many solutions of index zero for admissible ends.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationBubbles
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.FiniteSolutions

/-!
# Finitely many solutions of index zero for admissible ends

An admissible perturbation has finitely many classes and gaps at all of them, so with potentials
that give moving trajectories an index of at least one and solutions of the data at least zero, and
with isolation, the solutions of index zero between two classes are finite in number.

## Main results

* `FarTopology.InstantonClosed.finite_fst_indexZeroSolutions_of_isAdmissible`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **Finitely many solutions of index zero**, for admissible perturbations at both ends. -/
theorem finite_fst_indexZeroSolutions_of_isAdmissible (hπ : IsAdmissible P π)
    (hπ' : IsAdmissible P' π') (H : Homotopy P π P' π') (d : OrientationData P π)
    (d' : OrientationData P' π') (a : IrreducibleCriticalClass P π)
    (b : IrreducibleCriticalClass P' π') {f f' : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hindex : ∀ p ∈ H.indexZeroSolutions d d' a b,
      f (d.rep a) - f' (gaugeTransform e' p.2 (d'.rep b)) +
      8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P' π' (gaugeTransform e' p.2 (d'.rep b))) ≤ 0)
    (hiso : ∀ g ∈ gaugeGroup M, ∀ L,
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep b)) L →
      ∀ A : ℕ → ℝ → Form M, (∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b) →
        (∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) →
        (∀ j w i, TendstoUniformly
          (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
          (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) →
        ∀ᶠ n in atTop, A n = L) :
    (Prod.fst '' H.indexZeroSolutions d d' a b).Finite := by
  have := finite_criticalClass P π hπ
  have := finite_criticalClass P' π' hπ'
  exact finite_fst_indexZeroSolutions_of_decay H d d' a b (fun _ hA =>
    exists_subseq_decay_of_continuations H hinv hinv'
      (exists_gap_of_isGeneric P π hπ.2) (exists_gap_of_isGeneric P' π' hπ'.2) hnonneg d d' a b hone
      hone' hindex hA) hiso

end FarTopology.InstantonClosed

end
