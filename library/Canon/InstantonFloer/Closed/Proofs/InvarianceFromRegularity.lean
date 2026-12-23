/-
The invariance theorem from regular data and homotopies of continuation maps.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.AdmissibleSwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContinuationCommutes
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoRawCurves
import Canon.InstantonFloer.Closed.Proofs.Invariance

/-!
# The invariance theorem from regular data and homotopies

Admissible perturbations have switch theories, so continuation maps commute with the differentials
and differentials square to zero.  What is left for the invariance theorem of instanton homology is
regular data in each class of frame paths and the homotopy from the composite of two reversed
continuation maps to the identity.

* `FarTopology.InstantonClosed.invariance_of_regular_and_homotopic`: the theorem from these two
  facts.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- **The invariance theorem from regular data and homotopies of continuation maps.** -/
theorem invariance_of_regular_and_homotopic
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (exists_regular : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
          ∃ K : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
            K.IsRegular ∧ AreFramesJoined e e' K.frame H.frame)
    (continuation_homotopic : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
        ∀ H' : Homotopy P'.toPerturbationFamily π' P.toPerturbationFamily π, H'.IsRegular →
          AreFramesJoined e' e H'.frame (fun t => H.frame (1 - t)) →
          ∃ k : (IrreducibleCriticalClass P.toPerturbationFamily π →₀ ℤ) →ₗ[ℤ]
              (IrreducibleCriticalClass P.toPerturbationFamily π →₀ ℤ),
            H'.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
              differential d ∘ₗ k + k ∘ₗ differential d) :
    (∀ (e : OrientedFrame o) (A : Form M), IsConnection A → ∀ g ∈ gaugeGroup M,
        ∃ k : ℤ, chernSimons e (gaugeTransform e g A) = chernSimons e A + k) ∧
      (∀ (e : OrientedFrame o) (P : PerturbationSpace e),
        criticalSet P.toPerturbationFamily P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
          HasOnlyTrivialReducible P.toPerturbationFamily P.zero) ∧
      (Nonempty (OrientedFrame o) ∧ ∀ e : OrientedFrame o, Nonempty (PerturbationSpace e) ∧
        ∀ P : PerturbationSpace e,
          (∃ r > 0, ∀ π : P.Element, P.norm π < r → IsSmall P.toPerturbationFamily π) ∧
            (∃ π : P.Element, IsAdmissible P.toPerturbationFamily π) ∧
              ∀ᶠ π in residual {π : P.Element // IsSmall P.toPerturbationFamily π},
                IsAdmissible P.toPerturbationFamily π.1) ∧
      (∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
        IsAdmissible P.toPerturbationFamily π →
        Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧
          Nonempty (OrientationData P.toPerturbationFamily π) ∧
          ∀ d : OrientationData P.toPerturbationFamily π,
            (∀ a b, (trajectoryOrbits d a b).Finite ∧ ∀ O ∈ trajectoryOrbits d a b,
              ∃ σ : ℤ, IsUnit σ ∧ ∀ τ, IsOrbitSign d a b O τ ↔ τ = σ) ∧
              differential d ∘ₗ differential d = 0) ∧
      (∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
        (P' : PerturbationSpace e') (π' : P'.Element) (d : OrientationData P.toPerturbationFamily π)
        (d' : OrientationData P'.toPerturbationFamily π'), IsAdmissible P.toPerturbationFamily π →
          IsAdmissible P'.toPerturbationFamily π' →
          Nonempty (homology d ≃+ homology d')) ∧
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
        (o' : Manifold.Orientation (𝓡 3) N) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), o.Preserves o' f →
        ∀ (e : OrientedFrame o) (e' : OrientedFrame o') (P : PerturbationSpace e) (π : P.Element)
          (P' : PerturbationSpace e') (π' : P'.Element)
          (d : OrientationData P.toPerturbationFamily π)
          (d' : OrientationData P'.toPerturbationFamily π'),
            IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
            Nonempty (homology d ≃+ homology d') := by
  have : CompactSpace M := hM.2.2.1
  have : ConnectedSpace M := hM.2.2.2.2.1
  exact instantonHomology_invariant_of_inputs hM exists_regular
    (fun _ _ P π P' π' d d' hπ hπ' H hreg => continuationMap_comm_of_switchTheory hM hπ hπ' H hreg
      d d' (hasSwitchTheory_of_isAdmissible hπ) (hasSwitchTheory_of_isAdmissible hπ'))
    continuation_homotopic (fun _ _ _ hπ => hasSwitchTheory_of_isAdmissible hπ)
    fun _ _ _ hπ d => differential_comp_differential_of_admissibleData hM hπ d

end FarTopology.InstantonClosed

end
