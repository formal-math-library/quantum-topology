/-
The mod 8 grading of instanton homology from regular data and homotopies of continuation maps.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.AdmissibleSwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContinuationCommutes
import Canon.InstantonFloer.Closed.Proofs.Grading.Remaining

/-!
# The grading theorem from regular data and homotopies

Admissible perturbations have switch theories, so continuation maps commute with the differentials.
What is left for the grading theorem is regular data in each class of frame paths and the homotopy
from the composite of two reversed continuation maps to the identity.

* `FarTopology.InstantonClosed.grading_of_regular_and_homotopic`: the theorem from these two facts.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- **The grading theorem from regular data and homotopies of continuation maps.** -/
theorem grading_of_regular_and_homotopic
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
        chernSimons e (gaugeTransform e g A) = chernSimons e A + gaugeDegree e g) ∧
      (Nonempty (OrientedFrame o) ∧ ∀ e : OrientedFrame o, Nonempty (PerturbationSpace e) ∧
        ∀ P : PerturbationSpace e,
          criticalSet P.toPerturbationFamily P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
            (∃ π : P.Element, IsGeneric P.toPerturbationFamily π) ∧
              ∃ π : P.Element, IsAdmissible P.toPerturbationFamily π) ∧
      (∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
        IsGeneric P.toPerturbationFamily π →
        Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧ (∃ δ,
          IsShift P.toPerturbationFamily π δ) ∧
            Nonempty (OrientationData P.toPerturbationFamily π) ∧
          (∀ α ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e α →
            (∀ δ, IsShift P.toPerturbationFamily π δ → ∀ B, IsPath 0 α B →
              ∃ n : ℤ, SpectralFlow.IsSpectralFlow
                (fun t => shiftedHessian P.toPerturbationFamily π δ (B t)) 0 1 n) ∧
              ∀ g ∈ gaugeGroup M, ∀ i j : ZMod 8,
                IsGrade P.toPerturbationFamily π α i →
                  IsGrade P.toPerturbationFamily π (gaugeTransform e g α) j → i = j) ∧
          (∀ δ, IsShift P.toPerturbationFamily π δ → ∀ A, IsConnection A → ∀ g ∈ gaugeGroup M, ∀ B,
            IsPath A (gaugeTransform e g A) B →
              ∃ n : ℤ, SpectralFlow.IsSpectralFlow
                (fun t => shiftedHessian P.toPerturbationFamily π δ (B t)) 0 1 n ∧
                (n : ℝ) = 8 * gaugeDegree e g) ∧
          ∀ d : OrientationData P.toPerturbationFamily π,
            (∀ j : ZMod 8, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
              Nonempty (homology d ≃+ ((j : ZMod 8) → gradedHomology d j))) ∧
      (∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
        (P' : PerturbationSpace e') (π' : P'.Element) (d : OrientationData P.toPerturbationFamily π)
        (d' : OrientationData P'.toPerturbationFamily π'), IsAdmissible P.toPerturbationFamily π →
          IsAdmissible P'.toPerturbationFamily π' →
          (Nonempty (Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π') →
            ∃ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular) ∧
            ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
              IsGradedQuasiIso d d' (H.continuationMap d d')) ∧
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
        (o' : Manifold.Orientation (𝓡 3) N) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), o.Preserves o' f →
        ∀ (e : OrientedFrame o) (e' : OrientedFrame o') (P : PerturbationSpace e) (π : P.Element)
          (P' : PerturbationSpace e') (π' : P'.Element)
          (d : OrientationData P.toPerturbationFamily π)
          (d' : OrientationData P'.toPerturbationFamily π'),
            IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
            ∀ j : ZMod 8, Nonempty (gradedHomology d j ≃+ gradedHomology d' j) := by
  obtain ⟨_, _, _, _, _, _⟩ := id hM
  exact grading_of_remaining hM exists_regular
    (fun _ _ P π P' π' d d' hπ hπ' H hreg => continuationMap_comm_of_switchTheory hM hπ hπ' H hreg
      d d' (hasSwitchTheory_of_isAdmissible hπ) (hasSwitchTheory_of_isAdmissible hπ'))
    continuation_homotopic fun _ _ _ hπ => hasSwitchTheory_of_isAdmissible hπ

end FarTopology.InstantonClosed

end
