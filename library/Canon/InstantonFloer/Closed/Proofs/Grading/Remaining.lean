/-
The mod 8 grading of instanton homology from the inputs that are still open.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.EndFraming
import Canon.InstantonFloer.Closed.Proofs.Generic.AdmissibleExists
import Canon.InstantonFloer.Closed.Proofs.Grading.GradeIndexZero
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexOne
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Naturality.RotatedHomology
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.Transported

/-!
# The grading theorem from transversality, continuation and rotations

Generic perturbations have finitely many classes and orientation data, the flow along a loop is
eight times the degree, index one lowers the grading by one, index zero keeps it and admissible
perturbations exist.  The grading theorem follows from: regular interpolating data exist and their
maps commute with the differentials and invert each other up to homotopy; the signs of admissible
data are transported along their switched operators.

* `FarTopology.InstantonClosed.grading_of_remaining`: the theorem from these facts.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The grading theorem from the open inputs.** -/
theorem grading_of_remaining (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (exists_regular : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
          ∃ K : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
            K.IsRegular ∧ AreFramesJoined e e' K.frame H.frame)
    (continuation_comm : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
          H.continuationMap d d' ∘ₗ differential d = differential d' ∘ₗ H.continuationMap d d')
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
              differential d ∘ₗ k + k ∘ₗ differential d)
    (switchTheory : ∀ (e : OrientedFrame o) (P : PerturbationFamily e) (π : P.Element),
      IsAdmissible P π → HasSwitchTheory P π) :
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
  obtain ⟨hM₁, hM₂, hM₃, hM₄, hM₅, hM₆⟩ := id hM
  exact grading_of_inputs hM (fun _ P => exists_admissible hM P)
    (fun _ P π hπ => finite_irreducibleCriticalClass_of_isGeneric P.toPerturbationFamily π hπ)
    (fun _ P π hπ => Cylinder.nonempty_orientationData_of_nondegenerate
      fun A hA _ => hπ.1 A hA)
    (fun _ P π hπ α hα hirr β hβ hirr' A hA hone i j hi hj =>
      have := finite_irreducibleCriticalClass_of_isGeneric P.toPerturbationFamily π hπ
      have ⟨_, hδ⟩ := exists_isShift P.toPerturbationFamily π fun A hA _ => hπ.1 A hA
      grade_eq_add_one_of_hasIndexOne P.toPerturbationFamily π ⟨hα, hirr⟩ ⟨hβ, hirr'⟩ hA hone hδ hi
        hj)
    exists_regular continuation_comm (grade_indexZero hM) continuation_homotopic
    (exists_comparable_of (exists_rotated_of switchTheory))

end FarTopology.InstantonClosed

end
