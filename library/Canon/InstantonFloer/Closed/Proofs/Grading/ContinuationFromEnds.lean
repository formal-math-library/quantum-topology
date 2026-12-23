/-
The composite continuation of two spaces of perturbations from the ends along segments.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.PathPieceRegularity
import Canon.InstantonFloer.Closed.Proofs.Generic.SurfaceRegularity
import Canon.InstantonFloer.Closed.Proofs.Grading.ContinuationReduced

/-!
# The composite continuation from the ends along segments

In a space of perturbations good coefficients and segments of coefficients have regularity models.
So the composite continuation is homotopic to the identity as soon as regular segments have ends.

## Main results

* `FarTopology.InstantonClosed.exists_homotopy_continuation_of_ends`: the homotopy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The composite continuation is homotopic to the identity** between admissible data, the
first in a space of perturbations, from ends along regular segments. -/
theorem exists_homotopy_continuation_of_ends (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hP : ∃ P₀ : PerturbationSpace e, P₀.toPerturbationFamily = P) (hπ : IsAdmissible P π)
    (hπ' : IsAdmissible P' π') (H : Homotopy P π P' π') (hH : H.IsRegular)
    (K : Homotopy P' π' P π) (hKr : K.IsRegular)
    (hK : AreFramesJoined e' e K.frame fun t => H.frame (1 - t)) (d : OrientationData P π)
    (d' : OrientationData P' π')
    (hends : ∀ δ, IsShift P π δ → ∀ f : Form M → ℝ,
      (∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X) →
      (∀ A A' C (n : ℤ), IsPath A A' C →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
          (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A) →
      ∀ s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ,
        (∀ a b, ∀ O ∈ trajectoryOrbits d a b,
          IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O) →
        (∀ C : Homotopy P π P π, (∀ t, C.frame t = e) → (∀ t, C.coeff t = 0) →
          ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
            (∀ t, T + 1 ≤ |t| → F t = e) →
            ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
            ∀ ρ ρ' : ℝ → P.Element, (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = ρ t) →
            (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ' t) →
            IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
            IsGoodPath P π f F (fun t => P.gradient (π + ρ' t)) →
            IsRegularContraction C C T (fun r t => (σ (r, t)).1) (fun _ => F) →
            ∃ w, ∀ a z, Nonempty
              (ContractionEnds C C T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w)) ∧
        ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
          (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
          (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = 0) → ∀ ρ : ℝ → P.Element,
          (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ t) →
          IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
          IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
          ∃ w, ∀ a z, Nonempty
            (ContractionEnds H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w)) :
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      K.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
        differential d ∘ₗ k + k ∘ₗ differential d := by
  obtain ⟨P, rfl⟩ := hP
  exact exists_homotopy_continuation_of_models hM hπ hπ' H hH K hKr hK d d'
    (exists_goodChoiceModels hM hπ)
    (fun C _ _ _ hT _ hFs hFe _ _ h₁ h₂ h₃ h₄ =>
      exists_models_contractionPiece_segment C C hT hFe hM hπ hFs h₁ h₂ h₃ h₄)
    (fun _ hT _ hFs hFe _ _ h₁ h₂ h₃ h₄ =>
      exists_models_contractionPiece_segment H K hT hFe hM hπ hFs h₁ h₂ h₃ h₄) hends

end FarTopology.InstantonClosed

end
