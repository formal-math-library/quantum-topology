/-
The composite continuation from the models and the ends along segments of coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.AdmissibleSwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContinuationSplices
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFrameSwitch
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentFinite
import Canon.InstantonFloer.Closed.Proofs.Grading.ContinuationHomotopic

/-!
# The composite continuation from models and ends

For admissible data the switch theories exist, long composites are spliced, good rigid solutions
are finite in number, good coefficients persist along moving frames and regular segments have
finitely many exceptional solutions.  So the composite continuation is homotopic to the identity
as soon as good coefficients and segments have regularity models and the segments have ends.

## Main results

* `FarTopology.InstantonClosed.exists_homotopy_continuation_of_models`: the homotopy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The composite continuation is homotopic to the identity**, for admissible ends and regular
data there and back on joined frames, from models of good coefficients and of segments and from
ends along segments. -/
theorem exists_homotopy_continuation_of_models (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (H : Homotopy P π P' π')
    (hH : H.IsRegular) (K : Homotopy P' π' P π) (hKr : K.IsRegular)
    (hK : AreFramesJoined e' e K.frame fun t => H.frame (1 - t)) (d : OrientationData P π)
    (d' : OrientationData P' π')
    (hmodel : ∀ C : Homotopy P π P π, (∀ t, C.frame t = e) → (∀ t, C.coeff t = 0) →
      ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
        (∀ t, T + 1 ≤ |t| → F t = e) →
        ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
          ∀ A ∈ pathPiece P π F (surfaceGradient C C T 0 (1 / 2, a)) k,
            HasRegularityModel (fun a => pathPiece P π F (surfaceGradient C C T 0 (1 / 2, a)) k)
              (fun a A => IsOntoSolution e F (surfaceGradient C C T 0 (1 / 2, a)) A)
              (pathClass e F) dirs a A)
    (hsegment : ∀ C : Homotopy P π P π, (∀ t, C.frame t = e) → (∀ t, C.coeff t = 0) →
      ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
        (∀ t, T + 1 ≤ |t| → F t = e) → ∀ η η' : ℝ → P.Element, ContDiff ℝ ∞ η →
        (∀ t, T + 1 ≤ |t| → η t = 0) → ContDiff ℝ ∞ η' → (∀ t, T + 1 ≤ |t| → η' t = 0) →
        ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
          ∀ p ∈ contractionPiece C C T
            (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k a,
            HasRegularityModel (contractionPiece C C T
                (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k)
              (fun a p => IsRegularPair C C T
                ((fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) +
                  surfaceCoeff P T a) (fun _ => F) p)
              (fun p => (p.1, pathClass e F p.2)) dirs a p)
    (hcontraction : ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t, T + 1 ≤ |t| → F t = e) → ∀ η η' : ℝ → P.Element, ContDiff ℝ ∞ η →
      (∀ t, T + 1 ≤ |t| → η t = 0) → ContDiff ℝ ∞ η' → (∀ t, T + 1 ≤ |t| → η' t = 0) →
      ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
        ∀ p ∈ contractionPiece H K T
          (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k a,
          HasRegularityModel (contractionPiece H K T
              (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k)
            (fun a p => IsRegularPair H K T
              ((fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) +
                surfaceCoeff P T a) (fun _ => F) p)
            (fun p => (p.1, pathClass e F p.2)) dirs a p)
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
  have hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c :=
    fun c hc _ => hπ.2.1 c hc
  have hS := hasSwitchTheory_of_isAdmissible hπ
  refine exists_homotopy_continuation_of_inputs hM hπ hπ' H hH K hKr hK d d' hS
    (hasSplicedSwitchTheory_composite H K hnd fun c hc _ => hπ'.2.1 c hc)
    (eventually_hasSplicedSwitchTheory_composite_tail H K hnd) hmodel hsegment hcontraction
    fun δ hδ f hinv hadd => ⟨fun T hT F hF hFe ρ hρ hρ0 hgood =>
      finite_rigidSolutions_of_isAdmissible hM hπ hδ hinv hadd (by linarith) hF hFe hρ hρ0 hgood,
    fun T hT F hF hFe ρ hρ hρ0 s₀ hgood => eventually_isGoodPath_rigidMap_eq_movingFrames hM hπ hS
      hδ hinv hadd (by linarith) hF hFe hρ hρ0 d hgood,
    fun s hs => ⟨fun C hC hC' T hT F hF hFe σ hσ hσ0 ρ ρ' h₀ h₁ hg hg' hreg =>
      ⟨finite_exceptionalSolutions_constantData hδ hM hadd hinv hπ hC' hT hF hFe hσ hσ0 h₀ h₁ hg
        hg' hreg d,
      (hends δ hδ f hinv hadd s hs).1 C hC hC' T hT F hF hFe σ hσ hσ0 ρ ρ' h₀ h₁ hg hg' hreg⟩,
    ?_⟩⟩
  filter_upwards [eventually_finite_exceptionalSolutions_composite hδ hM hadd hinv hπ hπ' hH hKr
    d d', (hends δ hδ f hinv hadd s hs).2] with T hfin hE
  exact fun F hF hl hr σ hσ hσ0 h₀ ρ h₁ hg hreg => ⟨hfin F hF hl hr σ hσ hσ0 h₀ ρ h₁ hg hreg,
    hE F hF hl hr σ hσ hσ0 h₀ ρ h₁ hg hreg⟩

end FarTopology.InstantonClosed

end
