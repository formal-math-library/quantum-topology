/-
Good coefficients along a path of frames in a potential of the flow.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionJets
import Canon.InstantonFloer.Closed.Proofs.Generic.GoodChoice
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials
import Canon.InstantonFloer.Closed.Proofs.Grading.PathReducibleValue

/-!
# Good coefficients exist

For an admissible perturbation a solution of moving frames and coefficients between critical
points that is transversely cut out has, in a potential of the flow, a value that is not negative;
between irreducible ones it is zero only without kernel.  Its jets are bounded uniformly in the
coefficients.  So along every path of frames that rests outside an interval there are good
coefficients, given the models of the irreducible solutions.

## Main results

* `FarTopology.InstantonClosed.exists_isGoodPath_of_isAdmissible`: good coefficients exist.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {δ : ℝ} {f : Form M → ℝ}

/-- **Good coefficients exist along every path of frames** resting outside an interval, for an
admissible perturbation and a gauge invariant potential of its flow, given the models of the
irreducible solutions at constant data. -/
theorem exists_isGoodPath_of_isAdmissible (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hδ : IsShift P π δ)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ B, IsConnection B → f (gaugeTransform e g B) = f B)
    (hmodel : ∀ H : Homotopy P π P π, (∀ t, H.frame t = e) → (∀ t, H.coeff t = 0) →
      ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
        (∀ t, T + 1 ≤ |t| → F t = e) →
        ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
          ∀ A ∈ pathPiece P π F (surfaceGradient H H T 0 (1 / 2, a)) k,
            HasRegularityModel (fun a => pathPiece P π F (surfaceGradient H H T 0 (1 / 2, a)) k)
              (fun a A => IsOntoSolution e F (surfaceGradient H H T 0 (1 / 2, a)) A)
              (pathClass e F) dirs a A)
    (T : ℝ) (hT : 1 ≤ T) (F : ℝ → OrientedFrame o) (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) :
    ∃ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ ∧ (∀ t, T + 1 ≤ |t| → ρ t = 0) ∧
      IsGoodPath P π f F fun t => P.gradient (π + ρ t) := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  obtain ⟨ε, hε, dirs, hmod⟩ := hmodel H hf hc T hT F hF hFe
  have hsmooth : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j := hF.smooth
  have hT1 : 0 ≤ T + 1 := by linarith
  refine exists_isGoodPath_of_models H hc (zero_le_one.trans hT) hF hFe hε
    (hasUniformPathJetBounds_surfaceGradient_slice H H (c₀ := 0) (ρ₀ := fun _ _ => 0) hT
      contDiff_const (fun _ => rfl) (fun _ _ => rfl) hF hFe ε)
    dirs hmod (hasOnlyTrivialReducible_of_isAdmissible hπ) hinv
    (fun ρ hρ hρ0 p hp q hq A hA _ honto =>
      pathValue_nonneg_of_critical hsmooth hT1 hFe hM
        (hπ.2.1 _ hp)
        (hπ.2.1 _ hq) hδ hπ.1
        (hasOnlyTrivialReducible_of_isAdmissible hπ) hp hq hadd hρ hρ0 hA honto)
    fun ρ hρ hρ0 p hp hpi q hq hqi A hA honto h0 =>
      (pathValue_eq_zero_iff_kernel_eq_zero hsmooth hT1 hFe hρ hρ0 hδ ⟨hp, hpi⟩ ⟨hq, hqi⟩ hA hM
        hπ.1 hadd honto).1 h0

end FarTopology.InstantonClosed

end
