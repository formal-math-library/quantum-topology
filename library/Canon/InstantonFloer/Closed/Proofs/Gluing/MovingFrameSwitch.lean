/-
The switch theory of frames moving with a parameter, and good coefficients along such frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContinuationSplices
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFrameStable
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFrameUniform
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathSwitchTheory

/-!
# The switch theory of moving frames

Along moving frames the switch squares are stable and glue uniformly, so data with fixed moved
coefficients have a switch theory.  Hence good coefficients at one member of a family of frames
stay good, with the same count, at the members nearby.

## Main results

* `FarTopology.InstantonClosed.hasMovingSwitchTheory_movingFrames`: the switch theory.
* `FarTopology.InstantonClosed.eventually_isGoodPath_rigidMap_eq_movingFrames`: openness.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {F : ℝ → ℝ → OrientedFrame o} {R : ℝ}
  {ρ : ℝ → P.Element}

/-- **The switch theory of moving frames** with fixed moved coefficients at rest outside one
interval, between non-degenerate irreducible critical points. -/
theorem hasMovingSwitchTheory_movingFrames (hR : 0 ≤ R)
    (hF : ∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hFe : ∀ s t, R ≤ |t| → F s t = e) (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0)
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) :
    HasMovingSwitchTheory P π P π
      fun s : ℝ => pathOperatorAt e (F s) fun t => P.gradient (π + ρ t) := by
  have hη : ∀ j, IsBddSmooth j fun t => π + ρ t := isBddSmooth_add_of_support π hρ hρ0
  have hη' : ∀ j, IsBddSmooth j fun _ : ℝ => (0 : P.Element) := fun j => isBddSmooth_const 0 j
  have hπ : ∀ t, R < |t| → π + ρ t = π := fun t ht => by rw [hρ0 t ht.le, add_zero]
  have hG : ∀ t B, IsConnection B → P.gradient (π + ρ t) B = P.gradient (π + ρ t) B +
      matForm (cofactorField e e) (P.gradient (0 : P.Element) (matForm (e.transition e) B)) :=
    fun t B _ => gradient_eq_twoGradient (π + ρ t) B
  have hinj : ∀ {α fα}, ∀ h : IsEndFraming P π α fα,
      Function.Injective (hessianEnd P π h.1.1) := fun h =>
    injective_hessianEnd_of_isNondegenerate h.1.1 h.2.1 (hnd _ h.1 h.2.1)
  refine hasMovingSwitchTheory_coefficient hR hF hFe hρ hρ0 hnd ?_ ?_
  · intro r α β B fα fβ hr hα hβ hB σ hσ p g hg
    exact exists_isContinuousFraming_movingFrames (η' := fun _ => 0) hF hR hFe hη hη' hπ
      (fun _ _ => rfl) hG hr hB hα.1.1 hβ.1.1 (hinj hβ) hσ p hg
  · intro r α β B fα fβ hr hα hβ hB σ hσ b c hb hc
    exact exists_uniform_movingFrames (η' := fun _ => 0) hF hR hFe hη hη' hπ (fun _ _ => rfl) hG
      hr hB hα.1.1 hβ.1.1 (hinj hα) (hinj hβ) hα.2.2 hβ.2.2 hσ hb hc

variable {f : Form M → ℝ} {δ s₀ : ℝ}

/-- **Good coefficients stay good with the same count along moving frames**, for an admissible
perturbation with a switch theory. -/
theorem eventually_isGoodPath_rigidMap_eq_movingFrames
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hS : HasSwitchTheory P π) (hδ : IsShift P π δ)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hR : 0 ≤ R)
    (hF : ∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hFe : ∀ s t, R ≤ |t| → F s t = e) (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0)
    (d : OrientationData P π)
    (hgood : IsGoodPath P π f (F s₀) fun t => P.gradient (π + ρ t)) :
    ∀ᶠ s in 𝓝 s₀, IsGoodPath P π f (F s) (fun t => P.gradient (π + ρ t)) ∧
      rigidMap (F s) (fun t => P.gradient (π + ρ t)) d =
        rigidMap (F s₀) (fun t => P.gradient (π + ρ t)) d :=
  have hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A :=
    fun c hc _ => hπ.2.1 c hc
  have hsw := hasMovingSwitchTheory_movingFrames hR hF hFe hρ hρ0 hnd
  eventually_isGoodPath_rigidMap_eq_of_isAdmissible hM hπ hS hδ hinv hadd hR hF hFe hρ hρ0 d hgood
    hsw fun s =>
      hasSplicedSwitchTheory_coefficient hnd glued_of_splicedModels hR hF hFe hρ hρ0 hsw s

end FarTopology.InstantonClosed

end
