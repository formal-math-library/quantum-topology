/-
Good coefficients at one member of a family of frames are good, with one count, nearby.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.GoodChoice
import Canon.InstantonFloer.Closed.Proofs.Gluing.GoodPathFrames
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidUnique
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials

/-!
# Openness of good coefficients along families of frames

For an admissible perturbation let coefficients be good for one member of a family of frames at
rest outside an interval.  Rigid solutions near one of that member decay uniformly and have
adjoint solutions of bounded integral, so two of them are equal.  So the coefficients stay good
with the same count.

* `FarTopology.InstantonClosed.eventually_isGoodPath_rigidMap_eq_of_isAdmissible`: openness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {f : Form M → ℝ} {δ R s₀ : ℝ}
  {F : ℝ → ℝ → OrientedFrame o} {ρ : ℝ → P.Element}

/-- **Good coefficients stay good with the same count along a family of frames** for an admissible
perturbation, from the switch theories of the family. -/
theorem eventually_isGoodPath_rigidMap_eq_of_isAdmissible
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
    (hgood : IsGoodPath P π f (F s₀) fun t => P.gradient (π + ρ t))
    (hsw : HasMovingSwitchTheory P π P π
      fun s : ℝ => pathOperatorAt e (F s) fun t => P.gradient (π + ρ t))
    (hspl : ∀ s : ℝ, HasSplicedSwitchTheory P π P π P π
      (pathOperatorAt e (F s) fun t => P.gradient (π + ρ t)) (fun _ => hessian P π)
      (fun _ => pathOperatorAt e (F s) fun t => P.gradient (π + ρ t)) (-1)) :
    ∀ᶠ s in 𝓝 s₀, IsGoodPath P π f (F s) (fun t => P.gradient (π + ρ t)) ∧
      rigidMap (F s) (fun t => P.gradient (π + ρ t)) d =
        rigidMap (F s₀) (fun t => P.gradient (π + ρ t)) d := by
  have hone := one_le_value_of_isAdmissible hπ hδ hadd
  refine eventually_isGoodPath_rigidMap_eq_frames hM hπ hS hδ hinv hadd hone hR hF hFe hρ hρ0 d
    hgood hsw hspl fun a b u₀ hu₀ => ?_
  obtain ⟨g, hg, hsol, -⟩ := id hu₀
  obtain ⟨C₀, hC₀⟩ := exists_bound_iteratedDeriv_coefficient hρ hρ0 0
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  refine exists_radius_eventually_rigid_unique (σ := fun t => π + ρ t) (N := ‖π‖ + C₀) hF hFe
    hR (contDiff_const.add hρ).continuous (by positivity)
    (fun t => (norm_add_le π (ρ t)).trans (add_le_add le_rfl (by simpa using hC₀ t))) hu₀
    ((isGradientFamily_coefficient π hρ hρ0).isIrreducible_of_end (x := (0 : ℝ))
      (isSmoothFramePath_member hF s₀) (hFe s₀) (isConnection_rep d a) (isIrreducible_rep d a)
      (isConnection_gaugeTransform e hg (isConnection_rep d b)) hsol)
    (fun r A hr hA _ => ?_) (exists_radius_hasTestAdjoint_rigid hR hδ hM hπ.1 hadd hρ hρ0 hF hFe
      hgood hu₀ fun c hc _ => hπ.2.1 c hc)
  choose g' hg' hsol' hker using hA
  obtain ⟨CF, hCF, hFb⟩ := exists_isFramePathBounded_family hF hr.isCompact_insert_range
    (c := -R) (d := R) (e₀ := e) (e₁ := e)
    (fun s _ t ht => hFe s t (le_abs.2 (Or.inr (by linarith))))
    (fun s _ t ht => hFe s t (le_abs.2 (Or.inl ht.le)))
  obtain ⟨N, hN⟩ := P.exists_norm_gradient_le
  obtain ⟨-, CN, hCN⟩ := isBddSmooth_add_of_support π hρ hρ0 0
  obtain ⟨δ', hδ', C, hC⟩ := exists_decay_of_frameLimits (η := fun t => π + ρ t) hF hr hinv
    hgood hg' hsol' (fun n => pathValue_nonpos_of_kernel_eq_zero
      (isSmoothFamily_transition_family F hF (r n)) hR (hFe (r n)) hρ hρ0 hδ
      ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π (hg' n) (rep_mem_criticalSet d b),
        isIrreducible_gaugeTransform (isIrreducible_rep d b) (hg' n)⟩
      (hsol' n) hM hπ.1 hadd (hker n))
    hπ hR hFe (fun t ht => by rw [hρ0 t ht.le, add_zero]) hone
    (hasUniformJetBounds_frames hR hF hFe hρ hρ0 hr)
    (isDescentFamily_componentsField hCF (fun n => hFb _ (mem_insert_of_mem _ (mem_range_self n)))
      fun _ t B hB a x => (hN (π + ρ t) B hB a x).trans
        (mul_le_mul (le_abs_self N) (hCN t) (norm_nonneg (π + ρ t)) (abs_nonneg N)))
    fun r' α β B E hB hr' => exists_outerLimit_of_frames hπ hR hF hFe hρ hρ0 r' α β B E hB hr'
  exact ⟨δ', hδ', C 0 [], hC.mono fun n hn t i x => by
    simpa [OrientedFrame.iteratedDeriv] using hn 0 [] t i x⟩

end FarTopology.InstantonClosed

end
