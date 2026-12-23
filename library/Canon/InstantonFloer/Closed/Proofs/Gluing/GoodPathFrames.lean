/-
Good coefficients stay good along a family of frames, with the same count.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientSegment
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameOuterLimits
import Canon.InstantonFloer.Closed.Proofs.Gluing.GoodPathNonneg
import Canon.InstantonFloer.Closed.Proofs.Gluing.GoodPathOpen
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidKernel
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidNearFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidPersistence
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidSignFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ComponentsDescent

/-!
# Good coefficients along a family of frames

Let a perturbation moved by small coefficients in an interval be good for one member of a family
of paths of frames at rest outside it.  Solutions without kernel have value at most zero, limits
of those come near rigid solutions, which have one sign, and solutions near these have no kernel
and framings without unknowns.  Rigid solutions persist, so, where those nearby are unique, the
coefficients are good for the nearby members and count the same.

* `FarTopology.InstantonClosed.eventually_isGoodPath_rigidMap_eq_frames`: openness.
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

/-- **Good coefficients stay good with the same count along a family of frames**, from the switch
theory of the family and the behaviour near each rigid solution. -/
theorem eventually_isGoodPath_rigidMap_eq_frames (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hS : HasSwitchTheory P π) (hδ : IsShift P π δ)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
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
      (fun _ => pathOperatorAt e (F s) fun t => P.gradient (π + ρ t)) (-1))
    (huniq : ∀ a b, ∀ u₀ ∈ rigidSolutions (F s₀) (fun t => P.gradient (π + ρ t)) d a b, ∃ r > 0,
      ∀ᶠ s in 𝓝 s₀, ∀ u ∈ rigidSolutions (F s) (fun t => P.gradient (π + ρ t)) d a b,
        ∀ u' ∈ rigidSolutions (F s) (fun t => P.gradient (π + ρ t)) d a b,
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) → (∀ t i x, ‖u' t i x - u₀ t i x‖ ≤ r) → u = u') :
    ∀ᶠ s in 𝓝 s₀, IsGoodPath P π f (F s) (fun t => P.gradient (π + ρ t)) ∧
      rigidMap (F s) (fun t => P.gradient (π + ρ t)) d =
        rigidMap (F s₀) (fun t => P.gradient (π + ρ t)) d := by
  have := finite_criticalClass P π hπ
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  set G : ℝ → Form M → Form M := fun t => P.gradient (π + ρ t) with hG
  have hη : ∀ t, R < |t| → π + ρ t = π := fun t ht => by rw [hρ0 t ht.le, add_zero]
  have hFs : ∀ s, ∀ a b, IsSmoothFamily fun t x => e.transition (F s t) x a b := fun s a b =>
    isSmoothFamily_member (F := fun r t x => e.transition (F r t) x a b) (hF a b) s
  have hcrit : ∀ c, d.rep c ∈ criticalSet P π ∧ IsIrreducible e (d.rep c) := fun c =>
    ⟨rep_mem_criticalSet d c, isIrreducible_rep d c⟩
  have hfr : ∀ a b, ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∃! σ,
      IsRigidSign (F s₀) G d a b u₀ σ := fun a b u₀ hu₀ =>
    exists_isRigidSign (hsw.switchable s₀)
      (exists_isPathFraming_of_mem_rigidSolutions (hFs s₀) hR (hFe s₀) hδ hM hπ.1 hadd hρ hρ0
        (fun _ _ _ => rfl) hgood hu₀) hu₀
  have hGe : ∀ t, R < |t| → G t = P.gradient π := fun t ht => by simp only [hG, hη t ht]
  obtain ⟨N, hN⟩ := P.exists_norm_gradient_le
  obtain ⟨-, CN, hCN⟩ := isBddSmooth_add_of_support π hρ hρ0 0
  have hgrad : ∀ t B, IsConnection B → ∀ a x, ‖G t B a x‖ ≤ |N| * CN := fun t B hB a x =>
    (hN (π + ρ t) B hB a x).trans (mul_le_mul (le_abs_self N) (hCN t) (norm_nonneg (π + ρ t))
      (abs_nonneg N))
  have hdesc : ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 s₀) →
      IsDescentFamily P P.zero fun n => componentsField e (F (r n)) G := fun r hr => by
    obtain ⟨C, hC, hb⟩ := exists_isFramePathBounded_family hF hr.isCompact_insert_range
      (c := -R) (d := R) (e₀ := e) (e₁ := e)
      (fun s _ t ht => hFe s t (le_abs.2 (Or.inr (by linarith))))
      (fun s _ t ht => hFe s t (le_abs.2 (Or.inl ht.le)))
    exact isDescentFamily_componentsField hC
      (fun n => hb _ (mem_insert_of_mem _ (mem_range_self n))) fun _ => hgrad
  have hends : ∀ (r : ℕ → ℝ) (α β : ℕ → Form M) (B : ℕ → ℝ → Form M) (E : ℝ)
      (hB : ∀ n, IsPathSolution e (F (r n)) G (α n) (β n) (B n)),
      Tendsto r atTop (𝓝 s₀) → (∀ n, IsConnection (α n)) → (∀ n, IsConnection (β n)) →
      (∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) →
      HasBubbleLimits P π B (fun n => (hB n).1) (fun _ => Iic (-R)) ∧
        HasBubbleLimits P π B (fun n => (hB n).1) fun _ => Ici R := by
    intro r α β B E hB hr hα hβ hE
    obtain ⟨C, hC⟩ := exists_rise_le_of_descent (π := π)
      (fun n => isSmoothFramePath_of_smooth (hFs (r n))) (fun n => hFe (r n)) hR (hdesc r hr)
    exact hasBubbleLimits_of_rise (exists_gap_of_isGeneric P π hπ.2)
      (fun n => isEndedSolution_of_pathSolution (hFe _) hGe (hB n)) hα hβ hE
      fun n => hC n _ _ _ (hB n)
  refine eventually_isGoodPath_rigidMap_eq hF hFe hinv
    (fun g hg t B hB => P.gradient_gaugeTransform (π + ρ t) hg hB)
    (eventually_nonneg_pathValue hFe hGe hinv
      (fun p hp q hq w h hlt => zero_le_one.trans (hone p hp q hq w h hlt)) hgood.nonneg hends
      (exists_outerLimit_of_frames hπ hR hF hFe hρ hρ0))
    (fun a b => .of_forall fun s g hg A hA hker =>
      pathValue_nonpos_of_kernel_eq_zero (hFs s) hR (hFe s) hρ hρ0 hδ (hcrit a)
        ⟨gaugeTransform_mem_criticalSet P π hg (hcrit b).1,
          isIrreducible_gaugeTransform (hcrit b).2 hg⟩ hA hM hπ.1 hadd hker)
    (fun a b r g A hr hg hA hval => exists_rigidSolution_of_frameLimits hF hr hinv hgood hg hA
      hval hπ hR hFe hη hone (hasUniformJetBounds_frames hR hF hFe hρ hρ0 hr) (hdesc r hr)
      (exists_outerLimit_of_frames hπ hR hF hFe hρ hρ0))
    (eventually_exists_rigidSolution_near F hF hFe hR hδ hM hπ.1 hadd hρ hρ0 d hgood) huniq
    (fun a b u₀ hu₀ =>
      exists_radius_eventually_kernel_eq_zero hR hδ hM hπ.1 hadd hρ hρ0 hF hFe hgood hu₀)
    hfr fun a b u₀ hu₀ => ?_
  obtain ⟨ε, hε, hball⟩ := exists_radius_eventually_isPathFraming_rigid hR hF hFe
    (fun c hc _ => hπ.2.1 c hc) hM hδ hπ.1 hadd hρ hρ0 hgood hu₀
  exact exists_radius_eventually_isRigidSign_iff_iff (F := F) (G := fun _ : ℝ => G) hS d hsw hspl
    (hfr a b u₀ hu₀) hε (fun g hg => exists_radius_isPathFraming_rep d
      (fun c hc _ => hπ.2.1 c hc) b hg) hball

end FarTopology.InstantonClosed

end
