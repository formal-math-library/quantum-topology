/-
Good coefficients have finitely many rigid solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.GoodChoice
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientPathFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameLimits
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameOuterLimits
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidAdjoint
import Canon.InstantonFloer.Closed.Proofs.Grading.PathValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ComponentsDescent

/-!
# The rigid solutions of good coefficients are finite

Let a perturbation moved by small coefficients in an interval be good for a path of frames at rest
outside it.  A rigid solution has value at most zero, so a sequence of them comes frequently near
a rigid one.  Where two rigid solutions near a given one are equal the set is therefore finite.
As rigid solutions decay uniformly and the adjoint equation along them has solutions of bounded
integral, they are equal.

## Main results

* `FarTopology.InstantonClosed.exists_rigidSolution_near_of_goodPath`: sequences of rigid solutions
  come frequently near one.
* `FarTopology.InstantonClosed.exists_decay_of_mem_rigidSolutions`: their uniform decay.
* `FarTopology.InstantonClosed.finite_rigidSolutions_of_goodPath`: finiteness from local uniqueness.
* `FarTopology.InstantonClosed.finite_rigidSolutions`: finiteness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {f : Form M → ℝ} {δ R : ℝ} {F : ℝ → OrientedFrame o}
  {ρ : ℝ → P.Element}
  (hF : IsSmoothFramePath e F) (hR : 0 ≤ R) (hFe : ∀ t, R ≤ |t| → F t = e)
  (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0)

include hF hR hFe hρ hρ0

omit [ConnectedSpace M] hR in
/-- The fields of one path of frames and coefficients are a family of descent. -/
theorem isDescentFamily_componentsField_coefficient :
    IsDescentFamily P P.zero fun _ : ℕ => componentsField e F fun t => P.gradient (π + ρ t) := by
  have hFc := hF.const_family
  obtain ⟨L, -, hGb⟩ := exists_isBoundedGradient_coefficient π hρ hρ0
  obtain ⟨CF, hCF, hFb⟩ := exists_isFramePathBounded_family (F := fun _ : ℝ => F) (e₀ := e)
    (e₁ := e) hFc (isCompact_singleton (x := (0 : ℝ))) (c := -R) (d := R)
    (fun _ _ t ht => hFe t (le_abs.2 (Or.inr (by linarith))))
    (fun _ _ t ht => hFe t (le_abs.2 (Or.inl ht.le)))
  exact isDescentFamily_componentsField hCF (fun _ => hFb 0 rfl) fun _ => hGb.bound

/-- **Sequences of rigid solutions of good coefficients come frequently near one.** -/
theorem exists_rigidSolution_near_of_goodPath (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hδ : IsShift P π δ)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}
    (hgood : IsGoodPath P π f F fun t => P.gradient (π + ρ t)) {A : ℕ → ℝ → Form M}
    (hA : ∀ n, A n ∈ rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b) :
    ∃ u₀ ∈ rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b, ∀ ε > 0,
      ∃ᶠ n in atTop, ∀ t i x, ‖A n t i x - u₀ t i x‖ ≤ ε := by
  have hFc := hF.const_family
  choose g hg hsol hker using hA
  exact exists_rigidSolution_of_frameLimits (F := fun _ : ℝ => F) (s := fun _ => (0 : ℝ))
    (s₀ := 0) (η := fun t => π + ρ t) hFc tendsto_const_nhds hinv hgood hg hsol
    (fun n => pathValue_nonpos_of_kernel_eq_zero hF.smooth hR hFe hρ hρ0 hδ
      ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π (hg n) (rep_mem_criticalSet d b),
        isIrreducible_gaugeTransform (isIrreducible_rep d b) (hg n)⟩
      (hsol n) hM hπ.1 hadd (hker n))
    hπ hR (fun _ => hFe) (fun t ht => by rw [hρ0 t ht.le, add_zero]) hone
    (hasUniformJetBounds_frames (F := fun _ : ℝ => F) (r := fun _ => (0 : ℝ)) (s₀ := 0) hR hFc
      (fun _ => hFe) hρ hρ0 tendsto_const_nhds)
    (isDescentFamily_componentsField_coefficient hF hFe hρ hρ0)
    fun r α β B E hB hr => exists_outerLimit_of_frames (F := fun _ : ℝ => F) hπ hR hFc
      (fun _ => hFe) hρ hρ0 r α β B E hB hr

/-- **Rigid solutions of good coefficients decay uniformly.** -/
theorem exists_decay_of_mem_rigidSolutions (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hδ : IsShift P π δ)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}
    (hgood : IsGoodPath P π f F fun t => P.gradient (π + ρ t)) {A : ℕ → ℝ → Form M}
    (hA : ∀ n, A n ∈ rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b) :
    ∃ δ > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t i x,
      ‖formVelocity (A n) t i x‖ ≤ C * Real.exp (-δ * |t|) := by
  have hFc := hF.const_family
  choose g hg hsol hker using hA
  obtain ⟨δ', hδ', C, hC⟩ := exists_decay_of_frameLimits (F := fun _ : ℝ => F)
    (s := fun _ => (0 : ℝ)) (s₀ := 0) (η := fun t => π + ρ t) hFc tendsto_const_nhds hinv hgood hg
    hsol
    (fun n => pathValue_nonpos_of_kernel_eq_zero hF.smooth hR hFe hρ hρ0 hδ
      ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π (hg n) (rep_mem_criticalSet d b),
        isIrreducible_gaugeTransform (isIrreducible_rep d b) (hg n)⟩
      (hsol n) hM hπ.1 hadd (hker n))
    hπ hR (fun _ => hFe) (fun t ht => by rw [hρ0 t ht.le, add_zero]) hone
    (hasUniformJetBounds_frames (F := fun _ : ℝ => F) (r := fun _ => (0 : ℝ)) (s₀ := 0) hR hFc
      (fun _ => hFe) hρ hρ0 tendsto_const_nhds)
    (isDescentFamily_componentsField_coefficient hF hFe hρ hρ0)
    fun r α β B E hB hr => exists_outerLimit_of_frames (F := fun _ : ℝ => F) hπ hR hFc
      (fun _ => hFe) hρ hρ0 r α β B E hB hr
  exact ⟨δ', hδ', C 0 [], hC.mono fun n hn t i x => by
    simpa [OrientedFrame.iteratedDeriv] using hn 0 [] t i x⟩

/-- **Good coefficients have finitely many rigid solutions**, if two rigid solutions near one are
equal. -/
theorem finite_rigidSolutions_of_goodPath (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hδ : IsShift P π δ)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}
    (hgood : IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (huniq : ∀ u₀ ∈ rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b, ∃ r > 0,
      ∀ u ∈ rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b,
      ∀ u' ∈ rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b,
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) → (∀ t i x, ‖u' t i x - u₀ t i x‖ ≤ r) → u = u') :
    (rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b).Finite := by
  refine Classical.byContradiction fun hinf => ?_
  set S := Set.Infinite.natEmbedding _ hinf
  obtain ⟨u₀, hu₀, hfr⟩ := exists_rigidSolution_near_of_goodPath hF hR hFe hρ hρ0 hM hπ hδ hinv
    hadd hone hgood fun n => (S n).2
  obtain ⟨r, hr, huu⟩ := huniq u₀ hu₀
  obtain ⟨n, hn⟩ := (hfr r hr).exists
  obtain ⟨m, hm, hnm⟩ := ((hfr r hr).and_eventually (eventually_gt_atTop n)).exists
  exact hnm.ne (S.injective (Subtype.ext (huu _ (S n).2 _ (S m).2 hn hm)))

/-- **Good coefficients have finitely many rigid solutions.** -/
theorem finite_rigidSolutions (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hδ : IsShift P π δ)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}
    (hgood : IsGoodPath P π f F fun t => P.gradient (π + ρ t)) :
    (rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b).Finite := by
  refine finite_rigidSolutions_of_goodPath hF hR hFe hρ hρ0 hM hπ hδ hinv hadd hone hgood
    fun u₀ hu₀ => ?_
  have hFc := hF.const_family
  obtain ⟨C₀, hC₀⟩ := exists_bound_iteratedDeriv_coefficient hρ hρ0 0
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  obtain ⟨c, hc, r, hr, hA⟩ := exists_radius_hasTestAdjoint_rigid (F := fun _ : ℝ => F)
    (s₀ := (0 : ℝ)) hR hδ hM hπ.1 hadd hρ hρ0 hFc (fun _ => hFe) hgood hu₀ fun A hA _ => hπ.2.1 A hA
  obtain ⟨g, hg, hsol, -⟩ := id hu₀
  have hirr : ∀ t, IsIrreducible (F t) (u₀ t) :=
    (isGradientFamily_coefficient π hρ hρ0).isIrreducible_of_end (x := (0 : ℝ)) hF hFe
      (isConnection_rep d a) (isIrreducible_rep d a)
      (isConnection_gaugeTransform e hg (isConnection_rep d b)) hsol
  obtain ⟨r', hr', h⟩ := exists_radius_eventually_rigid_unique (F := fun _ : ℝ => F)
    (σ := fun t => π + ρ t) (s₀ := (0 : ℝ)) (N := ‖π‖ + C₀) hFc (fun _ => hFe) hR
    (contDiff_const.add hρ).continuous (by positivity)
    (fun t => (norm_add_le π (ρ t)).trans (add_le_add le_rfl (by simpa using hC₀ t))) hu₀ hirr
    (fun _ A _ hA _ =>
      exists_decay_of_mem_rigidSolutions hF hR hFe hρ hρ0 hM hπ hδ hinv hadd hone hgood hA)
    ⟨c, hc, r, hr, hA⟩
  exact ⟨r', hr', h.self_of_nhds⟩

end FarTopology.InstantonClosed

end
