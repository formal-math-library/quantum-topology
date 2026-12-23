/-
One shift for the trivial connection under every small perturbation and in every frame of a path.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameContinuity
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Grading.TrivialKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.KernelGap
import Canon.Lemmas.InstantonFloer.Closed.PerturbationExists
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation

/-!
# A gap at the trivial connection

For a small perturbation `π` the trivial connection is non-degenerate under every `s • π` with
`s ∈ [0, 1]`, and on an integral homology sphere it is so for the zero perturbation in every
frame.  The kernels are then the constants, so one number `c > 0` keeps all these Hessians, less
any non-zero `μ` with `|μ| ≤ c`, injective.

## Main results

* `FarTopology.InstantonClosed.exists_gap_hessianEnd_trivial`: for small perturbations.
* `FarTopology.InstantonClosed.eigenCount_frameHessian`: the kernel in every frame.
* `FarTopology.InstantonClosed.exists_gap_frameHessian`: for paths of frames.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- An operator read through an isometry is regular if it is. -/
theorem regularOperator_conj {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] {T : End ℝ S}
    (hT : SpectralFlow.RegularOperator T) (U : S ≃ₗᵢ[ℝ] S') :
    SpectralFlow.RegularOperator (U.toLinearEquiv.conj T) where
  isSymmetric v w := by
    obtain ⟨v, rfl⟩ := U.surjective v
    obtain ⟨w, rfl⟩ := U.surjective w
    simpa [LinearEquiv.conj_apply] using hT.isSymmetric v w
  exists_cauchySeq_subseq C u hu hTu := by
    obtain ⟨φ, hφ, hc⟩ := hT.exists_cauchySeq_subseq C (fun n => U.symm (u n))
      (fun n => (U.symm.norm_map _).trans_le (hu n))
      fun n => by simpa [LinearEquiv.conj_apply] using hTu n
    exact ⟨φ, hφ, by
      simpa [Function.comp_def] using U.isometry.uniformContinuous.comp_cauchySeq hc⟩
  exists_tendsto μ u hu hw := by
    obtain ⟨a, ha⟩ := hT.exists_tendsto μ (fun n => U.symm (u n))
      (U.symm.isometry.uniformContinuous.comp_cauchySeq hu) fun v => by
        refine (hw (U v)).congr fun n => ?_
        rw [← U.inner_map_map (U.symm (u n))]
        simp [LinearEquiv.conj_apply, map_sub]
    exact ⟨U a, by simpa [Function.comp_def] using (U.continuous.tendsto a).comp ha⟩

/-- An operator less a number that is no eigenvalue of it is injective. -/
theorem injective_sub_of_eigenspace_eq_bot {S : Type*} [AddCommGroup S] [Module ℝ S]
    {T : End ℝ S} {μ : ℝ} (h : SpectralFlow.eigenspace (T.toPMap ⊤) μ = ⊥) :
    Function.Injective (T - μ • LinearMap.id : End ℝ S) :=
  (injective_iff_map_eq_zero _).2 fun v hv => by
    have hv' : v ∈ SpectralFlow.eigenspace (T.toPMap ⊤) μ := by
      rw [SpectralFlow.eigenspace_toPMap, End.mem_eigenspace_iff]
      simpa [sub_eq_zero] using hv
    rwa [h, Submodule.mem_bot] at hv'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **A gap at the trivial connection for small perturbations.** -/
theorem exists_gap_hessianEnd_trivial [ConnectedSpace M] (P : PerturbationFamily e)
    {π : P.Element} (hπ : IsSmall P π) :
    ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ μ : ℝ, μ ≠ 0 → |μ| ≤ c → Function.Injective
      (hessianEnd P (s • π) (isConnection_trivial (M := M)) - μ • LinearMap.id :
        End ℝ (PairFields e)) := by
  obtain ⟨r, hr, hball⟩ := hπ
  have hnd : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate P (s • π) 0 := fun s hs => by
    refine (hball _ ?_).2.1
    change ‖s • π‖ < r
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg π) hs.2).trans_lt hr
  obtain ⟨C, hC0, hC⟩ := exists_norm_gradientDerivEnd_le_norm P
  have hcont : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s,
      ∀ v : PairFields e, ‖hessianEnd P (t • π) (isConnection_trivial (M := M)) v -
        hessianEnd P (s • π) (isConnection_trivial (M := M)) v‖ ≤
          ε * (‖v‖ + ‖hessianEnd P (s • π) (isConnection_trivial (M := M)) v‖) := by
    intro s _ ε hε
    have hρ : 0 < ε / (C * ‖π‖ + 1) := by positivity
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds s hρ)] with t ht v
    rw [hessianEnd_sub_element, ← sub_smul]
    refine (hC _ _ v).trans (mul_le_mul ?_ (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
      hε.le)
    rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (by positivity)] at ht
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg (t - s)]
  obtain ⟨c, hc, h⟩ := SpectralFlow.exists_pos_forall_eigenspace_eq_bot_of_eigenCount_eq
    (T := fun s : ℝ => hessianEnd P (s • π) (isConnection_trivial (M := M))) isCompact_Icc
    (fun s _ => (solvableOperator_hessianEnd P (s • π) isConnection_trivial).toRegularOperator)
    hcont fun s hs => eigenCount_hessianEnd_trivial (hnd s hs)
  exact ⟨c, hc, fun s hs μ hμ hle =>
    injective_sub_of_eigenspace_eq_bot (h s hs μ (abs_le.1 hle) hμ)⟩

omit [CompactSpace M] [T2Space M] in
/-- The derivative of the gradient of the zero perturbation vanishes. -/
theorem gradientDeriv_zero_eq (P : PerturbationFamily e) (A b : Form M) :
    P.gradientDeriv P.zero A b = 0 := by
  funext a x
  simp [PerturbationFamily.gradientDeriv, P.gradient_zero_eq]

/-- **The kernel in every frame has dimension three** on an integral homology sphere. -/
theorem eigenCount_frameHessian [ConnectedSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (e f : OrientedFrame o) :
    SpectralFlow.eigenCount ((Cylinder.frameHessian e f).toPMap ⊤) {0} = 3 := by
  obtain ⟨P⟩ := nonempty_perturbationSpace f
  have hnd := (hasOnlyTrivialReducible_zero P.toPerturbationFamily hM).2.1
  have hker : SpectralFlow.spectralSubspace ((Cylinder.frameHessian e f).toPMap ⊤) {0} =
      LinearMap.range ((Cylinder.frameFields e f).toLinearEquiv.toLinearMap ∘ₗ
        constantFields f) := by
    rw [SpectralFlow.spectralSubspace, iSup_singleton]
    ext u
    obtain ⟨v, rfl⟩ := (Cylinder.frameFields e f).surjective u
    rw [SpectralFlow.eigenspace_toPMap, End.mem_eigenspace_iff, zero_smul,
      Cylinder.frameHessian_apply, LinearIsometryEquiv.symm_apply_apply,
      (Cylinder.frameFields e f).map_eq_zero_iff]
    have heq : extendedHessianEnd (isConnection_trivial (M := M)) v =
        hessianEnd P.toPerturbationFamily P.zero (isConnection_trivial (M := M)) v :=
      toPair_injective <| by
        simp [toPair_hessianEnd, hessian, gradientDeriv_zero_eq]
    rw [heq, hessianEnd_trivial_eq_zero_iff hnd]
    simp [LinearMap.mem_range, (Cylinder.frameFields e f).injective.eq_iff]
  rw [SpectralFlow.eigenCount, hker, LinearMap.finrank_range_of_inj
    fun v w h => constantFields_injective ((Cylinder.frameFields e f).injective h)]
  simp

/-- **A gap along a smooth path of frames**, on the fields of one frame. -/
theorem exists_gap_frameHessian [ConnectedSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (F : ℝ → OrientedFrame o)
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ c > 0, ∀ t ∈ K, ∀ μ : ℝ, μ ≠ 0 → |μ| ≤ c → Function.Injective
      (Cylinder.frameHessian e (F t) - μ • LinearMap.id : End ℝ (PairFields e)) := by
  obtain ⟨c, hc, h⟩ := SpectralFlow.exists_pos_forall_eigenspace_eq_bot_of_eigenCount_eq
    (T := fun t => Cylinder.frameHessian e (F t)) hK
    (fun t _ => regularOperator_conj (solvableOperator_extendedHessianEnd (e := F t)
      isConnection_trivial).toRegularOperator _)
    (fun t _ ε hε => ((Cylinder.eventually_norm_frameHessian_sub_le F hF t hε).filter_mono
      nhdsWithin_le_nhds).mono fun s hs v => (hs v).trans_eq (by ring))
    fun t _ => eigenCount_frameHessian hM e (F t)
  exact ⟨c, hc, fun t ht μ hμ hle =>
    injective_sub_of_eigenspace_eq_bot (h t ht μ (abs_le.1 hle) hμ)⟩

end FarTopology.InstantonClosed
