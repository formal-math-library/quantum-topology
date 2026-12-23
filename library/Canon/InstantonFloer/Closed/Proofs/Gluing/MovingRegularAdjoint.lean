/-
The adjoint solutions along a regular solution of interpolating data without kernel.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopySections
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionOnto
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedAdjoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingInvariance

/-!
# The adjoint equation along a regular solution of interpolating data

Along a regular solution between irreducible non-degenerate points without kernel on sections
neither the moving equation nor the reversed one has a bounded solution and their indices cancel,
so both are onto.  So for a forcing with compact support the adjoint equation with gauge fixing has
an exponentially small solution, and by duality the integral of its form is at most a fixed
multiple of that of the forcing.

* `FarTopology.InstantonClosed.exists_reversed_onto`: both equations are onto.
* `FarTopology.InstantonClosed.exists_hasTestAdjoint_of_isRegularSolution`: the adjoint solutions.
* `FarTopology.InstantonClosed.exists_hasTestAdjoint_of_isRegular`: those of regular data.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- Solvable for every bounded right hand side means solvable with a linear bound, also for a
moving operator. -/
theorem exists_bound_of_pathRightHandSides_eq_top {S X : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {i : S →ₗ[ℝ] X}
    {A : ℝ → S →ₗ[ℝ] X} (hA : ∀ φ, Continuous fun t => A t φ) {B : ℝ →ᵇ (X →L[ℝ] X)}
    (h : pathRightHandSides i A B = ⊤) :
    ∃ C, 0 ≤ C ∧ ∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeakPath i A B f v ∧ ‖v‖ ≤ C * ‖f‖ := by
  have : CompleteSpace (weakGraph i A B) := (isClosed_weakGraph hA B).completeSpace_coe
  obtain ⟨C, hC, hpre⟩ := (graphMap i A B).exists_preimage_norm_le fun f => by
    have hf : f ∈ (graphMap i A B).range := by
      rw [range_graphMap, h]
      exact Submodule.mem_top
    exact hf
  refine ⟨C, hC.le, fun f => ?_⟩
  obtain ⟨x, rfl, hx⟩ := hpre f
  exact ⟨x.1.2, x.2, (norm_snd_le x.1).trans hx⟩

/-- Where the indices of an onto equation without kernel and of one without kernel cancel and the
second has a cokernel of finite dimension, the second is onto. -/
theorem pathRightHandSides_eq_top_of_index_add {S X : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {i : S →ₗ[ℝ] X} {A A' : ℝ → S →ₗ[ℝ] X}
    {B B' : ℝ → X →L[ℝ] X} (htop : pathRightHandSides i A B = ⊤)
    (hker : ∀ v : ℝ →ᵇ X, IsWeakPath i A B 0 v → v = 0)
    (hker' : ∀ v : ℝ →ᵇ X, IsWeakPath i A' B' 0 v → v = 0)
    (hsum : pathIndex i A B + pathIndex i A' B' = 0)
    [FiniteDimensional ℝ ((ℝ →ᵇ X) ⧸ pathRightHandSides i A' B')] :
    pathRightHandSides i A' B' = ⊤ := by
  have : Subsingleton ((ℝ →ᵇ X) ⧸ pathRightHandSides i A B) :=
    Submodule.Quotient.subsingleton_iff.2 htop
  have hb : pathSolutions i A B = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => hker v hv
  have hb' : pathSolutions i A' B' = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => hker' v hv
  rw [pathIndex, pathIndex, hb, hb', finrank_bot, finrank_zero_of_subsingleton] at hsum
  have h0 : finrank ℝ ((ℝ →ᵇ X) ⧸ pathRightHandSides i A' B') = 0 := by omega
  exact Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h0)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {α β : Form M} {L : ℝ → Form M}

/-- Along a regular solution the moving equation is onto. -/
theorem pathRightHandSides_eq_top_of_regular_term (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hflow : H.IsFlowLine α β L) {hα : IsConnection α} {hβ : IsConnection β}
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β)
    (hαi : Function.Injective (hessianEnd P π hα))
    (hβi : Function.Injective (hessianEnd P' π' hβ)) (hreg : IsRegularSolution H L)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hflow.1 t)) B) {C κ : ℝ}
    (hκ : 0 < κ) (hm : ∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t))
    (hp : ∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial (endTerm P' π' hβ)‖ ≤
      C * Real.exp (-κ * t)) :
    pathRightHandSides toCompletion (Cylinder.movingHessian e H.frame) B = ⊤ := by
  have hB' : IsZeroOrderPath isConnection_trivial
      (fun t => dampedTerm H (fun _ => 0) t (hflow.1 t)) B := by
    convert hB using 1
    exact funext fun t => by simp [dampedTerm]
  exact (isRegularSolution_iff H hflow hB' (dm := 0) (dp := 0) (hα := hα) (hβ := hβ) hκ
    (fun t ht => by simpa [shiftedEndTerm] using hm t ht)
    (fun t ht => by simpa [shiftedEndTerm] using hp t ht) hαn hβn
    (by simpa [shiftedHessianEnd] using hαi) (by simpa [shiftedHessianEnd] using hβi)
    (isBddSmooth_const 0) (fun _ _ => by simp) hM).1 hreg

/-- **Both equations are onto** along a regular solution without kernel, with the reversed term and
its rates. -/
theorem exists_reversed_onto (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hflow : H.IsFlowLine α β L) {hα : IsConnection α} {hβ : IsConnection β}
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β)
    (hαi : Function.Injective (hessianEnd P π hα))
    (hβi : Function.Injective (hessianEnd P' π' hβ)) (hreg : IsRegularSolution H L)
    (hker : ∀ v ∈ sections e, H.linearizedOperator L v = 0 → v = 0) :
    ∃ (B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ),
      0 < κ ∧
      IsZeroOrderPath isConnection_trivial (fun t => transposeTerm H (-t) (hflow.1 (-t))) B' ∧
      (∀ t, 0 ≤ t → ‖B' t - endTerm P π hα‖ ≤ C * Real.exp (-κ * t)) ∧
      (∀ t, t ≤ 0 → ‖B' t - movedTerm e e' isConnection_trivial (endTerm P' π' hβ)‖ ≤
        C * Real.exp (κ * t)) ∧
      (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) ∧
      pathRightHandSides toCompletion (Cylinder.movingHessian e H.frame) B = ⊤ ∧
      pathRightHandSides toCompletion (fun t => Cylinder.movingHessian e H.frame (-t)) B' = ⊤ := by
  obtain ⟨B, C, κ, hκ, hB, hm, hp, hBm, hBp⟩ := exists_homotopyPath H α β hflow hα hβ
  obtain ⟨B', C', hB', hadj, hp', hm'⟩ := exists_reversed_rates H hflow.1 hα hβ hB hκ hm hp
  obtain ⟨μm, μp, hgm1, hgp1, hgm2, hgp2⟩ := exists_endGaps H hα hβ hαi hβi
  obtain ⟨hsum, hfin⟩ := pathIndex_reversed H hM hα hβ hαi hβi (endTerm_coe hα)
    (endTerm_coe hβ) hBm hBp
    (tendsto_atTop_of_norm_sub_le hκ hp') (tendsto_atBot_of_norm_sub_le hκ hm')
  have htop := pathRightHandSides_eq_top_of_regular_term H hM hflow hαn hβn hαi hβi hreg hB hκ hm hp
  have hfwd : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B 0 x → x = 0 := fun x hx => by
    obtain ⟨u, hu, hDu, hux⟩ :=
      exists_sections_eq_homotopy H hflow.1 hB hκ hp hm hgp1 hgm1 hx
    obtain rfl : u = 0 := Subtype.ext (hker _ hu (funext hDu))
    exact BoundedContinuousFunction.ext fun t => (hux t).symm.trans (by simp [movingField])
  have hF' : ∀ a b, IsSmoothFamily fun t x => e.transition (H.frame (-t)) x a b := fun a b =>
    (H.smooth_frame a b).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hrev : ∀ x : ℝ →ᵇ Completion (PairFields e), IsWeakPath toCompletion
      (fun t => Cylinder.movingHessian e H.frame (-t)) B' 0 x → x = 0 := fun x hx =>
    eq_zero_of_isStrongPath_reversed hadj htop
      (isStrongPath_of_isWeakPath (F := fun t => H.frame (-t)) hF' zero_le_one
        (fun t ht => by rw [H.frame_right _ (by linarith), H.frame_right _ (by norm_num)])
        (fun t ht => by rw [H.frame_left _ (by linarith), H.frame_left _ (by norm_num)])
        hB' hκ hp' hm' hgm2 hgp2 hx)
  exact ⟨B, B', C', κ, hκ, hB', hp', hm', hadj, htop,
    pathRightHandSides_eq_top_of_index_add htop hfwd hrev hsum⟩

/-- The forcing over the root of the density, with the bound of its integral. -/
theorem exists_forcing_over_root {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hb : ∀ t x, |invRootWeight H t x| ≤ Cr) {ρ : ℝ → ℝ} (b : formFields e) {l r : ℝ}
    (hlr : l ≤ r) (hρ : ContDiff ℝ ∞ ρ) (hρs : ∀ t, t ∉ Icc l r → ρ t = 0) :
    ∃ (g : ℝ → PairFields e) (L' : ℝ),
      (∀ t, g t = scaleFields e (invRootWeight H t) (-(ρ t • b) : formFields e).1) ∧
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g ∧
      (∀ t, L' ≤ |t| → g t = 0) ∧
      ∀ S, 0 ≤ S → ∫ t in -S..S, ‖g t‖ ≤ Cr * ∫ t in l..r, ‖ρ t • b‖ := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.intro (isCompact_Icc (a := l) (b := r)) hρs
  have hbp : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => ((-(ρ t • b) : formFields e) : PairFields e) := fun n j => by
    simpa using (isBddSmooth_of_hasCompactSupport hρ hρc j).map
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (-(SolvableOperator.embed
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) n b.1)))
  have hg := isBddFieldPath_invRootWeight H hbp
  refine ⟨_, |l| + |r| + 1, fun t => rfl, hg, fun t ht => ?_, fun S hS => ?_⟩
  · have hρ0 : ρ t = 0 := hρs t fun hm => by
      linarith [abs_le.2 (show -(|l| + |r|) ≤ t ∧ t ≤ |l| + |r| from
        ⟨by linarith [hm.1, neg_abs_le l, abs_nonneg r],
          by linarith [hm.2, le_abs_self r, abs_nonneg l]⟩)]
    simp [hρ0]
  have hgc := (hg 0 0).continuous.norm
  simp only [SolvableOperator.embed_zero, Completion.norm_coe] at hgc
  have hqc : Continuous fun t => ‖ρ t • b‖ := (hρ.continuous.smul continuous_const).norm
  refine (intervalIntegral.integral_mono_on (by linarith) (hgc.intervalIntegrable _ _)
    ((hqc.const_mul Cr).intervalIntegrable _ _) fun t _ =>
      (norm_invRootWeight_le H hCr hb t _).trans_eq (by rw [norm_neg])).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hCr
  rw [← integral_eq_intervalIntegral_of_forall hlr fun t ht => by simp [hρs t ht],
    intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral (hqc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := l) (b := r)) fun t ht => by simp [hρs t ht]))
    (ae_of_all _ fun t => norm_nonneg _)

/-- **The adjoint solutions** along a regular solution without kernel between irreducible
non-degenerate points, with no test path. -/
theorem exists_hasTestAdjoint_of_isRegularSolution
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {K : ℝ}
    (hD : IsSliceData e H.frame H.baseGradient K)
    (hflow : H.IsFlowLine α β L) (hα : IsConnection α) (hβ : IsConnection β)
    (hαirr : IsIrreducible e α) (hβirr : IsIrreducible e' β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β)
    (hreg : IsRegularSolution H L)
    (hker : ∀ v ∈ sections e, H.linearizedOperator L v = 0 → v = 0) :
    ∃ c, 0 ≤ c ∧ HasTestAdjoint hD hflow.1 0 c := by
  have hαi := injective_hessianEnd_of_isNondegenerate hα hαirr hαn
  have hβi := injective_hessianEnd_of_isNondegenerate hβ hβirr hβn
  obtain ⟨B, B', C', κ, hκ, hB', hp', hm', hadj, htop, htop'⟩ :=
    exists_reversed_onto H hM hflow hαn hβn hαi hβi hreg hker
  obtain ⟨μm, μp, -, -, hgm, hgp⟩ := exists_endGaps H hα hβ hαi hβi
  obtain ⟨C, hC, hsolve⟩ := exists_bound_of_pathRightHandSides_eq_top
    (continuous_apply_of_relative (eventually_norm_movingHessian_sub_le H.frame H.smooth_frame))
    htop
  obtain ⟨Cr, hCr1, hCr⟩ := exists_rootWeight_bound H
  have hCr0 : 0 ≤ Cr := zero_le_one.trans hCr1
  refine ⟨Cr * (C * Cr), by positivity, fun ρ b l r hlr hρ hρs => ?_⟩
  obtain ⟨g, L', hgd, hg, hgL, hgN⟩ :=
    exists_forcing_over_root H hCr0 (fun t x => (hCr t x).2) b hlr hρ hρs
  obtain ⟨D, hD'⟩ := (hg 0 0).exists_bound
  have hgc := (hg 0 0).continuous
  simp only [SolvableOperator.embed_zero] at hD' hgc
  obtain ⟨f, hf⟩ : ∃ f : ℝ →ᵇ Completion (PairFields e),
      ⇑f = fun t => -(g (-t) : Completion (PairFields e)) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => -(g (-t) : Completion (PairFields e)))
      (hgc.comp continuous_neg).neg D fun t => by rw [norm_neg]; exact hD' (-t), rfl⟩
  obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 (htop' ▸ Submodule.mem_top :
    f ∈ pathRightHandSides toCompletion (fun t => Cylinder.movingHessian e H.frame (-t)) B')
  rw [hf] at hx
  obtain ⟨rate, w, hrate, hwb, hlim, hw⟩ :=
    exists_reversed_strongFields H hflow.1 hB' hκ hp' hm' hgm hgp hg hgL (x := x) hx
  obtain ⟨u, hu, hfp, hu0, hud⟩ :=
    exists_decayingPairPath hrate (isBddFieldPath_adjointField H hwb)
  obtain ⟨hrow1, hrow2⟩ := adjointField_rows H hD hflow.1 hgd hw hu hfp
  refine ⟨u, hu, 0, hu0, hud, hrow1, fun t x => ?_, fun R hR => ?_⟩
  · rw [zero_smul, sub_zero]
    simpa using hrow2 t x
  have hint : ∫ t in -R..R, ‖toCompletion (S := PairFields e) (w t)‖ ≤
      C * (Cr * ∫ t in l..r, ‖ρ t • b‖) := by
    refine integral_norm_le_of_reversed (A := Cylinder.movingHessian e H.frame) (B' := B') hadj hC
      hsolve (g := fun t => (g t : Completion (PairFields e))) hgc (fun t => ?_)
      (by simpa only [toCompletion_apply, Completion.norm_coe] using hlim)
      (fun S hS => by simpa only [Completion.norm_coe] using hgN S hS) hR
    refine (hw t).congr_deriv ?_
    rw [toCompletion_apply, hB'.apply_coe]
    simp only [Cylinder.movingHessian, LinearMap.neg_apply, LinearMap.comp_apply,
      toCompletion_apply, neg_neg, ← Completion.coe_neg, ← Completion.coe_add]
    exact congrArg _ (by abel)
  simp only [toCompletion_apply, Completion.norm_coe] at hint
  have hwc := (continuous_iff_continuousAt.2 fun t => (hw t).continuousAt).norm
  simp only [Completion.norm_coe] at hwc
  have hvc := (continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_formProj_fieldPath hu t).continuousAt).norm
  refine (intervalIntegral.integral_mono_on (by linarith) (hvc.intervalIntegrable _ _)
    ((hwc.const_mul Cr).intervalIntegrable _ _) fun t _ => ?_).trans ?_
  · rw [hfp, formProj_adjointField]
    exact (norm_scaleFields_le _ hCr0 (fun x => (hCr t x).1) _).trans
      (mul_le_mul_of_nonneg_left (norm_formProj_le _) hCr0)
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hint hCr0).trans_eq (by ring)

/-- **The adjoint solutions** along the solutions without kernel of regular data between
admissible perturbations. -/
theorem exists_hasTestAdjoint_of_isRegular (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hreg : H.IsRegular) {K : ℝ}
    (hD : IsSliceData e H.frame H.baseGradient K) (hα : α ∈ criticalSet P π)
    (hαirr : IsIrreducible e α) (hβ : β ∈ criticalSet P' π') (hβirr : IsIrreducible e' β)
    (hflow : H.IsFlowLine α β L)
    (hker : ∀ v ∈ sections e, H.linearizedOperator L v = 0 → v = 0) :
    ∃ c, 0 ≤ c ∧ HasTestAdjoint hD hflow.1 0 c :=
  exists_hasTestAdjoint_of_isRegularSolution H hM hD hflow hα.1 hβ.1 hαirr hβirr
    (hπ.2.1 _ hα) (hπ'.2.1 _ hβ) (fun w hw => hreg α hα β hβ L hflow w hw) hker

end FarTopology.InstantonClosed

end
