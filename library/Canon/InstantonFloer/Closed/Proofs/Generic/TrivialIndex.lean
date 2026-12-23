/-
The trivial solution of interpolating data is regular if it has no kernel.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.RateDamping
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionOnto
import Canon.InstantonFloer.Closed.Proofs.Grading.DampedIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CoefficientElement

/-!
# The trivial solution without kernel is regular

Between the trivial connections of two small perturbations the equation with a small negative
damping has index zero, both flows to the ends being those of constant paths.  So if no decaying
section solves the damped equation, the equation is onto and the trivial solution is regular.

## Main results

* `FarTopology.InstantonClosed.isFlowLine_trivial`: the trivial solution.
* `FarTopology.InstantonClosed.exists_pathIndex_damped_trivial_eq_zero`: index zero.
* `FarTopology.InstantonClosed.isRegularSolution_trivial_of_kernel_eq_zero`: its regularity.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [T2Space M] in
/-- The gradient of the data vanishes at the trivial connection. -/
theorem baseGradient_trivial (t : ℝ) : H.baseGradient t 0 = 0 := by
  have h : (fun a x => ∑' i, H.coeff t i • P.grad i (0 : Form M) a x) = (0 : Form M) :=
    gradient_zero P (coeffElement H t)
  simp only [Homotopy.baseGradient, h, matForm_zero_right, gradient_zero, smul_zero, add_zero]

omit [T2Space M] in
/-- **The trivial solution** of interpolating data. -/
theorem isFlowLine_trivial : H.IsFlowLine 0 0 fun _ => 0 := by
  have hexp : ∀ S : Set ℝ, IsExpSmall e S fun _ => (0, (0 : Form M) - 0) := fun S => by
    have hz : ∀ j, timeDeriv^[j] (fun _ : ℝ => ((0 : M → ℍ[ℝ]), (0 : Form M))) =
        fun _ => (0, 0) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        funext t
        simp [timeDeriv]
        exact ⟨rfl, rfl⟩
    refine ⟨1, one_pos, fun j w => ⟨0, fun t _ x => ?_⟩⟩
    have hw : ∀ w : List (Fin 3), e.iteratedDeriv w (0 : M → ℍ[ℝ]) x = 0 := fun w => by
      have : e.iteratedDeriv w (0 : M → ℍ[ℝ]) = 0 := by
        induction w with
        | nil => rfl
        | cons i w ih =>
          funext y
          simp only [InstantonFloer.Closed.OrientedFrame.iteratedDeriv] at ih ⊢
          rw [List.foldr_cons, ih]
          exact deriv_const' e i 0 y
      rw [this]; rfl
    rw [sub_self, hz]
    simp [hw]
  refine ⟨fun _ => isConnection_trivial, fun a => contMDiff_const, fun t a x => ?_, hexp _, hexp _⟩
  have hd : ∀ b, (H.frame t).deriv b (0 : M → ℍ[ℝ]) x = 0 := fun b => deriv_const' _ b 0 x
  simp [Homotopy.gradient, matForm_zero_right, baseGradient_trivial, starCurvature, hd,
    Ring.lie_def]

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- **The cokernel with damped ends has finite dimension.** -/
theorem finiteDimensional_pathCokernel_damped {α β : Form M} {hα : IsConnection α}
    {hβ : IsConnection β} {dm dp : ℝ} (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β)
    (hαi : Function.Injective (shiftedHessianEnd P π hα dm 0))
    (hβi : Function.Injective (shiftedHessianEnd P' π' hβ dp 0))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (htm : Tendsto B atBot (𝓝 (shiftedEndTerm P π hα dm)))
    (htp : Tendsto B atTop
      (𝓝 (movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hβ dp)))) :
    FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
      pathRightHandSides toCompletion (movingHessian e H.frame) B) := by
  obtain ⟨Gp, Gm, hGp, hGm⟩ := exists_isEndOperator_dampedEnds H hαn hβn hαi hβi
  have hclamp : movingHessian e H.frame =
      fun t => movingHessian e H.frame (max 0 (min 1 t)) := funext fun t => by
    rcases le_total t 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h), movingHessian, movingHessian,
        H.frame_left t h, H.frame_left 0 le_rfl]
    rcases le_total 1 t with h1 | h1
    · rw [min_eq_left h1, max_eq_right zero_le_one, movingHessian, movingHessian,
        H.frame_right t h1, H.frame_right 1 le_rfl]
    · rw [min_eq_right h1, max_eq_right h]
  have hfr := (isFredholm_graphMap_comp (inner_movingHessian (e := e) H.frame)
    (eventually_norm_movingHessian_sub_le H.frame H.smooth_frame)
    (exists_eigenBasis_movingHessian H.frame) hGp hGm htp htm
    (θ := fun t => max 0 (min 1 t)) (a := 1) (by fun_prop)
    (fun t ht => by rw [min_eq_right (by linarith), max_eq_left (by linarith)])
    (fun t ht => by rw [min_eq_left ht, max_eq_right zero_le_one])).finite_coker
  rw [hclamp]
  exact Module.Finite.equiv (Submodule.quotEquivOfEq _ _ range_graphMap)

/-- **The index at the trivial connections is zero** for small negative damping at the ends. -/
theorem exists_pathIndex_damped_trivial_eq_zero (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) (hπ' : IsSmall P' π') : ∃ δ₀ > 0, ∀ dm dp : ℝ, dm ∈ Ico (-δ₀) 0 →
      dp ∈ Ico (-δ₀) 0 →
      Function.Injective (shiftedHessianEnd P π (isConnection_trivial (M := M)) dm 0) ∧
      Function.Injective (shiftedHessianEnd P' π' (isConnection_trivial (M := M)) dp 0) ∧
      ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Tendsto B atBot (𝓝 (shiftedEndTerm P π isConnection_trivial dm)) →
        Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial
          (shiftedEndTerm P' π' isConnection_trivial dp))) →
        pathIndex toCompletion (movingHessian e H.frame) B = 0 := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have hnd : IsNondegenerate P π 0 := by
    obtain ⟨r, hr, hball⟩ := hπ
    exact (hball π hr).2.1
  have hnd' : IsNondegenerate P' π' 0 := by
    obtain ⟨r, hr, hball⟩ := hπ'
    exact (hball π' hr).2.1
  obtain ⟨δa, hδa, hinja⟩ := exists_injective_shifted P π h0 hnd
  obtain ⟨δb, hδb, hinjb⟩ := exists_injective_shifted P' π' h0 hnd'
  refine ⟨min δa δb, lt_min hδa hδb, fun dm dp hdm hdp => ?_⟩
  have hsm := hdm.2
  have hsp := hdp.2
  have ham : |dm| ≤ δa := by
    rw [abs_of_neg hsm]; linarith [hdm.1, min_le_left δa δb]
  have hap : |dp| ≤ δb := by
    rw [abs_of_neg hsp]; linarith [hdp.1, min_le_right δa δb]
  have hαi := hinja dm 0 hsm.ne ham (by simpa using hδa.le)
  have hβi := hinjb dp 0 hsp.ne hap (by simpa using hδb.le)
  refine ⟨hαi, hβi, fun B htm htp => ?_⟩
  have hC := isPath_segment (M := M) h0 h0
  obtain ⟨c₀, hc₀, hadd⟩ := exists_pathIndex_damped_eq_add H hM hnd hnd' hαi hβi htm htp
  obtain ⟨c₁, hc₁, hgap⟩ := exists_gap_hessianEnd_trivial P hπ
  obtain ⟨c₂, hc₂, hgap'⟩ := exists_gap_hessianEnd_trivial P' hπ'
  set c := min (min c₀ (min c₁ c₂)) (min δa δb)
  have hc : 0 < c := lt_min (lt_min hc₀ (lt_min hc₁ hc₂)) (lt_min hδa hδb)
  obtain ⟨⟨hcc₀, hcc₁, hcc₂⟩, hca, hcb⟩ :
      (c ≤ c₀ ∧ c ≤ c₁ ∧ c ≤ c₂) ∧ c ≤ δa ∧ c ≤ δb := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff]
  have hneg : ∀ {p b : ℝ}, p < 0 → |p| ≤ b → c ≤ b → ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) * p + u * -c ≠ 0 ∧ |(1 - u) * p + u * -c| ≤ b ∧ |u * -c| ≤ b := by
    intro p b hp hpb hcb u hu
    rw [abs_le] at hpb ⊢
    refine ⟨(Convex.combo_le_max p (-c) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
      |>.trans_lt (max_lt hp (neg_lt_zero.2 hc))).ne, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hu.1, hu.2]
    · nlinarith [hu.1, hu.2]
    · rw [abs_le]
      constructor <;> nlinarith [hu.1, hu.2]
  have hzero : ∀ {f : OrientedFrame o} (Q : PerturbationFamily f) (ρ : Q.Element) {n : ℤ},
      SpectralFlow.IsSpectralFlow
        (fun t : ℝ => shiftedHessian Q ρ c ((1 - t) • (0 : Form M) + t • 0)) 0 1 n → n = 0 :=
    fun Q ρ n hn => by
      simp only [smul_zero, add_zero] at hn
      exact hn.eq_zero_of_constant
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π c hC
  obtain ⟨n', hn'⟩ := exists_isSpectralFlow_shiftedHessian P' π' c hC
  obtain ⟨B₂, h2m, h2p, hcong⟩ := exists_index_movingHessian_eq e (H.frame_right 1 le_rfl)
    (tendsto_stepPath (c • ContinuousLinearMap.id ℝ _)
      (movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' h0 dp))).1
    (tendsto_stepPath _ _).2 (Lm' := c • ContinuousLinearMap.id ℝ _)
    (Lp' := shiftedEndTerm P' π' h0 dp) (fun v => by simp)
    fun v => movedTerm_trivial_coe e e' _ v
  rw [hadd c ⟨hc, hcc₀⟩, hcong, index_damped_leave P π h0
      (fun s hs => hgap s hs c hc.ne' (by rwa [abs_of_pos hc]))
      (fun u hu => by
        obtain ⟨h, h', h''⟩ := hneg hsm ham hca u hu
        exact hinja _ _ h h' h'') (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2 hC hn,
      index_damped_arrive P' π' (fun s hs => hgap' s hs c hc.ne' (by rwa [abs_of_pos hc])) h0 rfl
        h2m h2p hC.2.2.1 (continuous_of_isPath hC) hC.1 hC.2.1 continuous_const continuous_const
        rfl rfl (fun u hu => by
          obtain ⟨h, h', h''⟩ := hneg hsp hap hcb u hu
          exact hinjb _ _ h h' h'')
        (isSpectralFlow_shiftedHessianEnd_of_shiftedHessian P' π' hC hn'),
      hzero P π hn, hzero P' π' hn', neg_zero, add_zero]

/-- **The trivial solution is regular if it has no kernel** for the negative dampings. -/
theorem isRegularSolution_trivial_of_kernel_eq_zero
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) (hπ' : IsSmall P' π')
    {δ : ℝ} (hδ : 0 < δ)
    (hker : ∀ (d : ℝ → ℝ) (dm dp : ℝ), (∀ j, IsBddSmooth j d) → (∀ t, t ≤ -2 → d t = dm) →
      (∀ t, 2 ≤ t → d t = dp) → dm ∈ Ico (-δ) 0 → dp ∈ Ico (-δ) 0 →
      (∀ t x, deriv d t ≤ d t * (pathVelocity e H.frame t x).trace) →
      ∀ u ∈ sections e,
        (∀ t, H.linearizedOperator (fun _ => 0) u t - (d t • (u t).1, 0) = 0) → u = 0) :
    IsRegularSolution H fun _ => 0 := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have hflow := isFlowLine_trivial H
  have hnd : IsNondegenerate P π 0 := by
    obtain ⟨r, hr, hball⟩ := hπ
    exact (hball π hr).2.1
  have hnd' : IsNondegenerate P' π' 0 := by
    obtain ⟨r, hr, hball⟩ := hπ'
    exact (hball π' hr).2.1
  obtain ⟨δ₀, hδ₀, hindex⟩ := exists_pathIndex_damped_trivial_eq_zero H hM hπ hπ'
  obtain ⟨d, dm, dp, hd, hdm, hdp, hrate, hsm, ham, hsp, hap⟩ :=
    exists_rateDamping H (σ := -1) (.inr rfl) (lt_min hδ hδ₀)
  replace hsm : dm < 0 := by linarith
  replace hsp : dp < 0 := by linarith
  simp only [le_min_iff] at ham hap
  obtain ⟨hαi, hβi, hindex⟩ :=
    hindex dm dp ⟨(abs_le.1 ham.2).1, hsm⟩ ⟨(abs_le.1 hap.2).1, hsp⟩
  obtain ⟨B, C, κ, hκ, hB, hm, hp, htm, htp⟩ := exists_dampedPath H hflow h0 h0 hd hdm hdp
  refine isRegularSolution_of_pathRightHandSides_eq_top H hflow hB hκ hm hp hnd hnd' hαi hβi ?_
  have hbot : pathSolutions toCompletion (movingHessian e H.frame) B = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => by
      obtain ⟨u, hu, hDu, hux⟩ := exists_damped_section H hflow hB hκ hm hp hnd hnd' hαi hβi
        (g := 0) ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)) (x := x) (by
          rw [show (fun t => (movingField H (0 : smoothPaths M) t : Completion (PairFields e))) = 0
            from funext fun t => by simp [movingField]]
          exact hx)
      have hu0 : u = 0 := Subtype.ext (hker d dm dp hd hdm hdp
        ⟨(abs_le.1 ham.1).1, hsm⟩ ⟨(abs_le.1 hap.1).1, hsp⟩ hrate _ hu fun t => (hDu t).trans rfl)
      exact BoundedContinuousFunction.ext fun t => by simp [← hux, hu0, movingField]
  have := finiteDimensional_pathCokernel_damped H hnd hnd' hαi hβi htm htp
  have h := hindex B htm htp
  rw [pathIndex, hbot, finrank_bot, Nat.cast_zero, zero_sub, neg_eq_zero, Nat.cast_eq_zero] at h
  exact Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h)

end FarTopology.InstantonClosed

end
