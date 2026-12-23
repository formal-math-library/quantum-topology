/-
A solution of interpolating data is regular exactly when its damped weak equation is onto.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyDampedPath
import Canon.InstantonFloer.Closed.Proofs.Generic.FunctionRow
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularHomotopy
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularOpen
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyKernelIndex

/-!
# Regular solutions of interpolating data as onto equations

Let the damping be such that the Hessians of the ends, shifted by it on the functions, are
injective.  A bounded solution of the reversed damped equation is orthogonal to the range, and its
function part vanishes.  So if no decaying section without function part is orthogonal to the range,
which holds where the 1-form row is onto, the damped equation is onto all bounded paths by the count
of the cokernels.  Conversely the damping does not touch the 1-form row, and bounded solutions with
a section on the right are sections.  So regularity is that of a bounded equation.

## Main results

* `FarTopology.InstantonClosed.pathRightHandSides_eq_top_of_orthogonal_eq_zero`: onto.
* `FarTopology.InstantonClosed.isRegularSolution_of_pathRightHandSides_eq_top`: regular.
* `FarTopology.InstantonClosed.isRegularSolution_of_orthogonal_eq_zero`: regular without cokernel.
* `FarTopology.InstantonClosed.isRegularSolution_iff`: the equivalence.
* `FarTopology.InstantonClosed.isRegularSolution_of_no_cokernel`: regularity free of the damping.
-/

open Set Module Filter MeasureTheory Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {α β : Form M} {A : ℝ → Form M} (hflow : H.IsFlowLine α β A)
  {d : ℝ → ℝ} {dm dp : ℝ}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB : IsZeroOrderPath isConnection_trivial (fun t => dampedTerm H d t (hflow.1 t)) B)
  {hα : IsConnection α} {hβ : IsConnection β} {C κ : ℝ} (hκ : 0 < κ)
  (hm : ∀ t, t ≤ 0 → ‖B t - shiftedEndTerm P π hα dm‖ ≤ C * Real.exp (κ * t))
  (hp : ∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial
    (shiftedEndTerm P' π' hβ dp)‖ ≤ C * Real.exp (-κ * t))
  (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β)
  (hαi : Function.Injective (shiftedHessianEnd P π hα dm 0))
  (hβi : Function.Injective (shiftedHessianEnd P' π' hβ dp 0))

include hflow hB hκ hm hp hαn hβn hαi hβi

/-- **A solution with an onto damped equation is regular**: the fields of a decaying section are a
bounded path, and the damping does not touch the 1-form row. -/
theorem isRegularSolution_of_pathRightHandSides_eq_top
    (h : pathRightHandSides toCompletion (movingHessian e H.frame) B = ⊤) :
    IsRegularSolution H A := by
  intro w hw
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hw
  set g : smoothPaths M := ⟨w, mem_smoothPaths_of_exp_smul hb⟩
  have hwb := coe_pathPairFields_mem_weightedBounded (e := e) (u := g) H.smooth_frame (a := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hb
  obtain ⟨hc, ⟨Dm, hDm⟩, ⟨Dp, hDp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hwb
  obtain ⟨⟨f, x⟩, hx, hfx⟩ : BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => (movingField H g t : Completion (PairFields e))) hc (|Dm| + |Dp|) (fun t => by
        rcases le_total t 0 with ht | ht
        · refine (hDm t ht).trans ((mul_le_mul_of_nonneg_right (le_abs_self Dm)
            (Real.exp_pos _).le).trans ?_)
          exact (mul_le_of_le_one_right (abs_nonneg Dm)
            (Real.exp_le_one_iff.2 (by nlinarith))).trans (le_add_of_nonneg_right (abs_nonneg Dp))
        · refine (hDp t ht).trans ((mul_le_mul_of_nonneg_right (le_abs_self Dp)
            (Real.exp_pos _).le).trans ?_)
          exact (mul_le_of_le_one_right (abs_nonneg Dp)
            (Real.exp_le_one_iff.2 (by nlinarith))).trans (le_add_of_nonneg_left (abs_nonneg Dm)))
      ∈ pathRightHandSides toCompletion (movingHessian e H.frame) B := h ▸ Submodule.mem_top
  replace hfx : f = _ := hfx
  subst hfx
  obtain ⟨u, hu, hDu, -⟩ :=
    exists_damped_section H hflow hB hκ hm hp hαn hβn hαi hβi (g := g) hw (x := x) hx
  refine ⟨u, hu, fun t => ?_⟩
  simpa [g] using congrArg Prod.snd (hDu t)

/-- Bounded solutions of the homogeneous damped equation are decaying strong solutions. -/
theorem isStrongPath_of_isWeakPath_damped (hdc : ContDiff ℝ ∞ d)
    {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (movingHessian e H.frame) B 0 x) :
    IsStrongPath toCompletion (movingHessian e H.frame) B x := by
  obtain ⟨u, hu, hDu, hux⟩ := exists_damped_section H hflow hB hκ hm hp hαn hβn hαi hβi (g := 0)
    ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)) (x := x) (by
      rw [show (fun t => (movingField H (0 : smoothPaths M) t : Completion (PairFields e))) = 0
        from funext fun t => by simp [movingField]]
      exact hx)
  obtain ⟨y, hy, -, hys⟩ := exists_isStrongPath_damped H hflow.1 hdc hB.apply_coe hu fun t =>
    (hDu t).trans rfl
  rwa [show y = x from BoundedContinuousFunction.ext fun t => (hy t).trans (hux t)] at hys

variable (hd : ∀ j, IsBddSmooth j d)
  (hrate : ∀ t x, deriv d t ≤ d t * (pathVelocity e H.frame t x).trace)
include hd hrate

/-- Without cokernel the reversed equation has no bounded solution. -/
theorem eq_zero_of_reversed_of_orthogonal_eq_zero
    (hker : ∀ c ∈ sections e, (∀ t x, (c t).1 x = 0) →
      (∀ u ∈ sections e, ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) → c = 0)
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x) : x = 0 := by
  have hdc : ContDiff ℝ ∞ d := contDiff_of_forall_isBddSmooth hd
  obtain ⟨Qd, hQd⟩ := (hd 0).exists_bound
  obtain ⟨B₀, -, -, -, hB₀, -⟩ := exists_homotopyPath H α β hflow hα hβ
  obtain ⟨u, hu, hux⟩ :=
    exists_damped_reversed_section H hflow hB hκ hm hp hαn hβn hαi hβi hd hadj hx
  have horth := fun v hv => integral_pairInner_damped_eq_zero_of_reversed H hflow.1
    (fun v hv => linearizedOperator_mem_smoothPaths H hflow.1 hB₀ hv) hdc hB.apply_coe hadj hx hu
    hux (u := v) hv
  have hfst := path_fst_eq_zero_of_damped_orthogonal H.smooth_frame (hasChainRule_baseGradient H)
    (fun _ hg t _ hB => baseGradient_gaugeTransform H hg t hB) zero_le_one
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hflow
    (fun t => (hdc.differentiable (by simp) t).hasDerivAt) (hdc.continuous_deriv (by simp)) hrate
    ⟨Qd, fun t => by simpa [Real.norm_eq_abs] using hQd t⟩ (rootDensity_smul_mem_sections H hu)
    horth
  refine eq_zero_of_rootDensity_smul_eq_zero H hux (hker _ (rootDensity_smul_mem_sections H hu)
    hfst fun v hv => (integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall
      fun z => ?_))).trans (horth v hv))
  simp [pairInner, show rootDensity e (H.frame t) z • ((u : PairPath M) t).1 z = 0 from hfst t z]

/-- **Onto without cokernel.**  Over an integral homology sphere the damped equation is onto if no
decaying section without function part is orthogonal to the range of the linearised operator. -/
theorem pathRightHandSides_eq_top_of_orthogonal_eq_zero
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hker : ∀ c ∈ sections e, (∀ t x, (c t).1 x = 0) →
      (∀ u ∈ sections e, ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) → c = 0) :
    pathRightHandSides toCompletion (movingHessian e H.frame) B = ⊤ := by
  obtain ⟨C', κ', hκ', hm', hp', htm, htp⟩ := exists_exp_rates_of_outside B (R := 0) hκ
    (fun t ht => hm t (by linarith)) hp
  obtain ⟨μp, μm, hgp, hgm⟩ := exists_isEndGap_dampedEnds H hαn hβn hαi hβi
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hgp.pos)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by simpa using hgm.pos)
  rw [zero_smul, add_zero] at hGp hGm
  rw [show movingHessian e H.frame (-1) = movingHessian e H.frame 0 by
    rw [movingHessian, movingHessian, H.frame_left (-1) (by norm_num), H.frame_left 0 le_rfl]]
    at hGm
  obtain ⟨c, hc, hgap⟩ := exists_gap_frameHessian hM H.frame H.smooth_frame
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨B', hadj, hB'p, hB'm⟩ := exists_adjointPath_ends B htm htp
    (adjoint_eq_self_of_coe
      (S := extendedHessianEnd isConnection_trivial - shiftedHessianEnd P π hα dm 0)
      (shiftedEndTerm_coe hα dm) ((isSymmetric_extendedHessianEnd isConnection_trivial).sub
        (solvableOperator_shiftedHessianEnd hα dm 0).isSymmetric))
    (adjoint_movedTerm_trivial e e' (adjoint_eq_self_of_coe
      (S := extendedHessianEnd isConnection_trivial - shiftedHessianEnd P' π' hβ dp 0)
      (shiftedEndTerm_coe hβ dp) ((isSymmetric_extendedHessianEnd isConnection_trivial).sub
        (solvableOperator_shiftedHessianEnd hβ dp 0).isSymmetric)))
  have hrev : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x → x = 0 := fun x =>
    eq_zero_of_reversed_of_orthogonal_eq_zero H hflow hB hκ hm hp hαn hβn hαi hβi hd hrate hker
      hadj
  have hstrong : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e H.frame) B 0 x →
        IsStrongPath toCompletion (movingHessian e H.frame) B x := fun x =>
    isStrongPath_of_isWeakPath_damped H hflow hB hκ hm hp hαn hβn hαi hβi
      (contDiff_of_forall_isBddSmooth hd)
  have hclamp : movingHessian e H.frame =
      fun t => movingHessian e H.frame (max 0 (min 1 t)) := funext fun t => by
    rcases le_total t 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h), movingHessian, movingHessian,
        H.frame_left t h, H.frame_left 0 le_rfl]
    rcases le_total 1 t with h1 | h1
    · rw [min_eq_left h1, max_eq_right zero_le_one, movingHessian, movingHessian,
        H.frame_right t h1, H.frame_right 1 le_rfl]
    · rw [min_eq_right h1, max_eq_right h]
  rw [hclamp] at hstrong hrev ⊢
  refine pathRightHandSides_eq_top_of_reversed_kernel (A := movingHessian e H.frame)
    (inner_movingHessian H.frame) (eventually_norm_movingHessian_sub_le H.frame H.smooth_frame)
    (exists_eigenBasis_movingHessian H.frame) (θ := fun t => max 0 (min 1 t)) (lo := 0) (hi := 1)
    (a := 1) (c := c) (by fun_prop) (fun t ht => ?_) (fun t ht => ?_) (fun σ hσ φ hφ => ?_)
    hGp hGm htp htm (D' := B') hB'p hB'm hadj hstrong hrev
  · rw [min_eq_right (show t ≤ 1 by linarith), max_eq_left (show t ≤ 0 by linarith)]
  · rw [min_eq_left ht, max_eq_right zero_le_one]
  · simp only [sub_zero, one_mul, zero_add] at hφ
    have h0 : (frameHessian e (H.frame σ) - c • LinearMap.id : End ℝ (PairFields e)) φ = 0 := by
      refine Completion.coe_injective (PairFields e) ?_
      simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply,
        toCompletion_apply] at hφ
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub,
        Completion.coe_smul, Completion.coe_zero, sub_eq_zero]
      exact neg_add_eq_zero.1 hφ
    rw [hgap σ hσ c hc.ne' (abs_of_pos hc).le (h0.trans (map_zero _).symm), map_zero]

/-- **Regular without cokernel.** -/
theorem isRegularSolution_of_orthogonal_eq_zero
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hker : ∀ c ∈ sections e, (∀ t x, (c t).1 x = 0) →
      (∀ u ∈ sections e, ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) → c = 0) : IsRegularSolution H A :=
  isRegularSolution_of_pathRightHandSides_eq_top H hflow hB hκ hm hp hαn hβn hαi hβi
    (pathRightHandSides_eq_top_of_orthogonal_eq_zero H hflow hB hκ hm hp hαn hβn hαi hβi hd
      hrate hM hker)

/-- **Regular is onto.** -/
theorem isRegularSolution_iff (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    IsRegularSolution H A ↔ pathRightHandSides toCompletion (movingHessian e H.frame) B = ⊤ :=
  ⟨fun h => pathRightHandSides_eq_top_of_orthogonal_eq_zero H hflow hB hκ hm hp hαn hβn hαi hβi hd
      hrate hM fun _ hc _ horth => homotopy_eq_zero_of_orthogonal H hflow h hc horth,
    isRegularSolution_of_pathRightHandSides_eq_top H hflow hB hκ hm hp hαn hβn hαi hβi⟩

omit hB hκ hm hp hαi hβi hd hrate in
/-- For small positive `r` the window damping has injective ends and its term is a path of order
zero with those limits. -/
theorem exists_windowDamping_path (hα : IsConnection α) (hβ : IsConnection β) :
    ∃ r, 0 ≤ r ∧ Function.Injective (shiftedHessianEnd P π hα (2 * r) 0) ∧
      Function.Injective (shiftedHessianEnd P' π' hβ (-2 * r) 0) ∧
      ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ), 0 < κ ∧
        IsZeroOrderPath isConnection_trivial
          (fun t => dampedTerm H (windowDamping r) t (hflow.1 t)) B ∧
        (∀ t, t ≤ 0 → ‖B t - shiftedEndTerm P π hα (2 * r)‖ ≤ C * Real.exp (κ * t)) ∧
        ∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial
          (shiftedEndTerm P' π' hβ (-2 * r))‖ ≤ C * Real.exp (-κ * t) := by
  obtain ⟨μ, hμ, hi⟩ := exists_injective_shiftedHessianEnd hα hαn
  obtain ⟨μ', hμ', hi'⟩ := exists_injective_shiftedHessianEnd hβ hβn
  set r := min μ μ' / 3
  have hr : 0 < r := div_pos (lt_min hμ hμ') (by norm_num)
  have h2 : 2 * r < min μ μ' := by
    show 2 * (min μ μ' / 3) < _
    linarith [lt_min hμ hμ']
  obtain ⟨B, C, κ, hκ, hB, hm, hp, -, -⟩ := exists_dampedPath H hflow hα hβ
    (isBddSmooth_windowDamping r) (fun t => windowDamping_of_le r)
    (fun t => windowDamping_of_ge r)
  refine ⟨r, hr.le, hi _ 0 (by linarith) ?_ (by simpa using hμ),
    hi' _ 0 (by linarith) ?_ (by simpa using hμ'), B, C, κ, hκ, hB, hm, hp⟩
  · rw [abs_of_pos (by linarith)]
    linarith [min_le_left μ μ']
  · rw [abs_of_neg (by linarith)]
    linarith [min_le_right μ μ']

omit hB hκ hm hp hαi hβi hd hrate in
/-- **Regular without cokernel**, with no damping in the statement: over an integral homology
sphere a solution between non-degenerate points is regular if no decaying section without function
part is orthogonal to the range of its linearised operator. -/
theorem isRegularSolution_of_no_cokernel (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hα : IsConnection α) (hβ : IsConnection β)
    (hker : ∀ c ∈ sections e, (∀ t x, (c t).1 x = 0) →
      (∀ u ∈ sections e, ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) → c = 0) : IsRegularSolution H A := by
  obtain ⟨r, hr, hαi, hβi, B, C, κ, hκ, hB, hm, hp⟩ :=
    exists_windowDamping_path H hflow hαn hβn hα hβ
  exact isRegularSolution_of_orthogonal_eq_zero H hflow hB hκ hm hp hαn hβn hαi hβi
    (isBddSmooth_windowDamping r) (deriv_windowDamping_le H hr) hM hker

end FarTopology.InstantonClosed

end
