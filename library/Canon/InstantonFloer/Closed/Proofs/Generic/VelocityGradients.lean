/-
The gradients fill the cokernel of the shifted operator along a trajectory.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.GradientPath
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularOpen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.GradientsSpan

/-!
# The shifted operator and the gradients

Along a trajectory between two different non-degenerate critical points the right hand sides of
the shifted linearised operator and the paths of gradients span all bounded paths, as no decaying
solution of the adjoint equation is orthogonal to all gradients.  So every family of forms with
exponential limits is, up to a gradient, the row of forms of the linearised operator at a path of
pairs with exponential limits, and these limits solve the shifted equations of the ends.

## Main results

* `FarTopology.InstantonClosed.exists_isWeak_add_gradient`: the bounded right hand sides.
* `FarTopology.InstantonClosed.exists_formRow_solution_add_gradient`: the smooth ones.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A bounded function whose logarithmic derivative is bounded smooth is bounded smooth. -/
theorem isBddSmooth_of_hasDerivAt_mul {u g : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (g t * u t) t)
    (hg : ∀ j, IsBddSmooth j g) (hb : ∃ C, ∀ t, ‖u t‖ ≤ C) (j : ℕ) : IsBddSmooth j u := by
  induction j with
  | zero => exact ⟨continuous_iff_continuousAt.2 fun t => (hu t).continuousAt, hb⟩
  | succ j ih => exact ⟨hb, _, hu, (hg j).bilinear ih (ContinuousLinearMap.mul ℝ ℝ)⟩

/-- The weighted distance of the hyperbolic tangent from its limits. -/
theorem isBddSmooth_exp_mul_tanh {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2) (j : ℕ) :
    IsBddSmooth j (fun t => Real.exp (weightExponent (-s) 0 t) * (Real.tanh t + 1)) ∧
      IsBddSmooth j fun t => Real.exp (weightExponent 0 s t) * (1 - Real.tanh t) := by
  have hd : ∀ a b t, HasDerivAt (weightExponent a b) (deriv (weightExponent a b) t) t :=
    fun a b t => ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt
  have ht : ∀ t, |Real.tanh t + 1| ≤ 2 ∧ |1 - Real.tanh t| ≤ 2 := fun t => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (Real.abs_tanh_lt_one t)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨isBddSmooth_of_hasDerivAt_mul (g := fun t =>
      deriv (weightExponent (-s) 0) t + (1 - Real.tanh t)) (fun t => ?_)
      (fun j => (isBddSmooth_deriv_weightExponent _ _ j).add
        ((isBddSmooth_const 1 j).sub (isBddSmooth_tanh j))) ⟨2 * Real.exp s, fun t => ?_⟩ j,
    isBddSmooth_of_hasDerivAt_mul (g := fun t =>
      deriv (weightExponent 0 s) t - (1 + Real.tanh t)) (fun t => ?_)
      (fun j => (isBddSmooth_deriv_weightExponent _ _ j).sub
        ((isBddSmooth_const 1 j).add (isBddSmooth_tanh j))) ⟨2 * Real.exp s, fun t => ?_⟩ j⟩
  · exact ((hd _ _ t).exp.fun_mul ((hasDerivAt_tanh t).add_const 1)).congr_deriv (by ring)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_comm 2]
    rcases le_total t 0 with h0 | h0
    · have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -s) (b := 0) h0)
      rw [abs_neg, abs_of_nonneg hs] at hw
      refine (mul_le_mul_of_nonneg_left abs_tanh_add_one_le (Real.exp_pos _).le).trans ?_
      rw [mul_comm (Real.exp s), mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) zero_le_two
    · have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -s) (b := 0) h0)
      rw [abs_zero, zero_mul, sub_zero] at hw
      exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (ht t).1 (abs_nonneg _)
        (Real.exp_pos _).le
  · exact ((hd _ _ t).exp.fun_mul ((hasDerivAt_tanh t).const_sub 1)).congr_deriv (by ring)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_comm 2]
    rcases le_total t 0 with h0 | h0
    · have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := 0) (b := s) h0)
      rw [abs_zero, zero_mul, sub_zero] at hw
      exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (ht t).2 (abs_nonneg _)
        (Real.exp_pos _).le
    · have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := 0) (b := s) h0)
      rw [abs_of_nonneg hs] at hw
      rw [abs_sub_comm]
      refine (mul_le_mul_of_nonneg_left abs_tanh_sub_one_le (Real.exp_pos _).le).trans ?_
      rw [mul_comm (Real.exp s), mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) zero_le_two

/-- The inverse of a weight which grows at both ends is bounded smooth. -/
theorem isBddSmooth_exp_neg_weightExponent {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    IsBddSmooth j fun t => Real.exp (-weightExponent (-s) s t) := by
  have hd : ∀ t, HasDerivAt (weightExponent (-s) s) (deriv (weightExponent (-s) s) t) t :=
    fun t => ((contDiff_weightExponent (-s) s).differentiable (by simp) t).hasDerivAt
  refine isBddSmooth_of_hasDerivAt_mul (g := fun t => -deriv (weightExponent (-s) s) t)
    (fun t => (hd t).fun_neg.exp.congr_deriv (mul_comm _ _))
    (fun j => (isBddSmooth_deriv_weightExponent _ _ j).map (-ContinuousLinearMap.id ℝ ℝ))
    ⟨Real.exp s, fun t => ?_⟩ j
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  rcases le_total t 0 with h0 | h0
  · have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -s) (b := s) h0)
    rw [abs_neg, abs_of_nonneg hs] at hw
    nlinarith
  · have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -s) (b := s) h0)
    rw [abs_of_nonneg hs] at hw
    nlinarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable [ConnectedSpace M]

section Ends

variable {P : PerturbationFamily e} {π : P.Element}

omit [ConnectedSpace M] in
/-- An end without small eigenvalues is onto and has their bound as a gap. -/
theorem exists_velocityGap {A₀ c : Form M} (hA₀ : IsConnection A₀) (hc : IsConnection c)
    (hnd : IsNondegenerate P π c) {p μ : ℝ} (hμ : 0 < μ)
    (hgap : ∀ (ν : ℝ) (u : PairFields e), shiftedHessianEnd P π hc p 0 u = ν • u → u ≠ 0 →
      μ ≤ |ν|) :
    Function.Injective (shiftedHessianEnd P π hc p 0) ∧
      Function.Surjective (shiftedHessianEnd P π hc p 0) ∧
      ∃ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
        (∀ u : PairFields e, Bc u =
          ((extendedHessianEnd hA₀ u - shiftedHessianEnd P π hc p 0 u : PairFields e) :
            Completion (PairFields e))) ∧
        IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd (e := e) hA₀)) Bc μ := by
  have hinj : Function.Injective (shiftedHessianEnd P π hc p 0) :=
    (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun h0 =>
      hμ.not_ge ((hgap 0 u (by rw [hu, zero_smul]) h0).trans_eq abs_zero)
  have hsolv := solvableOperator_shiftedHessianEnd (P := P) (π := π) hc p 0
  refine ⟨hinj, fun f => ?_, ?_⟩
  · obtain ⟨u, hu, -⟩ := hsolv.exists_apply_sub_eq 0 (f := f) fun z hz => by
      rw [hinj (hz.trans (by rw [zero_smul, map_zero])), inner_zero_right]
    exact ⟨u, by simpa using hu⟩
  obtain ⟨Bc, hBc, hBs, ι, b, ev, lam, hb, hAe, -, hfin⟩ :=
    exists_shiftedEnd P π hA₀ hc hnd _ _ hinj
  refine ⟨Bc, hBc, ?_⟩
  have heig : ∀ k, shiftedHessianEnd P π hc p 0 (ev k) = (-lam k) • ev k := fun k => by
    have h := hAe k
    rw [← hb, toCompletion_apply, hBc, LinearMap.neg_apply, LinearMap.comp_apply,
      toCompletion_apply, ← Completion.coe_neg, ← Completion.coe_add,
      ← Completion.coe_smul] at h
    rw [neg_smul, ← Completion.coe_injective _ h]
    abel
  have hne : ∀ k, ev k ≠ 0 := fun k h0 => b.orthonormal.ne_zero k (by rw [← hb, h0, map_zero])
  simpa using isEndGap_of_eigenbasis hb hAe (fun φ ψ => by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe, isSymmetric_extendedHessianEnd hA₀ φ ψ]) hBs hfin hμ 0
    fun k => by simpa using hgap _ _ (heig k) (hne k)

variable {α β : Form M} {A : ℝ → Form M} (h : IsFlowLine P π α β A) (hα : IsConnection α)
  (hp' : IsBddPairPath e fun t => (0, A t - α))

include hp' in
/-- The term of the shifted operator approaches the one of an end with a weight. -/
theorem isBddFieldPath_velocityTerm_sub (r : ℝ) {c : Form M} (hc : IsConnection c) (p : ℝ)
    {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d)
    (hw : IsBddPairPath e fun t => Real.exp (φ t) • (0, A t - c))
    (hshift : ∀ j, IsBddSmooth j fun t => Real.exp (φ t) * (-2 * r * Real.tanh t - p))
    (v : PairFields e) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hα) fun t => Real.exp (φ t) •
      (velocityTerm P π hα h.1 (fun t => -2 * r * Real.tanh t) 0 t v - extendedHessianEnd hα v +
        shiftedHessianEnd P π hc p 0 v) := by
  obtain ⟨B, -, -, hBw⟩ := exists_pathTerms P π hα h.1 hp'
  obtain ⟨-, hsm⟩ := hBw c hc φ d hφ hd hw
  refine IsBddFieldPath.of_two_le fun n hn j => ?_
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  have h1 := (hsm n hn j).map
    (ContinuousLinearMap.apply ℝ (Completion (PairFields e)) (hT.embed n v))
  have h2 := (hshift j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (hT.embed n (functionEnd v)))
  have key : ∀ t, velocityTerm P π hα h.1 (fun t => -2 * r * Real.tanh t) 0 t v -
      extendedHessianEnd hα v + shiftedHessianEnd P π hc p 0 v =
      -((hessianEnd P π (h.1 t) - hessianEnd P π hα) v -
        (hessianEnd P π hc - hessianEnd P π hα) v) -
        (-2 * r * Real.tanh t - p) • functionEnd v := fun t => by
    simp only [velocityTerm, shiftedHessianEnd, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Pi.zero_apply, zero_smul, add_zero, sub_zero, sub_smul]
    abel
  have hgoal := (h1.map (-ContinuousLinearMap.id ℝ (Completion (PairFields e)))).sub h2
  convert hgoal using 1
  funext t
  simp only [key, map_smul, map_sub, map_neg, smul_sub, smul_neg, smul_smul,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, neg_apply, SolvableOperator.scaleMap_embed]
  abel

end Ends

variable {P : PerturbationSpace e} {π : P.toPerturbationFamily.Element} {α β : Form M}
  {A : ℝ → Form M} (hred : HasOnlyTrivialReducible P.toPerturbationFamily π)
  (hα : α ∈ criticalSet P.toPerturbationFamily π) (hβ : β ∈ criticalSet P.toPerturbationFamily π)
  (hαn : IsNondegenerate P.toPerturbationFamily π α)
  (hβn : IsNondegenerate P.toPerturbationFamily π β) (hne : α ≠ β)
  (h : IsFlowLine P.toPerturbationFamily π α β A) {r : ℝ} (hr : 0 < r)
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB : IsZeroOrderPath hα.1
    (velocityTerm P.toPerturbationFamily π hα.1 h.1 (fun t => -2 * r * Real.tanh t) 0) B)

include hred hα hβ hne in
/-- A decaying solution of the adjoint equation which is orthogonal to the gradients is zero. -/
theorem eq_zero_of_orthogonal_gradientPath
    {Γ : P.toPerturbationFamily.Element →ₗ[ℝ] ℝ →ᵇ Completion (PairFields e)}
    (hΓ : ∀ ρ t, Γ ρ t = (formField e (P.gradient ρ (A t)) (P.isConnection_gradient ρ (h.1 t)) :
      Completion (PairFields e)))
    {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hc1 : ∀ t, ((c : PairPath M) t).1 = 0)
    (hcd : ∀ t, covAdjoint e (A t) ((c : PairPath M) t).2 = 0)
    (hcv : ∀ t a x, formVelocity (fun s => ((c : PairPath M) s).2) t a x =
      -(starCovCurl e (A t) ((c : PairPath M) t).2 a x +
        P.gradientDeriv π (A t) ((c : PairPath M) t).2 a x))
    (h0 : ∀ ρ, ∫ t, ⟪Γ ρ t, (smoothField e c t : Completion (PairFields e))⟫ = 0) :
    ∀ t, smoothField e c t = 0 := by
  obtain ⟨δ, hδ, hdec⟩ := hc.2.2.2
  obtain ⟨C, hC⟩ := hdec 0 []
  set w : ℝ → Form M := fun t => ((c : PairPath M) t).2
  have hw : w = 0 := eq_zero_of_orthogonal_gradients P hred hα hβ hne h (w := w) c.2.1.2
    (fun t => (isSmoothPair_slice c.2 t).2.2) (fun t => funext fun a => funext (hcv t a)) hδ
    (C := |C|) (fun t a x => ((hC t trivial x).2 a).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)) hcd fun i => by
      classical
      set ρ : P.toPerturbationFamily.Element := ⟨Pi.single i 1,
        summable_of_ne_finset_zero (s := {i}) fun j hj => by
          simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj)]⟩
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) (h0 ρ)
      rw [hΓ, Completion.inner_coe, inner_eq_integral_pairInner, toPair_formField,
        toPair_smoothField, integral_pairInner_zero_fst (hc1 t)]
      refine congrArg (fun z => l2Inner e z _) (funext fun a => funext fun x => ?_)
      show P.grad i (A t) a x = ∑' j, (Pi.single i 1 : ℕ → ℝ) j • P.grad j (A t) a x
      rw [tsum_eq_single i fun j hj => by simp [Pi.single_eq_of_ne hj]]
      simp
  intro t
  exact toPair_injective (by
    rw [toPair_smoothField, map_zero]
    exact Prod.ext (hc1 t) (congrFun hw t))

include hred hβ hαn hβn hne hr hB in
/-- **The gradients fill the cokernel**: every bounded path is, up to the gradient of a
perturbation along the trajectory, a right hand side of the shifted operator. -/
theorem exists_isWeak_add_gradient
    (hm : Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0))
    (hp : Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-2 * r) 0))
    (f : ℝ →ᵇ Completion (PairFields e)) :
    ∃ (ρ : P.toPerturbationFamily.Element) (v : ℝ →ᵇ Completion (PairFields e)),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα.1)) B
        (fun t => f t + (formField e (P.gradient ρ (A t)) (P.isConnection_gradient ρ (h.1 t)) :
          Completion (PairFields e))) v := by
  obtain ⟨Γ, hΓ⟩ := exists_gradientPath P.toPerturbationFamily hα.1 h.1
    (isBddPairPath_sub_of_isFlowLine h hα.1 hβ.1 hα.1)
  let R : Submodule ℝ (ℝ →ᵇ Completion (PairFields e)) :=
    rightHandSides toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα.1)) B ⊔ LinearMap.range Γ
  suffices hf : f ∈ R by
    obtain ⟨g, ⟨v, hv⟩, -, ⟨ρ, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hf
    refine ⟨-ρ, v, ?_⟩
    rwa [show (fun t => (g + Γ ρ) t + (formField e (P.gradient (-ρ) (A t))
        (P.isConnection_gradient (-ρ) (h.1 t)) : Completion (PairFields e))) = ⇑g from
      funext fun t => by
        rw [← hΓ, map_neg, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.neg_apply,
          add_neg_cancel_right]]
  by_contra hf
  obtain ⟨Λ, hΛf, hΛ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := R) hf inferInstance
  have hkill : ∀ y ∈ R, Λ y = 0 :=
    fun y hy => (Submodule.mem_bot ℝ).1 (hΛ ▸ Submodule.mem_map_of_mem hy)
  obtain ⟨c, hc, hc1, hcd, hcv, hΛc⟩ := exists_adjoint_of_annihilates_velocity h hα.1 hβ.1 hB
    (exists_rate_tanh r) hαn hβn (exists_damping_tanh hr.le) hm hp Λ fun g v hv => hkill g (Submodule.mem_sup_left ⟨v, hv⟩)
  refine hΛf ?_
  rw [hΛc]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  show ⟪f t, _⟫ = 0
  rw [eq_zero_of_orthogonal_gradientPath hred hα hβ hne h hΓ hc hc1 hcd hcv
    (fun ρ => (hΛc (Γ ρ)).symm.trans (hkill _ (Submodule.mem_sup_right ⟨ρ, rfl⟩))) t,
    Completion.coe_zero, inner_zero_right]

section Solution

omit [ConnectedSpace M] in
/-- A bounded path of fields through an operator of order zero. -/
theorem isBddFieldPath_comp {A₀ : Form M} (hA₀ : IsConnection A₀)
    {J : End ℝ (PairFields e)} (hJ : IsJetBounded J) {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) p) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) fun t => J (p t) := by
  obtain ⟨_, hB₀⟩ := hJ.exists_isZeroOrderPath hA₀
  exact hB₀.isBddFieldPath hA₀ hp

omit [ConnectedSpace M] in
/-- Combinations of bounded paths of fields with bounded smooth coefficients. -/
theorem isBddFieldPath_smul {A₀ : Form M} {hA₀ : IsConnection A₀} {c : ℝ → ℝ}
    (hc : ∀ j, IsBddSmooth j c) {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) p) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) fun t => c t • p t := fun n j => by
  simp only [map_smul]
  exact (hc j).bilinear (hp n j) (ContinuousLinearMap.lsmul ℝ ℝ)

variable {Q : PerturbationFamily e} {σ : Q.Element} {α' β' : Form M} {A' : ℝ → Form M}
  (h' : IsFlowLine Q σ α' β' A') (hα' : IsConnection α') (hβ' : IsConnection β') {s : ℝ}
  (hs : 0 ≤ s) (hs' : s ≤ 2)
  (hwm : IsBddPairPath e fun t => Real.exp (weightExponent (-s) 0 t) • (0, A' t - α'))
  (hwp : IsBddPairPath e fun t => Real.exp (weightExponent 0 s t) • (0, A' t - β'))

include h' hα' hβ' hs hs' hwm hwp in
/-- **The remainder of a path between the limits** decays with the weight. -/
theorem isBddFieldPath_remainder {r : ℝ} (ρ : Q.Element) {pm pp kinf : PairFields e}
    (hpm : shiftedHessianEnd Q σ hα' (2 * r) 0 pm =
      -formField e (Q.gradient ρ α') (Q.isConnection_gradient ρ hα'))
    (hpp : shiftedHessianEnd Q σ hβ' (-2 * r) 0 pp =
      -(formField e (Q.gradient ρ β') (Q.isConnection_gradient ρ hβ') + formPart kinf))
    {q : ℝ → PairFields e} (hq : IsBddFieldPath (solvableOperator_extendedHessianEnd hα') q) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hα') fun t =>
      Real.exp (weightExponent (-s) s t) •
        (formPart (Real.exp (-weightExponent (-s) s t) • q t +
            Real.smoothTransition t • kinf) +
          formField e (Q.gradient ρ (A' t)) (Q.isConnection_gradient ρ (h'.1 t)) -
          (deriv Real.smoothTransition t • (pp - pm) +
            (velocityTerm Q σ hα' h'.1 (fun t => -2 * r * Real.tanh t) 0 t
                (pm + Real.smoothTransition t • (pp - pm)) -
              extendedHessianEnd hα' (pm + Real.smoothTransition t • (pp - pm))))) := by
  have hp' := isBddPairPath_sub_of_isFlowLine h' hα' hβ' hα'
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : ∀ a b t, HasDerivAt (weightExponent a b) (deriv (weightExponent a b) t) t :=
    fun a b t => ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt
  have hcm : ∀ j, IsBddSmooth j fun t =>
      (1 - Real.smoothTransition t) * Real.exp (weightExponent 0 s t) :=
    isBddSmooth_of_eventually_const ((contDiff_const.sub hχ).mul (contDiff_weightExponent 0 s).exp)
      (p := 1) (q := 0)
      (fun t ht => by
        simp [weightExponent, Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0),
          Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ -t)])
      fun t ht => by simp [Real.smoothTransition.one_of_one_le ht.le]
  have hcp : ∀ j, IsBddSmooth j fun t =>
      Real.smoothTransition t * Real.exp (weightExponent (-s) 0 t) :=
    isBddSmooth_of_eventually_const (hχ.mul (contDiff_weightExponent (-s) 0).exp)
      (p := 0) (q := 1)
      (fun t ht => by simp [Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0)])
      fun t ht => by
        simp [weightExponent, Real.smoothTransition.one_of_one_le ht.le,
          Real.smoothTransition.zero_of_nonpos (by linarith : -t ≤ 0)]
  have hc' : ∀ j, IsBddSmooth j fun t =>
      Real.exp (weightExponent (-s) s t) * deriv Real.smoothTransition t := by
    have h0 : ∀ t, (t < -1 ∨ 1 < t) → deriv Real.smoothTransition t = 0 := by
      rintro t (ht | ht)
      · rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : t < (0 : ℝ))) fun y hy =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt hy)).deriv_eq, deriv_const]
      · rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun y hy =>
          Real.smoothTransition.one_of_one_le (le_of_lt hy)).deriv_eq, deriv_const]
    exact isBddSmooth_of_eventually_const
      ((contDiff_weightExponent (-s) s).exp.mul (contDiff_infty_iff_deriv.1 hχ).2) (p := 0) (q := 0)
      (fun t ht => by simp [h0 t (.inl ht)]) fun t ht => by simp [h0 t (.inr ht)]
  obtain ⟨-, hgrad⟩ := isBddFieldPath_gradient Q hα' h'.1 hp' ρ
  have hgm := hgrad α' hα' _ _ (hd (-s) 0) (isBddSmooth_deriv_weightExponent _ _) hwm
  have hgp := hgrad β' hβ' _ _ (hd 0 s) (isBddSmooth_deriv_weightExponent _ _) hwp
  have hXm := isBddFieldPath_velocityTerm_sub h' hα' hp' r hα' (2 * r) (hd (-s) 0)
    (isBddSmooth_deriv_weightExponent _ _) hwm (fun j => by
      refine Eq.mp ?_ ((isBddSmooth_exp_mul_tanh hs hs' j).1.map
        ((-(2 * r)) • ContinuousLinearMap.id ℝ ℝ))
      congr 1
      funext t
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring) pm
  have hXp := isBddFieldPath_velocityTerm_sub h' hα' hp' r hβ' (-2 * r) (hd 0 s)
    (isBddSmooth_deriv_weightExponent _ _) hwp (fun j => by
      refine Eq.mp ?_ ((isBddSmooth_exp_mul_tanh hs hs' j).2.map
        ((2 * r) • ContinuousLinearMap.id ℝ ℝ))
      congr 1
      funext t
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring) pp
  have hall := fun n j => (((((isBddFieldPath_comp hα' isJetBounded_formPart hq) n j).add
    (isBddFieldPath_smul hcm hgm n j)).add (isBddFieldPath_smul hcp hgp n j)).sub
      ((hc' j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight
        ((solvableOperator_extendedHessianEnd hα').embed n (pp - pm))))).sub
    ((isBddFieldPath_smul hcm hXm n j).add (isBddFieldPath_smul hcp hXp n j))
  intro n j
  convert hall n j using 1
  funext t
  simp only [← map_add, ← map_sub, ← map_smul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply]
  refine congrArg _ ?_
  rw [hpm, hpp]
  simp only [map_add, map_sub, map_smul]
  rw [show weightExponent (-s) s t = weightExponent (-s) 0 t + weightExponent 0 s t by
    rw [← weightExponent_add, add_zero, zero_add], neg_add, Real.exp_add, Real.exp_add]
  simp only [smul_add, smul_sub, smul_smul, smul_neg]
  match_scalars <;>
    first | ring1 | (rw [Real.exp_neg, Real.exp_neg]; field_simp)

end Solution

variable {s : ℝ} (hs : 0 < s) (hs₂ : s < 2 * r) (hs' : s ≤ 2)
  (hwm : IsBddPairPath e fun t => Real.exp (weightExponent (-s) 0 t) • (0, A t - α))
  (hwp : IsBddPairPath e fun t => Real.exp (weightExponent 0 s t) • (0, A t - β))
  (hgapm : ∀ (ν : ℝ) (u : PairFields e),
    shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0 u = ν • u → u ≠ 0 → 2 * r ≤ |ν|)
  (hgapp : ∀ (ν : ℝ) (u : PairFields e),
    shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-2 * r) 0 u = ν • u → u ≠ 0 → 2 * r ≤ |ν|)

include hred hαn hβn hne hr hB hs hs' hwm hwp hgapm hgapp in
/-- The gradient and the limits of a family of forms: the weak solution less the path between the
limits solves for a decaying right hand side. -/
theorem exists_weak_remainder (kinf : PairFields e) {q : ℝ → PairFields e}
    (hq : IsBddFieldPath (solvableOperator_extendedHessianEnd hα.1) q) :
    ∃ (ρ : P.toPerturbationFamily.Element) (pm pp : PairFields e) (F : ℝ → PairFields e)
      (x : ℝ →ᵇ Completion (PairFields e)),
      shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0 pm =
        -formField e (P.gradient ρ α) (P.isConnection_gradient ρ hα.1) ∧
      shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-2 * r) 0 pp =
        -(formField e (P.gradient ρ β) (P.isConnection_gradient ρ hβ.1) + formPart kinf) ∧
      (∀ t, F t = formPart (Real.exp (-weightExponent (-s) s t) • q t +
            Real.smoothTransition t • kinf) +
          formField e (P.gradient ρ (A t)) (P.isConnection_gradient ρ (h.1 t)) -
          (deriv Real.smoothTransition t • (pp - pm) +
            (velocityTerm P.toPerturbationFamily π hα.1 h.1 (fun t => -2 * r * Real.tanh t) 0 t
                (pm + Real.smoothTransition t • (pp - pm)) -
              extendedHessianEnd hα.1 (pm + Real.smoothTransition t • (pp - pm))))) ∧
      IsBddFieldPath (solvableOperator_extendedHessianEnd hα.1)
        (fun t => Real.exp (weightExponent (-s) s t) • F t) ∧
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα.1)) B
        (fun t => (F t : Completion (PairFields e))) x := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα.1
  obtain ⟨hm, hsurm, -⟩ := exists_velocityGap hα.1 hα.1 hαn (by linarith) hgapm
  obtain ⟨hp, hsurp, -⟩ := exists_velocityGap hα.1 hβ.1 hβn (by linarith) hgapp
  have hd : ∀ t, HasDerivAt (weightExponent (-s) s) (deriv (weightExponent (-s) s) t) t :=
    fun t => ((contDiff_weightExponent (-s) s).differentiable (by simp) t).hasDerivAt
  have hexp : ∀ j, IsBddSmooth j fun t => Real.exp (-weightExponent (-s) s t) :=
    isBddSmooth_exp_neg_weightExponent hs.le
  have hχ : ∀ j, IsBddSmooth j Real.smoothTransition :=
    isBddSmooth_of_eventually_const Real.smoothTransition.contDiff
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
      fun t ht => Real.smoothTransition.one_of_one_le ht.le
  have hkf : IsBddFieldPath hT fun t => formPart (Real.exp (-weightExponent (-s) s t) • q t +
      Real.smoothTransition t • kinf) := isBddFieldPath_comp hα.1 isJetBounded_formPart
    fun n j => by
      simp only [map_add, map_smul]
      exact ((hexp j).bilinear (hq n j) (ContinuousLinearMap.lsmul ℝ ℝ)).add
        ((hχ j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (hT.embed n kinf)))
  have hk0 := hkf 0 0
  simp only [SolvableOperator.embed_zero] at hk0
  obtain ⟨Ck, hCk⟩ := hk0.exists_bound
  obtain ⟨ρ, v, hv⟩ := exists_isWeak_add_gradient hred hα hβ hαn hβn hne h hr hB hm hp
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hk0.continuous Ck hCk)
  obtain ⟨pm, hpm⟩ := hsurm (-formField e (P.gradient ρ α) (P.isConnection_gradient ρ hα.1))
  obtain ⟨pp, hpp⟩ :=
    hsurp (-(formField e (P.gradient ρ β) (P.isConnection_gradient ρ hβ.1) + formPart kinf))
  have hpc : IsBddFieldPath hT fun t => pm + Real.smoothTransition t • (pp - pm) := fun n j => by
    simp only [map_add, map_smul]
    exact (isBddSmooth_const _ j).add
      ((hχ j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (hT.embed n (pp - pm))))
  have hp0 := hpc 0 0
  simp only [SolvableOperator.embed_zero] at hp0
  obtain ⟨Cp, hCp⟩ := hp0.exists_bound
  refine ⟨ρ, pm, pp, _, v - BoundedContinuousFunction.ofNormedAddCommGroup _ hp0.continuous Cp hCp,
    hpm, hpp, fun t => rfl,
    isBddFieldPath_remainder h hα.1 hβ.1 hs.le hs' hwm hwp ρ hpm hpp hq, fun ξ t => ?_⟩
  have h1 := hv ξ t
  have h2 : HasDerivAt (fun y => ⟪((pm + Real.smoothTransition y • (pp - pm) : PairFields e) :
      Completion (PairFields e)), toCompletion ξ⟫)
      (deriv Real.smoothTransition t * ⟪pp - pm, ξ⟫) t := by
    simp only [toCompletion_apply, Completion.inner_coe, inner_add_left, real_inner_smul_left]
    exact ((Real.smoothTransition.contDiff.differentiable (n := 1)
      one_ne_zero t).hasDerivAt.mul_const
      _).const_add _
  refine (h1.fun_sub h2).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · exact .of_forall fun y => inner_sub_left _ _ _
  · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      BoundedContinuousFunction.sub_apply, map_sub (B t), hB.apply_coe]
    simp only [toCompletion_apply, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right,
      inner_sub_left, inner_add_left,
      Completion.coe_sub, Completion.coe_add, Completion.inner_coe, real_inner_smul_left,
      isSymmetric_extendedHessianEnd hα.1 (pm + Real.smoothTransition t • (pp - pm)) ξ]
    ring

include hαn hβn hr hB hs hs₂ hgapm hgapp in
/-- A bounded weak solution for a decaying right hand side is a decaying smooth solution. -/
theorem exists_decaying_solution {F : ℝ → PairFields e}
    {x : ℝ →ᵇ Completion (PairFields e)}
    (hF : IsBddFieldPath (solvableOperator_extendedHessianEnd hα.1)
      fun t => Real.exp (weightExponent (-s) s t) • F t)
    (hx : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα.1)) B
      (fun t => (F t : Completion (PairFields e))) x) :
    ∃ u : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) ∧
      ∀ t, timeDeriv (u : PairPath M) t +
        toPair (velocityTerm P.toPerturbationFamily π hα.1 h.1 (fun t => -2 * r * Real.tanh t) 0 t
          (smoothField e u t) - extendedHessianEnd hα.1 (smoothField e u t)) = toPair (F t) := by
  set φ := weightExponent (-s) s
  obtain ⟨κ, hκ, C, hlp, hlm⟩ := exists_velocityTerm_sub_le h hα.1 hβ.1 hB
    (exists_rate_tanh r)
  obtain ⟨-, -, Bm, hBm, hgm⟩ := exists_velocityGap hα.1 hα.1 hαn (by linarith) hgapm
  obtain ⟨-, -, Bp, hBp, hgp⟩ := exists_velocityGap hα.1 hβ.1 hβn (by linarith) hgapp
  have hF0 := hF 0 0
  simp only [SolvableOperator.embed_zero, Completion.coe_smul] at hF0
  obtain ⟨CF, hCF⟩ := hF0.exists_bound
  have hFc : Continuous fun t => (F t : Completion (PairFields e)) :=
    ((contDiff_weightExponent (-s) s).continuous.neg.rexp.smul hF0.continuous).congr fun t => by
      simp [φ, smul_smul, ← Real.exp_add]
  obtain ⟨-, ⟨Dm, hDm⟩, Dp, hDp⟩ := mem_weightedBounded_weightExponent_iff.1
    (show (fun t => (F t : Completion (PairFields e))) ∈ weightedBounded φ from ⟨hFc, CF, hCF⟩)
  have hx0 : ∀ t, ‖x t‖ ≤ ‖x‖ * Real.exp (-0 * t) := fun t => by
    simpa using x.norm_coe_le_norm t
  obtain ⟨Cp, hCp⟩ := exists_norm_le_exp_of_gap_atTop (g := 0) (r := s) (s := 0)
    (by simpa using hgp) hκ B.continuous hx hFc x.continuous (by simpa using hr)
    (by simpa [abs_of_pos hs] using hs₂) (hlp Bp hBp) (fun t _ => hx0 t) hDp
  obtain ⟨Cm, hCm⟩ := exists_norm_le_exp_of_gap_atBot (g := 0) (r := -s) (s := 0)
    (by simpa using hgm) hκ B.continuous hx hFc x.continuous (by simpa using hr)
    (by simpa [abs_of_pos hs] using hs₂) (hlm Bm hBm) (fun t _ => hx0 t) hDm
  set D : PairPath M → PairPath M := fun u t =>
    linearizedOperator P.toPerturbationFamily π A u t - ((-2 * r * Real.tanh t) • (u t).1, 0)
  have hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (velocityTerm P.toPerturbationFamily π hα.1 h.1 (fun t => -2 * r * Real.tanh t) 0 t
        (smoothField e u t) - extendedHessianEnd hα.1 (smoothField e u t)) :=
    fun u t => (toPair_velocityTerm_smoothField h hα.1 (p := fun t => -2 * r * Real.tanh t) u t).symm
  have hFb : IsBddPairPath e fun t => Real.exp (φ t) • toPair (F t) := by
    simpa only [← map_smul] using isBddPairPath_toPair hα.1 hF
  set f : smoothPaths M := ⟨fun t => toPair (F t), mem_smoothPaths_of_exp_smul hFb⟩
  have hfF : smoothField e f = F :=
    funext fun t => toPair_injective (toPair_smoothField f t)
  obtain ⟨u, hu, hDu, -⟩ := hB.exists_weightedSolution hα.1 hD (f := f) hFb
    (mem_weightedBounded_weightExponent_iff.2 ⟨x.continuous, ⟨Cm, hCm⟩, Cp, hCp⟩)
    (by rwa [hfF])
  exact ⟨u, hu, fun t => (hD u t).symm.trans (congrFun hDu t)⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The path between two limits: its fields and its derivative in time. -/
theorem exists_limitPath (pm pp : PairFields e) :
    ∃ ℓ : smoothPaths M, (∀ t, (ℓ : PairPath M) t = (1 - Real.smoothTransition t) • toPair pm +
        Real.smoothTransition t • toPair pp) ∧
      (∀ t, smoothField e ℓ t = pm + Real.smoothTransition t • (pp - pm)) ∧
      ∀ t, timeDeriv (ℓ : PairPath M) t = toPair (deriv Real.smoothTransition t • (pp - pm)) := by
  set ℓ : PairPath M := fun t =>
    (1 - Real.smoothTransition t) • toPair pm + Real.smoothTransition t • toPair pp
  have hℓ : ∀ t, ℓ t = toPair (pm + Real.smoothTransition t • (pp - pm)) := fun t => by
    simp only [ℓ, map_add, map_smul, map_sub]
    module
  have hℓs : ℓ ∈ smoothPaths M := by
    refine ⟨⟨?_, fun a => ?_⟩, fun t y => ?_⟩
    · exact ((contMDiff_const.sub
          (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst)).smul
        ((isSmoothPair_toPair pm).1.comp contMDiff_snd)).add
        ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).smul
          ((isSmoothPair_toPair pp).1.comp contMDiff_snd))
    · exact ((contMDiff_const.sub
          (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst)).smul
        (((isSmoothPair_toPair pm).2.2 a).1.comp contMDiff_snd)).add
        ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).smul
          (((isSmoothPair_toPair pp).2.2 a).1.comp contMDiff_snd))
    · rw [hℓ]
      exact ⟨(isSmoothPair_toPair _).2.1 y, fun a => ((isSmoothPair_toPair _).2.2 a).2 y⟩
  refine ⟨⟨ℓ, hℓs⟩, fun t => rfl,
    fun t => toPair_injective ((toPair_smoothField _ t).trans (hℓ t)), fun t => ?_⟩
  have hd : ∀ a b : ℍ[ℝ],
      deriv (fun y => (1 - Real.smoothTransition y) • a + Real.smoothTransition y • b) t =
        deriv Real.smoothTransition t • (b - a) := fun a b => by
    have hχ := (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero t).hasDerivAt
    exact (((hχ.const_sub 1).smul_const a).fun_add (hχ.smul_const b)).deriv.trans (by module)
  rw [map_smul, map_sub]
  exact Prod.ext (funext fun y => hd _ _) (funext fun a => funext fun y => hd _ _)

omit [T2Space M] [ConnectedSpace M] in
/-- The row of forms at the sum of a decaying solution and a path between two limits. -/
theorem row_add_limitPath (u : smoothPaths M) (pm pp : PairFields e) {F : ℝ → PairFields e}
    (hu : ∀ t, timeDeriv (u : PairPath M) t +
      toPair (velocityTerm P.toPerturbationFamily π hα.1 h.1 (fun t => -2 * r * Real.tanh t) 0 t
        (smoothField e u t) - extendedHessianEnd hα.1 (smoothField e u t)) = toPair (F t)) :
    ∃ ℓ : smoothPaths M, (∀ t, (ℓ : PairPath M) t = (1 - Real.smoothTransition t) • toPair pm +
        Real.smoothTransition t • toPair pp) ∧
      ∀ t, (linearizedOperator P.toPerturbationFamily π A
          ((u : PairPath M) + ℓ) t).2 =
        (toPair (F t + (deriv Real.smoothTransition t • (pp - pm) +
          (velocityTerm P.toPerturbationFamily π hα.1 h.1 (fun t => -2 * r * Real.tanh t) 0 t
              (pm + Real.smoothTransition t • (pp - pm)) -
            extendedHessianEnd hα.1 (pm + Real.smoothTransition t • (pp - pm)))))).2 := by
  set D : PairPath M → PairPath M := fun u t =>
    linearizedOperator P.toPerturbationFamily π A u t - ((-2 * r * Real.tanh t) • (u t).1, 0)
  have hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (velocityTerm P.toPerturbationFamily π hα.1 h.1 (fun t => -2 * r * Real.tanh t) 0 t
        (smoothField e u t) - extendedHessianEnd hα.1 (smoothField e u t)) :=
    fun u t => (toPair_velocityTerm_smoothField h hα.1 (p := fun t => -2 * r * Real.tanh t) u t).symm
  obtain ⟨ℓ, hℓ, hℓf, hℓd⟩ := exists_limitPath pm pp
  refine ⟨ℓ, hℓ, fun t => ?_⟩
  have hfield : smoothField e (u + ℓ) t =
      smoothField e u t + (pm + Real.smoothTransition t • (pp - pm)) := by
    rw [map_add, Pi.add_apply, hℓf]
  refine (sub_zero _).symm.trans (congrArg Prod.snd ((hD (u + ℓ) t).trans ?_))
  rw [hfield, show timeDeriv ((u + ℓ : smoothPaths M) : PairPath M) t =
    timeDeriv (u : PairPath M) t + timeDeriv (ℓ : PairPath M) t from
      congrFun (timeDeriv_add u.2.1 ℓ.2.1) t, hℓd]
  simp only [← hu t, map_add, map_sub, map_smul]
  abel

include hred hαn hβn hne hr hB hs hs₂ hs' hwm hwp hgapm hgapp in
/-- **Every family of forms with exponential limits is, up to a gradient, the row of forms of the
linearised operator** at a path of pairs with exponential limits, which solve the shifted
equations of the ends. -/
theorem exists_formRow_solution_add_gradient {k : PairPath M} {kinf : PairFields e}
    (hk : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) •
      (k t - Real.smoothTransition t • toPair kinf)) :
    ∃ (ρ : P.toPerturbationFamily.Element) (pm pp : PairFields e), ∃ p ∈ smoothPaths M,
      shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0 pm =
        -formField e (P.gradient ρ α) (P.isConnection_gradient ρ hα.1) ∧
      shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-2 * r) 0 pp =
        -(formField e (P.gradient ρ β) (P.isConnection_gradient ρ hβ.1) + formPart kinf) ∧
      IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) •
        (p t - ((1 - Real.smoothTransition t) • toPair pm +
          Real.smoothTransition t • toPair pp))) ∧
      ∀ t, (linearizedOperator P.toPerturbationFamily π A p t).2 - P.gradient ρ (A t) =
        (k t).2 := by
  obtain ⟨ρ, pm, pp, F, x, hpm, hpp, hFdef, hF, hx⟩ := exists_weak_remainder hred hα hβ hαn hβn
    hne h hr hB hs hs' hwm hwp hgapm hgapp kinf (hk.isBddFieldPath_fieldPath hα.1)
  obtain ⟨u, hu, hDu⟩ := exists_decaying_solution hα hβ hαn hβn h hr hB hs hs₂ hgapm hgapp hF hx
  obtain ⟨ℓ, hℓ, hrow⟩ := row_add_limitPath hα h u pm pp hDu
  refine ⟨ρ, pm, pp, (u : PairPath M) + ℓ, add_mem u.2 ℓ.2, hpm, hpp, ?_, fun t => ?_⟩
  · convert hu using 1
    funext t
    simp [hℓ]
  · rw [hrow, hFdef, sub_add_cancel, map_add, toPair_formPart, toPair_formField]
    rw [map_add, map_smul, map_smul, IsBddPairPath.toPair_fieldPath, smul_smul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_smul, sub_add_cancel]
    exact add_sub_cancel_right _ _

end FarTopology.InstantonClosed
