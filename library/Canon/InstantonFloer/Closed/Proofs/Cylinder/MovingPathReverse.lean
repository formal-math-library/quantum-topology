/-
The adjoint of the term of moving perturbations as a path of order zero.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.GradientTermPath
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSections
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.PathGaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.PathUniqueness

/-!
# The adjoint of the term of two moving perturbations

The brackets with a connection and the derivatives of the gradients, read in the fields of the
first frame through the roots of the densities, are symmetric.  So the term of the linearised
operator differs from its adjoint only by the skew part of the velocity of the frames on the
forms, and the adjoint in reversed time is a path of order zero.  Along a solution with onto
1-form row no decaying section solves the equation of this adjoint.

## Main results

* `FarTopology.InstantonClosed.Cylinder.inner_movingPathTerm`: the term against its adjoint.
* `FarTopology.InstantonClosed.Cylinder.exists_movingPath_adjoint`: the adjoint has order zero.
* `FarTopology.InstantonClosed.Cylinder.eq_zero_of_reversed_path_section`: no reversed section.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- The adjoint of a number and a matrix on the values is the number and the transpose. -/
theorem inner_pairMultiplier (s : ℝ) (N : Fin 3 → Fin 3 → ℝ) (v w : imaginaryValues) :
    ⟪pairMultiplier (s, N) v, w⟫ = ⟪v, pairMultiplier (s, fun a b => N b a) w⟫ := by
  simp only [Submodule.coe_inner, coe_pairMultiplier, PiLp.inner_apply, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_zero, add_zero, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- The adjoint of a number and a matrix on the components is the number and the transpose. -/
theorem inner_componentMap (s : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) (v w : imaginaryValues) :
    ⟪componentMap s T v, w⟫ = ⟪v, componentMap s Tᵀ w⟫ := by
  simp only [Submodule.coe_inner, PiLp.inner_apply, Fin.sum_univ_succ, componentMap_zero,
    componentMap_succ, Fin.sum_univ_zero, add_zero, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, Matrix.transpose_apply]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The square of the root is the inverse of the determinant of the transition. -/
theorem rootDensity_mul_self_mul_det (e f : OrientedFrame o) (x : M) :
    rootDensity e f x * rootDensity e f x * (e.transition f x).det = 1 := by
  have h := det_transition_pos e f x
  rw [rootDensity_eq_sqrt, Real.mul_self_sqrt (by positivity), abs_of_pos h, inv_mul_cancel₀ h.ne']

/-- A multiplication by pointwise adjoint maps is the adjoint multiplication. -/
theorem inner_mulField {Z Z' : M → imaginaryValues →L[ℝ] imaginaryValues}
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z)
    (hZ' : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z')
    (h : ∀ x v w, ⟪Z x v, w⟫ = ⟪v, Z' x w⟫) (p q : PairFields e) :
    ⟪mulField Z hZ p, q⟫ = ⟪p, mulField Z' hZ' q⟫ := by
  simp only [FrameFields.inner_def, mulField_apply, h]

variable (P : PerturbationFamily e) (P' : PerturbationFamily e')

/-- The derivatives of the two gradients on the fields of the first frame are symmetric. -/
theorem isSymmetric_twoGradientTerm (η : P.Element) (η' : P'.Element) {A : Form M}
    (hA : IsConnection A) : (twoGradientTerm P P' η η' hA).IsSymmetric := fun p q => by
  have hio : ∀ x (v w : imaginaryValues),
      ⟪((rootDensity e e' x)⁻¹ • componentMap 0 (cofactorField e' e x)) v, w⟫ =
        ⟪v, (rootDensity e e' x • componentMap 0 (e.transition e' x)) w⟫ := fun x v w => by
    have hc : componentMap 0 (cofactorField e' e x) =
        ((e.transition e' x).det)⁻¹ • componentMap 0 (e.transition e' x)ᵀ := by
      rw [cofactorField_symm_eq]
      refine ContinuousLinearMap.ext fun v => Subtype.ext (PiLp.ext (Fin.cases ?_ fun a => ?_))
      · simp
      · simp [Finset.smul_sum, smul_smul]
    have hs : (rootDensity e e' x)⁻¹ * ((e.transition e' x).det)⁻¹ = rootDensity e e' x := by
      rw [← mul_inv]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← mul_assoc, rootDensity_mul_self_mul_det]
    rw [hc, smul_smul, hs, smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right,
      inner_componentMap, Matrix.transpose_transpose]
  set Φ := frameFields e e'
  have hmid : ∀ u v, ⟪Φ.toLinearEquiv.conj (gradientDerivEnd P' η'
      (isConnection_matForm e e' hA)) u, v⟫ = ⟪u, Φ.toLinearEquiv.conj (gradientDerivEnd P' η'
        (isConnection_matForm e e' hA)) v⟫ := fun u v => by
    obtain ⟨u, rfl⟩ := Φ.surjective u
    obtain ⟨v, rfl⟩ := Φ.surjective v
    simp only [LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      ← LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.inner_map_map]
    exact isSymmetric_gradientDerivEnd P' η' _ u v
  simp only [twoGradientTerm, LinearMap.add_apply, Module.End.mul_apply, inner_add_left,
    inner_add_right]
  rw [isSymmetric_gradientDerivEnd P η hA p q,
    inner_mulField (contMDiff_secondOuter (e := e) (e' := e'))
      (contMDiff_secondInner (e := e) (e' := e')) hio, hmid,
    inner_mulField (contMDiff_secondInner (e := e) (e' := e'))
      (contMDiff_secondOuter (e := e) (e' := e')) fun x v w => by
        rw [real_inner_comm, ← hio, real_inner_comm]]

variable (F : ℝ → OrientedFrame o) (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (η : ℝ → P.Element) (η' : ℝ → P'.Element)

include hF in
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Twice the skew part of the velocity of the frames is smooth in time and point. -/
theorem isSmoothFamily_skewMultiplier : IsSmoothFamily fun t x =>
    pairMultiplier (0, fun a b => pathVelocity e F t x a b - pathVelocity e F t x b a) := by
  have hS := isSmoothFramePath_of_smooth hF
  have hV : ∀ a b, IsSmoothFamily fun t x => pathVelocity e F t x a b := fun a b =>
    (contMDiff_finsetSum fun c _ => (contMDiff_timeDeriv (hF a c)).mul
      (hS.smooth_symm c b)).congr fun p => by
      simp only [pathVelocity, congrFun (inv_transition e (F p.1)) p.2]
      exact (Matrix.mul_apply).trans rfl
  exact isSmoothFamily_pairMultiplier contMDiff_const fun a b => (hV a b).sub (hV b a)

variable [T2Space M]

/-- **The term against its adjoint**, which is the term with twice the skew part of the velocity
of the frames added. -/
theorem inner_movingPathTerm (t : ℝ) {A : Form M} (hA : IsConnection A) (p q : PairFields e) :
    ⟪(movingPathTerm P P' F hF η η' t hA +
        mulField (e := e) _ (contMDiff_slice (isSmoothFamily_skewMultiplier F hF) t)) p, q⟫ =
      ⟪p, movingPathTerm P P' F hF η η' t hA q⟫ := by
  set r := fun x => rootDensity e (F t) x
  have hio : ∀ x (v w : imaginaryValues),
      ⟪fromGradient e F t x v, w⟫ = ⟪v, intoGradient e F t x w⟫ := fun x v w => by
    rw [fromGradient, intoGradient, inner_pairMultiplier]
    refine congrArg (fun N => ⟪v, pairMultiplier (0, N) w⟫) (funext fun a => funext fun b => ?_)
    have hs : r x * (e.transition (F t) x).det = (r x)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [mul_right_comm]
        exact rootDensity_mul_self_mul_det e (F t) x)
    simp only [cofactorField, Matrix.smul_apply, smul_eq_mul, ← Matrix.transpose_nonsing_inv,
      Matrix.transpose_apply, congrFun (inv_transition e (F t)) x, ← mul_assoc]
    rw [← hs]
  have hdrift : ∀ x (v w : imaginaryValues),
      ⟪(driftTerm e F t x -
        pairMultiplier (0, fun a b => pathVelocity e F t x a b - pathVelocity e F t x b a)) v, w⟫ =
      ⟪v, driftTerm e F t x w⟫ := fun x v w => by
    simp only [driftTerm, sub_apply, _root_.add_apply, smul_apply, ContinuousLinearMap.id_apply,
      Submodule.coe_inner, Submodule.coe_smul, coe_pairMultiplier, PiLp.inner_apply,
      PiLp.smul_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_zero,
      add_zero, zero_smul, inner_add_left, inner_add_right, inner_sub_left, inner_zero_left,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hbr : ∀ u v, ⟪bracketMap (formField e A hA) u, v⟫ =
      ⟪u, bracketMap (formField e A hA) v⟫ := fun u v => by
    have h : ∀ w, bracketMap (formField e A hA) w = extendedHessianEnd hA w -
        extendedHessianEnd (e := e) isConnection_trivial w := fun w => by
      rw [eq_sub_iff_add_eq', ← extendedHessianEnd_add isConnection_trivial hA w]
      exact (hessianEnd_apply_congr P 0 (isConnection_trivial.add hA) hA (zero_add A).symm w).1.symm
    rw [h, h, inner_sub_left, inner_sub_right, isSymmetric_extendedHessianEnd hA u v,
      isSymmetric_extendedHessianEnd (isConnection_trivial (M := M)) u v]
  simp only [movingPathTerm, LinearMap.add_apply, LinearMap.neg_apply, Module.End.mul_apply,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right]
  rw [hbr, inner_mulField (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t)
      (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) hio,
    isSymmetric_twoGradientTerm P P' (η t) (η' t) _,
    inner_mulField (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t)
      (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t) fun x v w => by
        rw [real_inner_comm, ← hio, real_inner_comm]]
  have hD := contMDiff_slice (isSmoothFamily_multipliers (e := e) F hF).1 t
  have hS := contMDiff_slice (isSmoothFamily_skewMultiplier (e := e) F hF) t
  have hd := inner_mulField (hD.sub hS) hD hdrift p q
  rw [show mulField _ (hD.sub hS) p = mulField _ hD p - mulField _ hS p from
    FrameFields.ext' (funext fun x => by simp), inner_sub_left] at hd
  linarith

variable [ConnectedSpace M]

/-- **The adjoint in reversed time is a path of order zero.** -/
theorem exists_movingPath_adjoint {a : ℝ} (hFe : ∀ t, a ≤ |t| → F t = e) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial
      (fun t => movingPathTerm P P' F hF η η' t (hA t)) B) :
    ∃ (K : ℝ → End ℝ (PairFields e))
      (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      IsZeroOrderPath isConnection_trivial K B' ∧ ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫ := by
  have hrest : ∀ t, a < |t| → ∀ x, pairMultiplier (0,
      fun i j => pathVelocity e F t x i j - pathVelocity e F t x j i) = 0 := fun t ht x => by
    have hev : ∀ᶠ s in 𝓝 t, F s = e :=
      ((continuous_abs.tendsto t).eventually (eventually_gt_nhds ht)).mono
        fun s hs => hFe s hs.le
    rw [pathVelocity_congr (F' := fun _ => e) hev, pathVelocity_const]
    simp [show (fun _ _ : Fin 3 => (0 : ℝ)) = 0 from rfl, Prod.mk_zero_zero]
  obtain ⟨_, hS⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial
    (isSmoothFamily_skewMultiplier F hF) (R := |a| + 1)
    (fun t ht => funext fun x => by
      have h : ∀ s, s ≤ -(|a| + 1) → a < |s| := fun s hs => by
        rw [abs_of_nonpos (by linarith [abs_nonneg a])]
        linarith [le_abs_self a]
      rw [hrest t (h t ht), hrest _ (h _ le_rfl)])
    fun t ht => funext fun x => by
      have h : ∀ s, |a| + 1 ≤ s → a < |s| := fun s hs => by
        rw [abs_of_nonneg (by linarith [abs_nonneg a])]
        linarith [le_abs_self a]
      rw [hrest t (h t ht), hrest _ (h _ le_rfl)]
  obtain ⟨B₁, hB₁⟩ := hB.exists_add hS
  refine ⟨_, _, hB₁.reverse, fun t p q => ?_⟩
  induction p, q using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p q =>
    rw [hB₁.reverse.apply_coe, hB.apply_coe, Completion.inner_coe, Completion.inner_coe,
      inner_movingPathTerm]

include hF in
/-- **The reversed equation has no section** along a solution with onto 1-form row: one whose
fields, reversed in time, solve the equation with the adjoint term is zero. -/
theorem eq_zero_of_reversed_path_section {G : ℝ → Form M → Form M} {α β : Form M} {a : ℝ}
    (ha : 0 ≤ a) (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
    (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {A : ℝ → Form M} (hA : IsPathSolution e F G α β A)
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath isConnection_trivial K B)
    (hD : IsMovingOperator e F K (pathLinearization e F G A))
    (hrow : ∀ w ∈ sections e, ∃ u ∈ sections e, ∀ t, (pathLinearization e F G A u t).2 = (w t).2)
    {B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e F (-t)) B' 0 x)
    {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hcx : ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t)) : x = 0 := by
  have hzero := path_eq_zero_of_orthogonal hF hGd hGc ha hFl hFr hA hrow
    (toPair_pathPairFields_mem_sections hF hFl hFr hc)
    fun u hu => hD.integral_pairInner_eq_zero hF ha hFl hFr hK hadj hx hc hcx hu
  have hc0 : c = 0 := (injective_pathPairFields (e := e) (F := F)) (funext fun t =>
    toPair_injective (by simpa using congrFun hzero t))
  refine BoundedContinuousFunction.ext fun t => ?_
  have h := hcx (-t)
  rw [neg_neg] at h
  simp [← h, hc0, Completion.coe_zero]

end FarTopology.InstantonClosed.Cylinder
