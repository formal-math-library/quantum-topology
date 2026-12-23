/-
The linearised operator of two moving perturbations as a moving equation of order zero.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSectionTransfer
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldMap

/-!
# The term of two moving perturbations

Let the gradient at each time be that of a perturbation of the first frame plus that of one of a
second frame moved to the first, as along contractions at a fixed path of frames.  On the fields
of the first frame the linearised operator along a path of connections is the moving equation
with, as term, the drift of the frames, the brackets with the connection and the moved derivatives
of the two gradients, with the opposite sign.  Along a bounded path it is a path of order zero,
and where the frames rest at the first and the second perturbation is zero it is the term of a
trajectory.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.twoGradientTerm`: the derivatives of the two gradients.
* `FarTopology.InstantonClosed.Cylinder.movingPathTerm`: the term.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isMovingOperator_pathLinearization`: the equation.
* `FarTopology.InstantonClosed.Cylinder.exists_isZeroOrderPath_movingPathTerm`: order zero.
* `FarTopology.InstantonClosed.Cylinder.movingPathTerm_eq_of_rest`: the term at rest.
* `FarTopology.InstantonClosed.Cylinder.exists_movingPath`: the path along a solution, with its
  limits and rates.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  (P : PerturbationFamily e) (P' : PerturbationFamily e')

/-- The derivatives at `A` of the gradients of `η` and of `η'`, the latter moved to the fields of
the first frame, on the fields of the first frame. -/
def twoGradientTerm (η : P.Element) (η' : P'.Element) {A : Form M} (hA : IsConnection A) :
    End ℝ (PairFields e) :=
  gradientDerivEnd P η hA + mulField _ (contMDiff_secondOuter (e := e) (e' := e')) *
    (frameFields e e').toLinearEquiv.conj
      (gradientDerivEnd P' η' (isConnection_matForm e e' hA)) *
    mulField _ (contMDiff_secondInner (e := e) (e' := e'))

variable (F : ℝ → OrientedFrame o) (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (η : ℝ → P.Element) (η' : ℝ → P'.Element)

/-- The term of the linearised operator beside the moving Hessian. -/
def movingPathTerm (t : ℝ) {A : Form M} (hA : IsConnection A) : End ℝ (PairFields e) :=
  -(mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) +
    bracketMap (formField e A hA) +
    mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t) *
      twoGradientTerm P P' (η t) (η' t) (isConnection_matForm (F t) e hA) *
      mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t))

/-- Along a line the two gradients have the derivatives as velocities. -/
theorem hasDerivAt_twoGradient_line (η : P.Element) (η' : P'.Element) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) (a : Fin 3) (x : M) :
    HasDerivAt (fun s : ℝ => (P.gradient η (A + s • b) + matForm (cofactorField e' e)
        (P'.gradient η' (matForm (e.transition e') (A + s • b)))) a x)
      ((P.gradientDeriv η A b + matForm (cofactorField e' e) (P'.gradientDeriv η'
        (matForm (e.transition e') A) (matForm (e.transition e') b))) a x) 0 := by
  refine (hasDerivAt_gradient_zero P η hA hb a x).fun_add ?_
  simp only [matForm_add, matForm_smul]
  exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun c _ =>
    (hasDerivAt_gradient_zero P' η' (isConnection_matForm e e' hA) (isConnection_matForm e e' hb)
      c x).const_smul (cofactorField e' e x a c)

/-- The derivatives of the two gradients on a field are a form. -/
theorem toPair_twoGradientTerm (η : P.Element) (η' : P'.Element) {A : Form M}
    (hA : IsConnection A) (v : PairFields e) :
    toPair (twoGradientTerm P P' η η' hA v) =
      (0, P.gradientDeriv η A (toPair v).2 + matForm (cofactorField e' e) (P'.gradientDeriv η'
        (matForm (e.transition e') A) (matForm (e.transition e') (toPair v).2))) := by
  have hr : ∀ x, rootDensity e e' x ≠ 0 := fun x => (rootDensity_pos e e' x).ne'
  simp only [twoGradientTerm, LinearMap.add_apply, Module.End.mul_apply,
    LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearIsometryEquiv.toLinearEquiv_symm, map_add, gradientDerivEnd, toPair_liftPairMap,
    toPair_mulField_componentMap, toPair_frameFields, toPair_frameFields_symm,
    matForm_smul_field, inv_smul_smul₀ (hr _)]
  refine Prod.ext ?_ ?_
  · funext x
    simp
  · rfl

variable [T2Space M]

/-- **The linearised operator is the moving equation** with this term. -/
theorem isMovingOperator_pathLinearization {G : ℝ → Form M → Form M}
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) :
    IsMovingOperator e F (fun t => movingPathTerm P P' F hF η η' t (hA t))
      (pathLinearization e F G A) := by
  intro u t
  set p : ℝ → PairFields e := pathPairFields e F u
  have hp : IsSmoothFamily fun s => ⇑(p s) :=
    (isSmoothFamily_rootDensity (e := e) F hF).smul (isSmoothFamily_smoothField F u)
  set q : PairFields e := FrameFields.mk e.isFrame (fun x => deriv (fun s => p s x) t)
    (contMDiff_slice (contMDiff_timeDeriv hp) t)
  set w := smoothField (F t) u t
  set L := frameHessian e (F t) (p t) - movingPathTerm P P' F hF η η' t (hA t) (p t)
  refine ⟨(frameFields e (F t)).symm (q - L), ?_, fun φ => ?_⟩
  · -- the value
    set A₁ := matForm ((F t).transition e) (A t)
    have hA₁ : IsConnection A₁ := isConnection_matForm (F t) e (hA t)
    have hw : IsConnection (toPair w).2 := (isSmoothPair_toPair w).2.2
    have hb₁ : IsConnection (matForm ((F t).transition e) (toPair w).2) :=
      isConnection_matForm (F t) e hw
    set W := P.gradientDeriv (η t) A₁ (matForm ((F t).transition e) (toPair w).2) +
      matForm (cofactorField e' e) (P'.gradientDeriv (η' t) (matForm (e.transition e') A₁)
        (matForm (e.transition e') (matForm ((F t).transition e) (toPair w).2)))
    have hW : IsConnection W := (isConnection_gradientDeriv P _ hA₁ hb₁).add
      (isConnection_matForm_cofactor _ _ (isConnection_gradientDeriv P' _
        (isConnection_matForm e e' hA₁) (isConnection_matForm e e' hb₁)))
    have hd : ∀ a x, HasDerivAt (fun s : ℝ => G t (matForm (fun y => (e.transition (F t) y)⁻¹)
        (A t + s • (toPair w).2)) a x) (W a x) 0 := fun a x => by
      rw [inv_transition e (F t)]
      refine (hasDerivAt_twoGradient_line P P' (η t) (η' t) hA₁ hb₁ a x).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
      dsimp only
      rw [hG t _ (isConnection_matForm (F t) e ((hA t).add (hw.smul s))), matForm_add,
        matForm_smul]
    have hlin := toPair_frameHessian_add_linearTerm F hF t (hA t) w hW hd
    have hΓ : twoGradientTerm P P' (η t) (η' t) hA₁
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) (p t)) =
        formField e W hW := toPair_injective <| by
      rw [toPair_twoGradientTerm, toPair_formField,
        show p t = frameFields e (F t) w from rfl, toPair_intoGradient F hF, inv_transition]
    have hbr : mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap (frameFields e (F t) (formField (F t) (A t) (hA t))) (p t)) =
        bracketMap (formField e (A t) (hA t)) (p t) := FrameFields.ext' <| funext fun x => by
      have hv : formField (F t) (A t) (hA t) x = formField e (A t) (hA t) x :=
        Subtype.ext <| by
          rw [← pairVec_toPair, ← pairVec_toPair, toPair_formField, toPair_formField]
      simp [inverseRoot, hv, smul_smul, (rootDensity_pos e (F t) x).ne']
    have hsum : L = frameHessian e (F t) (p t) +
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) (p t) +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
            (bracketMap (frameFields e (F t) (formField (F t) (A t) (hA t))) (p t)) +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t)
            (formField e W hW)) := by
      rw [hbr, ← hΓ]
      simp only [L, movingPathTerm, LinearMap.neg_apply, LinearMap.add_apply,
        Module.End.mul_apply]
      abel
    have hr := fun x => (rootDensity_pos e (F t) x).ne'
    have hq : toPair q = (fun x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).1 x +
        rootDensity e (F t) x • (timeDeriv (u : PairPath M) t).1 x,
      fun a x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).2 a x +
        rootDensity e (F t) x • (timeDeriv (u : PairPath M) t).2 a x) := by
      have key : ∀ (k : Fin 4) x, ((q x : imaginaryValues) : PairValue) k =
          deriv (fun s => rootDensity e (F s) x) t • pairVec (toPair w) x k +
            rootDensity e (F t) x • pairVec (timeDeriv (u : PairPath M) t) x k := fun k x => by
        let π : imaginaryValues →L[ℝ] ℍ[ℝ] :=
          (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp imaginaryValues.subtypeL
        have hr' := ((contDiff_time (isSmoothFamily_rootDensity (e := e) F hF) x).differentiable
          (by simp) t).hasDerivAt
        have hu : HasDerivAt (fun s => pairVec ((u : PairPath M) s) x k)
            (pairVec (timeDeriv (u : PairPath M) t) x k) t := by
          fin_cases k
          · exact ((contDiff_time (F := fun t => ((u : PairPath M) t).1) u.2.1.1
              x).differentiable (by simp) t).hasDerivAt
          all_goals exact ((contDiff_time (F := fun t => ((u : PairPath M) t).2 _) (u.2.1.2 _)
            x).differentiable (by simp) t).hasDerivAt
        refine ((π.hasFDerivAt.comp_hasDerivAt t ((contDiff_time hp x).differentiable (by simp)
          t).hasDerivAt).congr_of_eventuallyEq (.of_forall fun s => ?_)).unique
            ((hr'.fun_smul hu).congr_deriv ?_)
        · show rootDensity e (F s) x • pairVec ((u : PairPath M) s) x k =
            ((p s x : imaginaryValues) : PairValue) k
          rw [← toPair_smoothField (e := F s) u s, pairVec_toPair]
          rfl
        · rw [show (toPair w) = (u : PairPath M) t from toPair_smoothField u t, add_comm]
      exact Prod.ext (funext fun x => key 0 x)
        (funext fun a => funext fun x => (key a.succ x).trans (by fin_cases a <;> rfl))
    rw [toPair_frameFields_symm, map_sub, hq, hsum]
    rw [show frameFields e (F t) w = p t from rfl] at hlin
    rw [hlin]
    simp only [pathLinearization, show toPair w = (u : PairPath M) t from toPair_smoothField u t]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, add_sub_add_left_eq_sub, ← smul_sub,
        inv_smul_smul₀ (hr x)]
  · -- the weak derivative
    rw [LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
    simp only [FrameFields.inner_def]
    exact hasDerivAt_integral_family (e := e) (f := fun s x => ⟪p s x, φ x⟫)
      (f' := fun s x => ⟪deriv (fun r => p r x) s, φ x⟫)
      (fun s => (p s).contMDiff.continuous.inner φ.contMDiff.continuous)
      ((contMDiff_timeDeriv hp).continuous.inner (φ.contMDiff.continuous.comp continuous_snd))
      (fun s x => by
        simpa using (((contDiff_time hp x).differentiable (by simp) s).hasDerivAt).inner ℝ
          (hasDerivAt_const s (φ x))) t

/-- **A path of order zero** along a bounded path of connections. -/
theorem exists_isZeroOrderPath_movingPathTerm [ConnectedSpace M] {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η') {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (hp : IsBddPairPath e fun t => (0, A t)) :
    ∃ B, IsZeroOrderPath isConnection_trivial
      (fun t => movingPathTerm P P' F hF η η' t (hA t)) B := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  obtain ⟨hD, -, hI, hJ⟩ := isSmoothFamily_multipliers F hF
  have hml := fun t (ht : t ≤ -R) => frameMultipliers_congr (e := e) F (hl t ht)
  have hmr := fun t (ht : R ≤ t) => frameMultipliers_congr (e := e) F (hr t ht)
  obtain ⟨_, hdrift⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hD
    (fun t ht => ((driftTerm_eq_zero_of_ray F hF).2 hl t ht).trans
      ((driftTerm_eq_zero_of_ray F hF).2 hl _ le_rfl).symm)
    fun t ht => ((driftTerm_eq_zero_of_ray F hF).1 hr t ht).trans
      ((driftTerm_eq_zero_of_ray F hF).1 hr _ le_rfl).symm
  obtain ⟨_, hinto⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hI
    (fun t ht => (hml t ht).2.1) fun t ht => (hmr t ht).2.1
  obtain ⟨_, hfrom⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hJ
    (fun t ht => (hml t ht).2.2) fun t ht => (hmr t ht).2.2
  obtain ⟨_, hbr, -⟩ := exists_pathTerms P 0 (isConnection_trivial (M := M)) hA
    (by simpa using hp)
  have hS := isSmoothFramePath_of_smooth hF
  have hU : IsSmoothFamily fun t x => componentMap 0 ((F t).transition e x) :=
    isSmoothFamily_componentMap (s := fun _ _ => 0) (T := fun t => (F t).transition e)
      contMDiff_const hS.smooth_symm
  obtain ⟨_, hUB⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hU (R := R)
    (fun t ht => by rw [hl t ht]) fun t ht => by rw [hr t ht]
  obtain ⟨_, hinner⟩ := (isJetBounded_mulField (e := e) _
    (contMDiff_secondInner (e := e) (e' := e'))).exists_isZeroOrderPath isConnection_trivial
  obtain ⟨_, houter⟩ := (isJetBounded_mulField (e := e) _
    (contMDiff_secondOuter (e := e) (e' := e'))).exists_isZeroOrderPath isConnection_trivial
  have hA₁ : ∀ t, IsConnection (matForm ((F t).transition e) (A t)) := fun t =>
    isConnection_matForm (F t) e (hA t)
  have hA₂ : ∀ t, IsConnection (matForm (e.transition e') (matForm ((F t).transition e) (A t))) :=
    fun t => isConnection_matForm e e' (hA₁ t)
  have hf : IsBddFieldPath hT fun t => formField e (A t) (hA t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => toPair_injective (by
      rw [hp.toPair_fieldPath, toPair_formField]))).mp
      (hp.isBddFieldPath_fieldPath isConnection_trivial)
  have hp₁ : IsBddFieldPath hT fun t => formField e _ (hA₁ t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => mulField_componentMap_formField _ _ _)).mp
      (hUB.isBddFieldPath isConnection_trivial hf)
  have hp₂ : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e') isConnection_trivial)
      fun t => formField e' _ (hA₂ t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => frameFields_symm_mulField_formField _ _)).mp
      (isBddFieldPath_frameFields_symm (hinner.isBddFieldPath isConnection_trivial hp₁))
  have hs₁ : IsSmoothPath fun t => matForm ((F t).transition e) (A t) :=
    isSmoothPath_matForm (fun a b => hS.smooth_symm a b) fun a => hp.smooth_snd a
  have hs₂ := isSmoothPath_matForm (T := fun _ => e.transition e')
    (fun i j => (contMDiff_transition e e' i j).comp contMDiff_snd) hs₁
  obtain ⟨_, hΓ₁⟩ := exists_isZeroOrderPath_gradientDerivEnd P hA₁ hη hs₁ hp₁
  obtain ⟨_, hΓ'⟩ := exists_isZeroOrderPath_gradientDerivEnd P' hA₂ hη' hs₂ hp₂
  obtain ⟨_, hΓ'e⟩ := hΓ'.exists_frameConj (e := e)
  obtain ⟨_, hΓ₂⟩ := houter.exists_comp hΓ'e
  obtain ⟨_, hΓ₂'⟩ := hΓ₂.exists_comp hinner
  obtain ⟨_, hΓ⟩ := hΓ₁.exists_add hΓ₂'
  obtain ⟨_, hG⟩ := hfrom.exists_comp hΓ
  obtain ⟨_, hG'⟩ := hG.exists_comp hinto
  obtain ⟨_, h1⟩ := hdrift.exists_add hbr
  obtain ⟨_, h2⟩ := h1.exists_add hG'
  obtain ⟨B, hB⟩ := h2.exists_smul (s := fun _ => -1) fun j =>
    isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) j
  refine ⟨B, ?_⟩
  convert hB using 1
  funext t
  refine LinearMap.ext fun u => ?_
  simp only [movingPathTerm, twoGradientTerm, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, hessianEnd,
    gradientDerivEnd_zero_element, add_zero, neg_one_smul]
  rw [(hessianEnd_apply_congr P 0 (isConnection_trivial.add (hA t)) (hA t)
    (zero_add (A t)).symm u).1, extendedHessianEnd_add isConnection_trivial (hA t)]
  simp

omit [T2Space M] in
/-- **At rest the term is that of a trajectory.** -/
theorem movingPathTerm_eq_of_rest {t : ℝ} (hFt : ∀ᶠ s in 𝓝 t, F s = e) (hη' : η' t = 0)
    {A : Form M} (hA : IsConnection A) :
    movingPathTerm P P' F hF η η' t hA =
      extendedHessianEnd isConnection_trivial - hessianEnd P (η t) hA := by
  refine LinearMap.ext fun v => ?_
  have hFt₀ : F t = e := hFt.self_of_nhds
  have hdr := driftTerm_eq_zero F (e := e) (hFt.mono fun s hs => hs.trans hFt₀.symm)
  have hT : (F t).transition e = fun _ => 1 := by
    funext x; rw [hFt₀, transition_self_eq_one]
  have hcof : ∀ x, cofactorField e (F t) x = 1 := fun x => by
    simp [cofactorField, hFt₀, transition_self_eq_one]
  have hA₁ : matForm ((F t).transition e) A = A := by rw [hT, matForm_one]
  have hext : extendedHessianEnd hA v =
      extendedHessianEnd isConnection_trivial v + bracketMap (formField e A hA) v := by
    rw [← extendedHessianEnd_add isConnection_trivial hA v]
    exact ((hessianEnd_apply_congr P 0 hA (isConnection_trivial.add hA) (zero_add A) v).1).symm
  refine toPair_injective ?_
  simp only [movingPathTerm, twoGradientTerm, hessianEnd, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.add_apply, Module.End.mul_apply, LinearEquiv.conj_apply_apply, hη',
    gradientDerivEnd_zero_element, map_zero, add_zero, hext, map_add, map_sub, map_neg, hdr]
  rw [show toPair (mulField (0 : M → imaginaryValues →L[ℝ] imaginaryValues) _ v) = 0 from rfl,
    gradientDerivEnd, gradientDerivEnd, toPair_liftPairMap]
  have hroot : ∀ x, rootDensity e (F t) x = 1 := fun x => by rw [hFt₀, rootDensity_self]
  have hm : ∀ {Z : M → imaginaryValues →L[ℝ] imaginaryValues}
      (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z) (w : PairFields e),
      (∀ x, Z x = pairMultiplier (0, fun a b => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b)) →
        toPair (mulField Z hZ w) = (0, (toPair w).2) := fun {Z} hZ w h => by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · show (Z x (w x)).1 0 = 0
      rw [h]
      simp
    · show (Z x (w x)).1 a.succ = (w x).1 a.succ
      rw [h, coe_pairMultiplier]
      simp [Matrix.one_apply]
  have hin : ∀ x, intoGradient e F t x =
      pairMultiplier (0, fun a b => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) := fun x => by
    simp [intoGradient, hroot, hT]
  have hout : ∀ x, fromGradient e F t x =
      pairMultiplier (0, fun a b => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) := fun x => by
    simp [fromGradient, hroot, hcof]
  rw [hm _ _ hout, toPair_liftPairMap, hm _ _ hin, hA₁]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp
  · simp
    abel

/-- **The path of the term along a path with ends, with its limits.**  Where the frames rest at
the first outside an interval and there the perturbations are `π` and zero, the extensions of the
term tend exponentially to the terms of the ends. -/
theorem exists_movingPath_of_ends [ConnectedSpace M] {a : ℝ} (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    {π : P.Element} (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
    {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    {A : ℝ → Form M} (hc : ∀ t, IsConnection (A t)) (hs : IsSmoothPath A)
    (hm : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hp : IsExpSmall e (Ici 0) fun t => (0, A t - β)) :
    ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ), 0 < κ ∧
      IsZeroOrderPath isConnection_trivial
        (fun t => movingPathTerm P P' F hF η η' t (hc t)) B ∧
      (∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖B t - endTerm P π hβ‖ ≤ C * Real.exp (-κ * t)) ∧
      Tendsto B atBot (𝓝 (endTerm P π hα)) ∧ Tendsto B atTop (𝓝 (endTerm P π hβ)) := by
  have hpath : IsBddPairPath e fun t => (0, A t) := by
    simpa using isBddPairPath_sub_of_ends hc hs hm hp hα hβ isConnection_trivial
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_movingPathTerm P P' F hF η η' (R := a)
    (fun t ht => by rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe _ (by rw [abs_neg, abs_of_nonneg ha])])
    (fun t ht => by rw [hFe t (ht.trans (le_abs_self t)), hFe _ (le_abs_self a)]) hη hη' hc hpath
  have hrest : ∀ t, a < |t| → B t = endTerm P π (hc t) := fun t ht => by
    refine ContinuousLinearMap.ext fun z => ?_
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      have hev : ∀ᶠ s in 𝓝 t, F s = e :=
        ((continuous_abs.tendsto t).eventually (eventually_gt_nhds ht)).mono
          fun s hs => hFe s hs.le
      rw [hB.apply_coe, endTerm_coe, movingPathTerm_eq_of_rest P P' F hF η η' hev (hπ' t ht),
        hπ t ht, LinearMap.sub_apply]
  obtain ⟨L, hL0, hL⟩ := exists_norm_endTerm_sub_le P π
  -- a rate outside the interval gives one up to it
  have key : ∀ {c : Form M} (hcc : IsConnection c) {R δ : ℝ}, 0 < R → 0 < δ → ∀ t,
      (∀ i x, ‖A t i x - c i x‖ ≤ R * Real.exp (-δ * |t|)) → ‖B t - endTerm P π hcc‖ ≤
        (L * R + (‖B‖ + ‖endTerm P π hcc‖) * Real.exp (δ * a)) * Real.exp (-δ * |t|) :=
    fun {c} hcc {R δ} hR hδ t hd => by
    rcases lt_or_ge a |t| with ht | ht
    · rw [hrest t ht]
      refine (hL hcc (hc t) _ (by positivity) hd).trans ?_
      rw [add_mul, mul_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · refine ((norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm t) le_rfl)).trans ?_
      rw [add_mul (L * R), mul_assoc (‖B‖ + _)]
      refine le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (by positivity) ?_)
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
  obtain ⟨R, δ, hR, hδ, hRb⟩ := exists_norm_sub_le_of_isExpSmall hm
  obtain ⟨R', δ', hR', hδ', hRb'⟩ := exists_norm_sub_le_of_isExpSmall hp
  obtain ⟨C, κ, hκ, h⟩ := exists_exp_rates B (a := endTerm P π hα) (b := endTerm P π hβ)
    (by positivity) (by positivity) hδ hδ' (fun t ht => key hα hR hδ t (hRb t ht))
    fun t ht => key hβ hR' hδ' t (hRb' t (zero_le_one.trans ht))
  exact ⟨B, C, κ, hκ, hB, h⟩

/-- The path of the term along a solution, with its limits. -/
theorem exists_movingPath [ConnectedSpace M] {a : ℝ} (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    {π : P.Element} (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
    {G : ℝ → Form M → Form M} {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    {A : ℝ → Form M} (hA : IsPathSolution e F G α β A) :
    ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ), 0 < κ ∧
      IsZeroOrderPath isConnection_trivial
        (fun t => movingPathTerm P P' F hF η η' t (hA.1 t)) B ∧
      (∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖B t - endTerm P π hβ‖ ≤ C * Real.exp (-κ * t)) ∧
      Tendsto B atBot (𝓝 (endTerm P π hα)) ∧ Tendsto B atTop (𝓝 (endTerm P π hβ)) :=
  exists_movingPath_of_ends P P' F hF η η' ha hFe hη hη' hπ hπ' hα hβ hA.1 hA.2.1 hA.2.2.2.1
    hA.2.2.2.2

end FarTopology.InstantonClosed.Cylinder

end
