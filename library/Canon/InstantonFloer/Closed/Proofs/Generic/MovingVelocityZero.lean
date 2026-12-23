/-
Solutions of a moving equation are zeros of the model map.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyDamping
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathComponents
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationEnergy

/-!
# Solutions in the moving model

At a solution the field of the equation less the drift of the frames is orthogonal to the gauge
orbits, so coclosed, and the equation of the first order may be differentiated in the time.  So at
a point which reads a solution from a critical point in the slice at `α` the map vanishes.

## Main results

* `FarTopology.InstantonClosed.covAdjoint_movingField_eq_zero`: coclosedness.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.map_eq_zero`: reading points are zeros.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}

/-- **The field less the drift is coclosed** at a connection where the field of the first frame is
orthogonal to the gauge orbits. -/
theorem covAdjoint_movingField_eq_zero {G : ℝ → Form M → Form M}
    (hG : ∀ t b, IsConnection b → IsConnection (G t b)) {t : ℝ}
    (horth : ∀ B, IsConnection B → IsGaugeOrthogonal e B (starCurvature e B + G t B)) {A : Form M}
    (hA : IsConnection A) :
    covAdjoint (F t) A (starCurvature (F t) A + pathGradient e F G t A) = 0 := by
  have hc : IsConnection (matForm ((F t).transition e) A) := isConnection_matForm (F t) e hA
  have hV : starCurvature (F t) A + pathGradient e F G t A = matForm (cofactorField e (F t))
      (starCurvature e (matForm ((F t).transition e) A) +
        G t (matForm ((F t).transition e) A)) := by
    have h := starCurvature_matForm_transition e (F t) hc
    rw [matForm_transition_symm] at h
    rw [matForm_add, h, pathGradient, inv_transition]
    rfl
  have ho := (horth _ hc).matForm_cofactor e (F t)
  rw [matForm_transition_symm] at ho
  rw [hV]
  exact ho.covAdjoint_eq_zero hA (isConnection_matForm_cofactor e (F t)
    ((isConnection_starCurvature hc).add (hG t _ hc)))

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The inverse root commutes with the projection to the forms. -/
theorem mulField_inverseRoot_sub_formPart
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) (t : ℝ) (b : PairFields e) :
    mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t) (b - formPart b) =
      functionEnd (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t) b) := by
  refine FrameFields.ext' (funext fun x => ?_)
  simp [functionEnd, inverseRoot, LinearMap.sub_apply]

omit [T2Space M] in
/-- **The function row at a coclosed form**: the moving Hessian and the brackets with the
connection have no function. -/
theorem functionEnd_frameHessian_add_bracket
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) (t : ℝ) {A V : Form M}
    (hA : IsConnection A) (hV : IsConnection V) (h : covAdjoint (F t) A V = 0) :
    functionEnd (frameHessian e (F t) (frameFields e (F t) (formField (F t) V hV)) +
      mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap (frameFields e (F t) (formField (F t) A hA))
          (frameFields e (F t) (formField (F t) V hV)))) = 0 := by
  set u := formField (F t) A hA
  set v := formField (F t) V hV
  have heq : frameHessian e (F t) (frameFields e (F t) v) +
      mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap (frameFields e (F t) u) (frameFields e (F t) v)) =
      frameFields e (F t) (extendedHessianEnd (isConnection_trivial.add hA) v) := by
    rw [extendedHessianEnd_add isConnection_trivial hA, map_add, frameHessian_apply,
      LinearIsometryEquiv.symm_apply_apply]
    congr 1
    refine FrameFields.ext' (funext fun x => ?_)
    have hr := (rootDensity_pos e (F t) x).ne'
    simp [inverseRoot, frameFields_apply, smul_smul, hr]
    rfl
  rw [heq, functionEnd_frameFields, show functionEnd
      (extendedHessianEnd (isConnection_trivial.add hA) v) = 0 from toPair_injective (by
    rw [toPair_functionEnd, toPair_extendedHessianEnd, toPair_formField, map_zero]
    exact Prod.ext ((congrArg (fun B => covAdjoint (F t) B V) (zero_add A)).trans h) rfl),
    map_zero]

variable (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → Form M → Form M} (hG : ∀ t b, IsConnection b → IsConnection (G t b))
  {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (hs : IsSmoothPath A)

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
include hF hs in
/-- The velocity of the components times the root by the product rule. -/
theorem formVelocity_densityComponents {t : ℝ}
    (hd : ∀ a x, deriv (fun s => A s a x) t = pathField e F G t (A t) a x) :
    formVelocity (densityComponents e F A) t = fun a x =>
      deriv (fun s => rootDensity e (F s) x) t • A t a x +
        rootDensity e (F t) x • pathField e F G t (A t) a x := by
  funext a x
  refine (((contDiff_time (isSmoothFamily_rootDensity F hF) x).differentiable (by simp)
    t).hasDerivAt.fun_smul ((contDiff_time (hs a) x).differentiable (by simp) t).hasDerivAt).deriv
      |>.trans ?_
  rw [hd, add_comm]

omit [T2Space M] in
include hs hA in
/-- **The equation of the first order** on the fields of the first frame. -/
theorem formField_velocity_eq {t : ℝ}
    (hd : ∀ a x, deriv (fun s => A s a x) t = pathField e F G t (A t) a x)
    (h0 : IsConnection (densityComponents e F A t))
    (h1 : IsConnection (formVelocity (densityComponents e F A) t)) :
    formField e (formVelocity (densityComponents e F A) t) h1 =
      formPart (frameHessian e (F t) (formField e (densityComponents e F A t) h0)) +
        movingTerm e F hF hG t (formField e (densityComponents e F A t) h0) := by
  refine toPair_injective ?_
  rw [toPair_formField, formVelocity_densityComponents hF hs hd]
  exact ((congrArg (fun u => toPair (formPart (frameHessian e (F t) u) +
    movingTerm e F hF hG t u)) (frameFields_formField (F t) (hA t)).symm).trans
      (toPair_formPart_frameHessian_add_movingTerm F hF hG t (hA t))).symm

omit [T2Space M] in
include hs in
/-- The velocity less the drift is the field less the drift. -/
theorem formField_velocity_sub_drift {t : ℝ}
    (hd : ∀ a x, deriv (fun s => A s a x) t = pathField e F G t (A t) a x)
    (hd0 : IsConnection (densityComponents e F A t))
    (h1 : IsConnection (formVelocity (densityComponents e F A) t))
    (hV : IsConnection (starCurvature (F t) (A t) + pathGradient e F G t (A t))) :
    formField e (formVelocity (densityComponents e F A) t) h1 -
        mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t)
          (formField e (densityComponents e F A t) hd0) =
      frameFields e (F t)
        (formField (F t) (starCurvature (F t) (A t) + pathGradient e F G t (A t)) hV) := by
  rw [frameFields_formField]
  refine FrameFields.ext' (funext fun x => Subtype.ext (PiLp.ext fun k => ?_))
  have hr := (rootDensity_pos e (F t) x).ne'
  simp only [FrameFields.coe_sub, Pi.sub_apply, Submodule.coe_sub, PiLp.sub_apply,
    mulField_apply]
  have h0 : ∀ (B : Form M) (hB : IsConnection B),
      WithLp.ofLp ((formField e B hB x : imaginaryValues) : PairValue) 0 = 0 :=
    fun B hB => congrFun (congrArg Prod.fst (toPair_formField (e := e) hB)) x
  have h : ∀ (B : Form M) (hB : IsConnection B) (a : Fin 3),
      WithLp.ofLp ((formField e B hB x : imaginaryValues) : PairValue) a.succ = B a x :=
    fun B hB a =>
    congrFun (congrFun (congrArg Prod.snd (toPair_formField (e := e) hB)) a) x
  refine Fin.cases ?_ (fun a => ?_) k
  · simp only [driftTerm, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      Submodule.coe_add, Submodule.coe_smul, PiLp.add_apply, PiLp.smul_apply, coe_pairMultiplier,
      Fin.cons_zero, h0, smul_zero, add_zero, sub_zero]
  · simp only [driftTerm, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      Submodule.coe_add, Submodule.coe_smul, PiLp.add_apply, PiLp.smul_apply, coe_pairMultiplier,
      Fin.cons_succ, h, formVelocity_densityComponents hF hs hd, densityComponents,
      pathField, Pi.add_apply, matForm, smul_add, Finset.smul_sum, smul_smul]
    simp only [Fin.sum_univ_three]
    match_scalars <;> field_simp <;> ring

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The multiplier of the brackets at a time of the first frame is one. -/
theorem mulField_inverseRoot_self {t : ℝ} (ht : F t = e) (b : PairFields e) :
    mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t) b = b :=
  FrameFields.ext' (funext fun x => by simp [inverseRoot, ht, rootDensity_self])

omit [T2Space M] in
/-- **At a critical point and a time where nothing moves** the equation of the first order has
velocity zero. -/
theorem movingEquation_critical {P : PerturbationFamily e} {π : P.Element} {R : ℝ}
    (hFe : ∀ t, t ≤ -R → F t = e) (hGe : ∀ t, t < -R → G t = P.gradient π) {t : ℝ}
    (ht : t < -R) {a : Form M} (ha : a ∈ criticalSet P π) :
    formPart (extendedHessianEnd isConnection_trivial (formField e a ha.1)) +
      movingTerm e F hF hG t (formField e a ha.1) = 0 := by
  have hFt : F t = e := hFe t ht.le
  have hev : ∀ᶠ s in 𝓝 t, F s = e := (eventually_lt_nhds ht).mono fun s hs => hFe s hs.le
  have hu : frameFields e (F t) (formField (F t) a ha.1) = formField e a ha.1 := by
    rw [frameFields_formField]
    exact toPair_injective (by simp [toPair_formField, hFt, rootDensity_self])
  have hH : frameHessian e (F t) = extendedHessianEnd (e := e) isConnection_trivial := by
    rw [hFt, frameHessian_self]
  have hfield : pathField e F G t a = vectorField P π a := by
    rw [pathField_congr (F' := fun _ => e) (G' := fun _ => P.gradient π) hev (hGe t ht),
      pathField, pathVelocity_const, matForm_zero, zero_add, vectorField]
    simp [pathGradient, transition_self_eq_one, matForm_one]
  have h := toPair_formPart_frameHessian_add_movingTerm F hF hG t ha.1
  rw [hu, hH] at h
  refine toPair_injective (h.trans ?_)
  rw [map_zero, hfield, ha.2]
  refine Prod.ext rfl (funext fun b => funext fun x => ?_)
  have hc : (fun s => rootDensity e (F s) x) =ᶠ[𝓝 t] fun _ => rootDensity e e x :=
    hev.mono fun s hs => by simp only [hs]
  simp [hc.deriv_eq]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The function row in the slice. -/
theorem functionEnd_slice {a b : Form M} (ha : IsConnection a) (hb : IsConnection b)
    (h : covAdjoint e a (b - a) = 0) :
    functionEnd (extendedHessianEnd isConnection_trivial (formField e b hb) +
        bracketMap (formField e a ha) (formField e b hb)) =
      functionEnd (extendedHessianEnd isConnection_trivial (formField e a ha) +
        bracketMap (formField e a ha) (formField e a ha)) := by
  rw [← sub_eq_zero, ← map_sub, ← extendedHessianEnd_add isConnection_trivial ha,
    ← extendedHessianEnd_add isConnection_trivial ha, ← map_sub,
    show formField e b hb - formField e a ha = formField e (b - a) (hb.sub ha) from
      toPair_injective (by simp [toPair_formField])]
  refine toPair_injective ?_
  rw [toPair_functionEnd, toPair_extendedHessianEnd, toPair_formField, map_zero]
  exact Prod.ext ((congrArg (fun c => covAdjoint e c (b - a)) (zero_add a)).trans h) rfl

variable [ConnectedSpace M]

/-- **The derivative of a field along a path** from the equation differentiated in the time. -/
theorem fderiv_field_eq {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : ℝ × (X × H) → H} {q : X} {P : H →L[ℝ] H} {T : ℝ → Y →L[ℝ] H} {T' : Y →L[ℝ] H}
    {a : ℝ → Y} {b c : ℝ → H} {a' : Y} {b' c' : H} {t : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (t, (q, b t))) (hT : HasDerivAt T T' t)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t)
    (heq : ∀ s, P (T s (a s)) + Φ (s, (q, b s)) = c s) :
    fderiv ℝ Φ (t, (q, b t)) (1, (0, b')) = c' - P (T' (a t) + T t a') := by
  have hd := (P.hasFDerivAt.comp_hasDerivAt t (hT.clm_apply ha)).add
    (hΦ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
      ((hasDerivAt_const t q).prodMk hb)))
  exact eq_sub_of_add_eq' ((hd.congr_of_eventuallyEq (.of_forall fun s => (heq s).symm)).unique hc)

omit [ConnectedSpace M] in
/-- The value of the terms beside the principal part, in the second order. -/
theorem forcing_value {v v₂ : PairFields e} (Tv Td b : PairFields e) (hv : formPart v = v)
    (hv₂ : formPart v₂ = v₂) (hB : functionEnd (Tv - Td + b) = 0) (s c : ℝ)
    (x : Completion (PairFields e)) :
    orderForms e (le_refl 2) (s • c • (trivialScale e).embed 2 v + c • x +
          c • ((trivialScale e).embed 2 v₂ -
            orderForms e (le_refl 2) (x + (trivialScale e).embed 2 Tv))) -
        (s • c • (trivialScale e).embed 2 v + c • (trivialScale e).embed 2 Td -
          orderForms e (le_refl 2)
            (s • c • (trivialScale e).embed 2 v + c • (trivialScale e).embed 2 Td)) +
        c • (trivialScale e).embed 2 (functionEnd b) =
      c • (trivialScale e).embed 2 (s • v + v₂ - Tv) := by
  have hf := congrArg ((trivialScale e).embed 2) hB
  simp only [functionEnd, LinearMap.sub_apply, Module.End.one_apply, map_add, map_sub, map_smul,
    map_zero, orderForms_embed, orderForms_orderForms, formPart_formPart, hv, hv₂] at hf ⊢
  rw [← sub_eq_zero]
  refine Eq.trans ?_ ((congrArg (fun y => c • y) hf).trans (smul_zero c))
  module

/-- A linear map of a time and a pair at a cut multiple of a direction. -/
theorem apply_cut_direction {X H K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (D : ℝ × (X × H) →L[ℝ] K) {χ c : ℝ}
    (h : (χ - c) • D (1, 0) = 0) (v : H) :
    D (χ, (0, c • v)) = c • D (1, (0, v)) := by
  rw [show ((χ, (0, c • v)) : ℝ × X × H) =
      (χ - c) • ((1 : ℝ), (0 : X × H)) + c • ((1 : ℝ), ((0 : X), v)) by simp,
    map_add, map_smul, map_smul, h, zero_add]

omit [ConnectedSpace M] in
/-- A lifted multiple of a field with the cut weight is one with the weight. -/
theorem orderHessian_cut {L' : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {χ c : ℝ} {t : ℝ} {u d : PairFields e}
    (hL' : L' ((trivialScale e).embed 3 u) = (trivialScale e).embed 3 d) (hd : χ • d = c • d) :
    orderHessian e (F t) 2 (χ • L' ((trivialScale e).embed 3 u)) =
      c • (trivialScale e).embed 2 (frameHessian e (F t) d) := by
  rw [hL', ← map_smul ((trivialScale e).embed 3), hd, map_smul, map_smul, orderHessian_embed]

omit [ConnectedSpace M] in
/-- The gauge brackets with the weighted velocity less the cut drift. -/
theorem gauge_cut {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {L : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {χ c t : ℝ}
    {u u₁ d : PairFields e}
    (hΛ : ∀ v w, Λ ((trivialScale e).embed 2 v) ((trivialScale e).embed 2 w) =
      (trivialScale e).embed 2 (mulField _
        (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap v w - formPart (bracketMap v w))))
    (hL : L ((trivialScale e).embed 2 u) = (trivialScale e).embed 2 d) (hd : χ • d = c • d) :
    Λ ((trivialScale e).embed 2 u)
        (c • (trivialScale e).embed 2 u₁ - χ • L ((trivialScale e).embed 2 u)) =
      c • (trivialScale e).embed 2 (functionEnd (mulField _
        (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap u (u₁ - d)))) := by
  rw [hL, ← map_smul ((trivialScale e).embed 2) χ d, hd, map_smul, ← smul_sub, ← map_sub,
    map_smul, hΛ, mulField_inverseRoot_sub_formPart hF]

omit [ConnectedSpace M] in
/-- **The terms beside the principal part where fields solve the equation of the first order**:
the value of the principal part. -/
theorem movingForcing_of_solution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r R : ℝ}
    {Φ : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {L L' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {t c : ℝ} {q : X}
    {u u₁ u₂ d : PairFields e}
    (hΛ : ∀ v w, Λ t ((trivialScale e).embed 2 v) ((trivialScale e).embed 2 w) =
      (trivialScale e).embed 2 (mulField _
        (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap v w - formPart (bracketMap v w))))
    (hL : L t ((trivialScale e).embed 2 u) = (trivialScale e).embed 2 d)
    (hL' : L' t ((trivialScale e).embed 3 u) = (trivialScale e).embed 3 d)
    (hd : cutWeight r R t • d = c • d)
    (hrate : cutWeight r R t • frameRate e F t = c • frameRate e F t)
    (htime : (cutWeight r R t - c) •
      fderiv ℝ Φ (t, (q, (trivialScale e).embed 2 u)) (1, 0) = 0)
    (hD : fderiv ℝ Φ (t, (q, (trivialScale e).embed 2 u)) (1, (0, (trivialScale e).embed 2 u₁)) =
      (trivialScale e).embed 2 u₂ - orderForms e (le_refl 2)
        (frameRate e F t ((trivialScale e).embed 3 u) +
          orderHessian e (F t) 2 ((trivialScale e).embed 3 u₁)))
    (h₁ : formPart u₁ = u₁) (h₂ : formPart u₂ = u₂)
    (hfun : functionEnd (frameHessian e (F t) (u₁ - d) +
      mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap u (u₁ - d))) = 0) :
    movingForcing e F r R Φ Λ L L'
        (t, (q, ((trivialScale e).embed 3 u, c • (trivialScale e).embed 2 u₁))) =
      c • (trivialScale e).embed 2
        ((r * Real.tanh t) • u₁ + u₂ - frameHessian e (F t) u₁) := by
  simp only [movingForcing, (trivialScale e).inclusion_embed 2, _root_.sub_apply,
    ContinuousLinearMap.id_apply]
  rw [apply_cut_direction (fderiv ℝ Φ (t, (q, (trivialScale e).embed 2 u))) htime,
    orderHessian_cut hL' hd, gauge_cut hF hΛ hL hd,
    show cutWeight r R t • frameRate e F t ((trivialScale e).embed 3 u) =
      c • frameRate e F t ((trivialScale e).embed 3 u) from DFunLike.congr_fun hrate _,
    hD, orderHessian_embed]
  exact forcing_value (frameHessian e (F t) u₁) (frameHessian e (F t) d)
    (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t) (bracketMap u (u₁ - d)))
    h₁ h₂ (by rwa [← map_sub]) _ c _

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ} {q : X} {α' β' : Form M}

omit [ConnectedSpace M] in
/-- **The row of paths at a solution**: the value of the principal part is the forcing. -/
theorem pathRow_of_solution {Φ : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e)}
    (hΦ : ContDiff ℝ ∞ Φ)
    (hΦv : ∀ t q u, Φ (t, (q, (trivialScale e).embed 2 u)) =
      (trivialScale e).embed 2 (movingTerm e F hF (hG q) t u))
    (hΦt : ∀ t p, R < |t| → fderiv ℝ Φ (t, p) (1, 0) = 0)
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΛ : ∀ t v w, Λ t ((trivialScale e).embed 2 v) ((trivialScale e).embed 2 w) =
      (trivialScale e).embed 2 (mulField _
        (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap v w - formPart (bracketMap v w))))
    {L L' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hL : ∀ t u, L t ((trivialScale e).embed 2 u) = (trivialScale e).embed 2
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u))
    (hL' : ∀ t u, L' t ((trivialScale e).embed 3 u) = (trivialScale e).embed 3
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u))
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    (horth : ∀ t B, IsConnection B → IsGaugeOrthogonal e B (starCurvature e B + G q t B))
    (hd : ∀ t a x, deriv (fun s => A s a x) t = pathField e F (G q) t (A t) a x)
    (hC : IsEndPath e α' β' (densityComponents e F A)) (hα' : IsConnection α')
    (hβ' : IsConnection β') (hA : ∀ t, IsConnection (A t)) (hs : IsSmoothPath A) (t : ℝ) :
    movingForcing e F r R Φ Λ L L'
        (t, (q, ((trivialScale e).embed 3 (formField e (densityComponents e F A t) (hC.1 t)),
          Real.exp (weightLog r t) • (trivialScale e).embed 2
            (formField e (formVelocity (densityComponents e F A) t)
              (isConnection_formVelocity_iterate hC.2.1 hC.1 1 t))))) =
      Real.exp (weightLog r t) • (trivialScale e).embed 2
        ((r * Real.tanh t) • formField e (formVelocity (densityComponents e F A) t)
            (isConnection_formVelocity_iterate hC.2.1 hC.1 1 t) +
          formField e (formVelocity^[2] (densityComponents e F A) t)
            (isConnection_formVelocity_iterate hC.2.1 hC.1 2 t) -
          frameHessian e (F t) (formField e (formVelocity (densityComponents e F A) t)
            (isConnection_formVelocity_iterate hC.2.1 hC.1 1 t))) := by
  have hout : ∀ {s : ℝ}, ¬ |s| ≤ R + 1 → R < |s| := fun h => by linarith [not_le.1 h]
  have hdrift : ∀ {s : ℝ}, R < |s| → driftTerm e F s = 0 := fun {s} hs => driftTerm_eq_zero F <| by
    rcases lt_abs.1 hs with h' | h'
    · filter_upwards [Ioi_mem_nhds h'] with s' hs'
      rw [hr s' (le_of_lt hs'), hr s h'.le]
    · filter_upwards [Iio_mem_nhds (show s < -R by linarith)] with s' hs'
      rw [hl s' (le_of_lt hs'), hl s (by linarith)]
  refine movingForcing_of_solution hF (hΛ t) (hL t _) (hL' t _) ?_ ?_ ?_
    (fderiv_field_eq (hΦ.differentiable (by simp) _)
      ((contDiff_orderHessian F hF 2).differentiable (by simp) t).hasDerivAt
      (hasDerivAt_embed_formVelocity hC hα' hβ' 0 3 t)
      (hasDerivAt_embed_formVelocity hC hα' hβ' 0 2 t)
      (hasDerivAt_embed_formVelocity hC hα' hβ' 1 2 t) fun s => ?_)
    (formPart_formField _) (formPart_formField _) ?_
  · by_cases ht : |t| ≤ R + 1
    · rw [cutWeight_of_abs_le ht]
    · rw [show mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) _ =
          (0 : PairFields e) from FrameFields.ext' (funext fun x => by
        simp [hdrift (hout ht)]), smul_zero, smul_zero]
  · by_cases ht : |t| ≤ R + 1
    · rw [cutWeight_of_abs_le ht]
    · rw [(isBddSmooth_frameRate hF hl hr).2 t (hout ht), smul_zero, smul_zero]
  · by_cases ht : |t| ≤ R + 1
    · rw [cutWeight_of_abs_le ht, sub_self, zero_smul]
    · rw [hΦt t _ (hout ht), smul_zero]
  · simp only [Function.iterate_zero, id_eq, Function.iterate_one]
    rw [orderHessian_embed, orderForms_embed, hΦv, ← map_add,
      ← formField_velocity_eq hF (hG q) hA hs (hd s) (hC.1 s)]
  · erw [formField_velocity_sub_drift hF hs (hd t) (hC.1 t) _ ?_,
      ← frameFields_formField (F t) (hA t)]
    · exact functionEnd_frameHessian_add_bracket hF t _ _
        (covAdjoint_movingField_eq_zero (hG q) (horth t) (hA t))
    · exact (isConnection_starCurvature (hA t)).add (isConnection_matForm_cofactor e (F t)
        (hG q t _ (by rw [inv_transition]; exact isConnection_matForm (F t) e (hA t))))

omit [ConnectedSpace M] in
/-- **The row of the early end at a critical point in the slice.** -/
theorem earlyRow_eq_zero {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {Φ : Completion (PairFields e)} (r : ℝ) {u₀ u v : PairFields e}
    (hΛ : Λ ((trivialScale e).embed 3 u₀) ((trivialScale e).embed 3 u) =
      (trivialScale e).embed 3 (bracketMap u₀ u - formPart (bracketMap u₀ u)))
    (hΦ : Φ = (trivialScale e).embed 3 v) (hu : formPart u = u) (hv : formPart v = v)
    (heq : formPart (extendedHessianEnd isConnection_trivial u) + v = 0)
    (hslice : functionEnd (extendedHessianEnd isConnection_trivial u + bracketMap u₀ u) =
      functionEnd (extendedHessianEnd isConnection_trivial u₀ + bracketMap u₀ u₀)) :
    (trivialScale e).embed 3 u + (trivialScale e).inclusion
      ((((trivialScale e).shiftConst + 2 * r) • (trivialScale e).embed 3 u -
          (2 * r) • orderForms e (n := 3) (by norm_num) ((trivialScale e).embed 3 u) +
          Λ ((trivialScale e).embed 3 u₀) ((trivialScale e).embed 3 u)) +
        (orderForms e (n := 3) (by norm_num) Φ - (trivialScale e).embed 3
          (functionEnd (extendedHessianEnd isConnection_trivial u₀ + bracketMap u₀ u₀)))) = 0 := by
  set hS := trivialScale e
  rw [hΛ, hΦ, ← hslice, orderForms_embed, orderForms_embed, hu, hv]
  simp only [map_add, map_sub, map_smul, hS.inclusion_embed 2]
  rw [hS.embed_succ_eq 2 u]
  have h := congrArg (hS.embed 2) heq
  simp only [map_add, map_zero] at h
  refine Eq.trans ?_ h
  simp only [functionEnd, LinearMap.sub_apply, Module.End.one_apply, map_sub]
  module

omit [ConnectedSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The row of the early end where nothing moves, at a critical point in the slice. -/
theorem earlyRow_of_critical {P : PerturbationFamily e} {π : P.Element}
    (hFe : ∀ t, t ≤ -R → F t = e) (hGe : ∀ t, t < -R → G q t = P.gradient π)
    {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΛ : ∀ v w, Λ ((trivialScale e).embed 3 v) ((trivialScale e).embed 3 w) =
      (trivialScale e).embed 3 (mulField _
        (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 (-(R + 1)))
        (bracketMap v w - formPart (bracketMap v w))))
    {Φ : Completion (PairFields e)} (hα' : α' ∈ criticalSet P π)
    (hΦ : Φ = (trivialScale e).embed 3
      (movingTerm e F hF (hG q) (-(R + 1)) (formField e α' hα'.1)))
    {α : Form M} (hα : IsConnection α) (hslice : covAdjoint e α (α' - α) = 0) (r : ℝ) :
    (trivialScale e).embed 3 (formField e α' hα'.1) + (trivialScale e).inclusion
      ((((trivialScale e).shiftConst + 2 * r) • (trivialScale e).embed 3 (formField e α' hα'.1) -
          (2 * r) • orderForms e (n := 3) (by norm_num)
            ((trivialScale e).embed 3 (formField e α' hα'.1)) +
          Λ ((trivialScale e).embed 3 (formField e α hα))
            ((trivialScale e).embed 3 (formField e α' hα'.1))) +
        (orderForms e (n := 3) (by norm_num) Φ - (trivialScale e).embed 3
          (functionEnd (extendedHessianEnd isConnection_trivial (formField e α hα) +
            bracketMap (formField e α hα) (formField e α hα))))) = 0 := by
  have ht : -(R + 1) < -R := by linarith
  have heq := movingEquation_critical hF (hG q) hFe hGe ht hα'
  refine earlyRow_eq_zero r (by rw [hΛ, mulField_inverseRoot_self hF (hFe _ ht.le)]) hΦ
    (formPart_formField _) ?_ heq (functionEnd_slice hα hα'.1 hslice)
  rw [eq_neg_of_add_eq_zero_right heq, map_neg, formPart_formPart]

namespace MovingVelocityModel

variable {hF}

omit [ConnectedSpace M] in
/-- At a point which reads a solution the row of paths vanishes. -/
theorem Reads.map_fst_eq_zero {m : MovingVelocityModel e F hF G hG hα r R}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    (horth : ∀ t B, IsConnection B → IsGaugeOrthogonal e B (starCurvature e B + G q t B))
    {A : ℝ → Form M} {β : Form M} (h : IsPathSolution e F (G q) α' β A) (hα' : IsConnection α')
    (hβ' : IsConnection β') {w : Completion (PairFields e) × velocityPairs e F m.primitive}
    (hC : IsEndPath e α' β' (densityComponents e F A))
    (hw : m.Reads (densityComponents e F A) hC.1 w) (t : ℝ) : (m.map (q, w)).1 t = 0 :=
  (m.map_fst q w.1 w.2 t).trans (sub_eq_zero.2 ((hw.rhs_eq hC hα' hβ' t).trans
    ((congrArg₂ (fun a b => movingForcing e F r R m.field m.gauge m.drift m.highDrift
        (t, (q, (a, b)))) (hw t) (hw.velocity_eq hC hα' hβ' t)).trans
      (pathRow_of_solution hF m.isTimeMap_field.contDiff m.field_embed m.fderiv_field_time
        m.gauge_embed m.drift_embed m.highDrift_embed hl hr horth h.2.2.1 hC hα' hβ' h.1
        h.2.1 t)).symm))

omit [ConnectedSpace M] in
/-- At a point which reads a solution from a critical point in the slice the row of the early end
vanishes. -/
theorem Reads.map_snd_eq_zero {P : PerturbationFamily e} {π : P.Element}
    {m : MovingVelocityModel e F hF G hG hα r R} (hFe : ∀ t, t ≤ -R → F t = e)
    (hGe : ∀ t, t < -R → G q t = P.gradient π) (hα' : α' ∈ criticalSet P π)
    (hβ' : IsConnection β') (hslice : covAdjoint e α (α' - α) = 0) {C : ℝ → Form M}
    {w : Completion (PairFields e) × velocityPairs e F m.primitive}
    (hC : IsEndPath e α' β' C) (hw : m.Reads C hC.1 w) : (m.map (q, w)).2 = 0 := by
  refine (m.map_snd q w.1 w.2).trans ?_
  rw [hw.fst_eq hC hα'.1 hβ']
  exact earlyRow_of_critical hF hFe hGe (m.highGauge_embed _) hα'
    (m.highField_embed _ q _) hα hslice r

omit [ConnectedSpace M] in
/-- **A point which reads a solution from a critical point in the slice is a zero of the map.** -/
theorem Reads.map_eq_zero {P : PerturbationFamily e} {π : P.Element}
    {m : MovingVelocityModel e F hF G hG hα r R} (hFe : ∀ t, t ≤ -R → F t = e)
    (hr : ∀ t, R ≤ t → F t = F R) (hGe : ∀ t, t < -R → G q t = P.gradient π)
    (horth : ∀ t B, IsConnection B → IsGaugeOrthogonal e B (starCurvature e B + G q t B))
    {A : ℝ → Form M} {β : Form M} (h : IsPathSolution e F (G q) α' β A) (hα' : α' ∈ criticalSet P π)
    (hβ' : IsConnection β') (hslice : covAdjoint e α (α' - α) = 0)
    {w : Completion (PairFields e) × velocityPairs e F m.primitive}
    (hC : IsEndPath e α' β' (densityComponents e F A))
    (hw : m.Reads (densityComponents e F A) hC.1 w) : m.map (q, w) = 0 :=
  Prod.ext (BoundedContinuousFunction.ext fun t =>
      hw.map_fst_eq_zero (fun t ht => (hFe t ht).trans (hFe _ le_rfl).symm) hr horth h hα'.1 hβ'
        hC t)
    (hw.map_snd_eq_zero hFe hGe hα' hβ' hslice hC)

end MovingVelocityModel

end FarTopology.InstantonClosed

end
