/-
The forms along solutions of time dependent data.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSliceFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceDynamics

/-!
# The forms along solutions of time dependent data

Along a solution of time dependent data the gauge action of the moving frame moves by the
linearised field.  The difference of two solutions moves by that field and a part of second order,
and the curvature and gradient term of each is orthogonal to its orbit for the moving metric,
whose density multiplies the fields of the first frame.

## Main definitions

* `FarTopology.InstantonClosed.IsSliceData`: the data used.
* `FarTopology.InstantonClosed.moverField`: the curvature and gradient term, as a field.
* `FarTopology.InstantonClosed.density`: the density of the moving volume.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_frameGauge`: the gauge action along a solution.
* `FarTopology.InstantonClosed.hasDerivAt_diffField_path`: the difference of two solutions.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A path of fields with components smooth in time and point is differentiable in square mean,
by the derivatives of the components. -/
theorem hasDerivAt_fields_of_components [T2Space M] {u u' : ℝ → PairFields e} {t : ℝ}
    (hd : ∀ s x, HasDerivAt (fun r => u r x) (u' s x) s)
    (hc : Continuous fun p : ℝ × M => u' p.1 p.2) : HasDerivAt u (u' t) t := by
  set g : ℝ → C(M, imaginaryValues) := fun s => ⟨fun x => u' s x, (u' s).contMDiff.continuous⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ hc
  set μ₀ := meanNorm e.toFun (fun _ : M => (1 : ℝ))
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  set ε₀ := ε / (|μ₀| + 1)
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := t)) ε₀ hε₀
  filter_upwards [Metric.ball_mem_nhds t hη] with s hs
  rw [FrameFields.norm_eq, Real.norm_eq_abs]
  refine (meanNorm_le_mul e.isFrame (g := fun _ : M => (1 : ℝ)) continuous_const
    (C := ε₀ * |s - t|) (by positivity) fun x => ?_).trans ?_
  · rw [norm_one, mul_one, FrameFields.coe_sub, FrameFields.coe_sub, FrameFields.coe_smul,
      Pi.sub_apply, Pi.sub_apply, Pi.smul_apply]
    have h := (convex_ball t η).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => u r x - r • u' t x) (f' := fun r => u' r x - u' t x) (C := ε₀)
      (fun r _ => ((hd r x).sub (by simpa using (hasDerivAt_id r).smul_const (u' t x))
        ).hasDerivWithinAt)
      (fun r hr => by
        rw [← dist_eq_norm]
        exact (ContinuousMap.dist_apply_le_dist (f := g r) (g := g t) x).trans (hb hr).le)
      (Metric.mem_ball_self hη) hs
    rw [sub_smul]
    rw [Real.norm_eq_abs] at h
    convert h using 2
    abel
  · calc ε₀ * |s - t| * μ₀ ≤ ε₀ * |s - t| * (|μ₀| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self μ₀]) (by positivity)
      _ = ε * |s - t| := by simp only [ε₀]; field_simp

/-- A path of form fields with components smooth in time and point is differentiable. -/
theorem hasDerivAt_formFields [T2Space M] {u u' : ℝ → formFields e} {t : ℝ}
    (hd : ∀ s a x, HasDerivAt (fun r => (toPair (u r).1).2 a x) ((toPair (u' s).1).2 a x) s)
    (hc : ∀ a, Continuous fun p : ℝ × M => (toPair (u' p.1).1).2 a p.2) :
    HasDerivAt u (u' t) t := by
  refine hasDerivAt_of_isometry (formFields e).subtypeₗᵢ
    (hasDerivAt_fields_of_components (u := fun r => (u r).1) (u' := fun r => (u' r).1)
      (fun s x => ?_) ?_)
  · have h : HasDerivAt (fun r => ((u r).1 x).1) ((u' s).1 x).1 s := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℍ[ℝ])).symm.hasFDerivAt
        |>.comp_hasDerivAt s (f := fun r k => ((u r).1 x).1 k)
        (hasDerivAt_pi.2 fun k => ?_) |>.congr_deriv rfl |>.congr_of_eventuallyEq
          (.of_forall fun r => rfl)
      refine Fin.cases ?_ (fun a => hd s a x) k
      exact (hasDerivAt_const s (0 : ℍ[ℝ])).congr_deriv
        (congrFun (mem_formFields.1 (u' s).2) x).symm |>.congr_of_eventuallyEq
          (.of_forall fun r => congrFun (mem_formFields.1 (u r).2) x)
    exact hasDerivAt_of_isometry (imaginaryValues).subtypeₗᵢ h
  · refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => ?_) |>.congr fun p => rfl)
    refine Fin.cases ?_ (fun a => hc a) k
    exact (continuous_const (y := (0 : ℍ[ℝ]))).congr fun p =>
      (congrFun (mem_formFields.1 (u' p.1).2) p.2).symm

variable {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}

variable (e F G) in
/-- Time dependent data as they enter uniqueness near a solution: smooth frames, gradients with a
chain rule and a linear continuous slope, covariant and orthogonal with the curvature to the
orbits, and a remainder of second order in square mean of constant `K`. -/
structure IsSliceData (K : ℝ) : Prop where
  /-- The frames are smooth. -/
  smooth : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b
  /-- The slope is linear. -/
  slope : HasLinearSlope e F G
  /-- The chain rule. -/
  chainRule : HasChainRule e F G
  /-- The gradients are covariant. -/
  covariant : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
    G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x
  /-- The gradients are smooth imaginary forms. -/
  isConnection : ∀ t B, IsConnection B → IsConnection (G t B)
  /-- The gradient with the curvature is orthogonal to the orbits. -/
  orth : ∀ t B, IsConnection B → IsGaugeOrthogonal e B (starCurvature e B + G t B)
  /-- The slope along smooth paths is continuous. -/
  continuous_slope : ∀ Z b : ℝ → Form M, IsSmoothPath Z → (∀ t, IsConnection (Z t)) →
    IsSmoothPath b → (∀ t, IsConnection (b t)) →
      ∀ i, Continuous fun p : ℝ × M => pathSlope e F G p.1 (Z p.1) (b p.1) i p.2
  /-- The remainder is of second order. -/
  remainder : ∀ t (A b : Form M) (_ : IsConnection A) (hb : IsConnection b) (R : ℝ), 0 < R →
    (∀ a x, ‖b a x‖ ≤ R) → ∀ hN : IsConnection (pathRemainder e F G t A (0, b)).2,
      ‖toFormFields e _ hN‖ ≤ K * R * ‖toFormFields e b hb‖

section Terms

variable (e F G) in
/-- The curvature and gradient term of time dependent data at a connection. -/
def moverForm (t : ℝ) (A : Form M) : Form M :=
  starCurvature (F t) A + pathGradient e F G t A

variable {K : ℝ} (hD : IsSliceData e F G K)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The gradient through the first frame. -/
theorem pathGradient_eq (t : ℝ) (A : Form M) :
    pathGradient e F G t A =
      matForm (cofactorField e (F t)) (G t (matForm ((F t).transition e) A)) := by
  rw [pathGradient, inv_transition e (F t)]
  rfl

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The term through the first frame. -/
theorem moverForm_eq (t : ℝ) {A : Form M} (hA : IsConnection A) :
    moverForm e F G t A = matForm (cofactorField e (F t))
      (starCurvature e (matForm ((F t).transition e) A) +
        G t (matForm ((F t).transition e) A)) := by
  have h := starCurvature_matForm_transition e (F t) (isConnection_matForm (F t) e hA)
  rw [matForm_transition_symm] at h
  rw [matForm_add, ← pathGradient_eq, moverForm, h]
  rfl

include hD

/-- The term is smooth and imaginary. -/
theorem isConnection_moverForm (t : ℝ) {A : Form M} (hA : IsConnection A) :
    IsConnection (moverForm e F G t A) := by
  rw [moverForm, pathGradient_eq]
  exact (isConnection_starCurvature hA).add (isConnection_matForm_cofactor e _
    (hD.isConnection t _ (isConnection_matForm (F t) e hA)))

/-- The curvature and gradient term as a field. -/
def moverField (t : ℝ) {A : Form M} (hA : IsConnection A) : formFields e :=
  toFormFields e _ (isConnection_moverForm hD t hA)

/-- The density of the moving volume for the first. -/
def density (t : ℝ) : C^∞⟮𝓡 3, M; ℝ⟯ :=
  ⟨fun x => ((e.transition (F t) x).det)⁻¹,
    (contMDiff_slice (contMDiff_det_transition hD.smooth) t).inv₀ fun x =>
      (det_transition_pos e (F t) x).ne'⟩

/-- The velocity of the frames applied to a form field. -/
def frameVelocityField (t : ℝ) (u : formFields e) : formFields e :=
  toFormFields e (matForm (pathVelocity e F t) (toPair u.1).2)
    (isConnection_matForm_of_smooth (contMDiff_pathVelocity_slice hD.smooth t)
      (isSmoothPair_toPair u.1).2.2)

/-- **The term is orthogonal to the orbits** for the moving metric. -/
theorem inner_moverField_densityGauge (t : ℝ) {A : Form M} (hA : IsConnection A)
    (ψ : functionFields e) :
    ⟪moverField hD t hA, scaleForms e (density hD t) (frameGauge (F t) hA ψ)⟫ = 0 := by
  have hB := isConnection_matForm (F t) e hA
  have h := (hD.orth t _ hB).matForm_cofactor e (F t) (toPair ψ.1).1 (isSmoothPair_toPair ψ.1).1
    (isSmoothPair_toPair ψ.1).2.1
  rw [← moverForm_eq t hA, matForm_transition_symm, l2Inner,
    Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame (F t).isFrame] at h
  rw [Submodule.coe_inner, coe_scaleForms]
  refine Eq.trans ?_ h
  rw [inner_eq_integral_pairInner]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [toPair_scaleFields, toPair_frameGauge, moverField, toPair_toFormFields]
  simp [pairInner, density, Finset.mul_sum, mem_formFields.1 (frameGauge (F t) hA ψ).2,
    Manifold.frameRatio, ← transition_eq_frameMatrix, abs_of_pos (det_transition_pos e (F t) x),
    real_inner_smul_right]

end Terms

section Bracket

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The form of the bracket of a form with a function. -/
theorem toPair_bracketMap_function (v : formFields e) (ψ : functionFields e) :
    toPair (formProj (bracketMap v.1 ψ.1) : PairFields e) =
      (0, fun a x => ⁅(toPair v.1).2 a x, (toPair ψ.1).1 x⁆) := by
  have hψ : ∀ (a : Fin 3) (x : M), (ψ.1 x).1 a.succ = 0 := fun a x =>
    congrFun (congrFun (mem_functionFields.1 ψ.2) a) x
  rw [toPair_formProj]
  refine Prod.ext rfl (funext fun a => funext fun x => ?_)
  show (bracketMap v.1 ψ.1 x).1 a.succ = _
  simp [bracketValue, hψ, Ring.lie_def]
  rfl

/-- The bracket of a form bounded pointwise with a function is bounded in square mean. -/
theorem norm_bracket_function_le {v : formFields e} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a x, ‖(toPair v.1).2 a x‖ ≤ R) (ψ : functionFields e) :
    ‖formProj (bracketMap v.1 ψ.1)‖ ≤ 2 * ‖hessianBracket‖ * R * ‖ψ‖ :=
  (norm_formProj_le _).trans ((norm_bracketMap_le (mul_nonneg zero_le_two hR)
    (fun x => norm_apply_le _ x hR
      ⟨by rw [mem_formFields.1 v.2]; simpa using hR, fun a => h a x⟩) _).trans_eq (by
        rw [← Submodule.coe_norm]; ring))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The gauge actions of two connections differ by the bracket with the difference. -/
theorem frameGauge_diffField (f : OrientedFrame o) {A A' : Form M} (hA : IsConnection A)
    (hA' : IsConnection A') (ψ : functionFields e) :
    frameGauge f hA' ψ = frameGauge f hA ψ + formProj (bracketMap (diffField e hA hA').1 ψ.1) := by
  refine formFields_ext ?_
  rw [toPair_frameGauge, Submodule.coe_add, map_add, Prod.snd_add, toPair_frameGauge,
    toPair_bracketMap_function, toPair_diffField]
  funext a x
  simp [covDeriv, Ring.lie_def, sub_mul, mul_sub]
  abel

end Bracket

section Solutions

variable [T2Space M] {K : ℝ} (hD : IsSliceData e F G K) {α β γ : Form M} {Z B : ℝ → Form M}

include hD

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] hD in
/-- The velocity of a solution. -/
theorem formVelocity_eq (hZ : IsPathSolution e F G α β Z) (t : ℝ) :
    formVelocity Z t = matForm (pathVelocity e F t) (Z t) + moverForm e F G t (Z t) :=
  funext fun a => funext fun x => (hZ.2.2.1 t a x).trans (by
    simp only [pathField, moverForm, Pi.add_apply]; abel)

omit [T2Space M] in
/-- The curvature and gradient term along a solution is continuous. -/
theorem continuous_moverForm (hZ : IsPathSolution e F G α β Z) (a : Fin 3) :
    Continuous fun p : ℝ × M => moverForm e F G p.1 (Z p.1) a p.2 := by
  have hV : ∀ i j, IsSmoothFamily fun t x => pathVelocity e F t x i j := fun i j => by
    simp only [pathVelocity, Matrix.mul_apply, Matrix.of_apply]
    simp only [fun t : ℝ => congrFun (inv_transition e (F t))]
    exact contMDiff_finsetSum fun c _ => (contMDiff_timeDeriv (hD.smooth i c)).mul
      (contMDiff_transition_path_inv hD.smooth c j)
  refine ((((isSmoothPath_formVelocity hZ.2.1) a).continuous).sub
    ((isSmoothPath_matForm hV hZ.2.1) a).continuous).congr fun p => ?_
  simp only [Pi.sub_apply, formVelocity_eq hZ, Pi.add_apply, add_sub_cancel_left]

omit [T2Space M] in
/-- The gauge action of a solution with a fixed function is smooth in time and point. -/
theorem isSmoothPath_frameGauge (hZ : IsPathSolution e F G α β Z) (ψ : functionFields e) :
    IsSmoothPath fun t => (toPair (frameGauge (F t) (hZ.1 t) ψ : PairFields e)).2 := by
  have h : IsSmoothFamily fun (_ : ℝ) x => (toPair ψ.1).1 x :=
    (isSmoothPair_toPair ψ.1).1.comp contMDiff_snd
  have := (pathPureGauge_mem_smoothPaths hD.smooth hZ.2.1 hZ.1 h
    fun _ x => (isSmoothPair_toPair ψ.1).2.1 x).1.2
  simp only [toPair_frameGauge]
  exact this

omit [T2Space M] in
/-- The linearised field of an orbit direction is the velocity of the frames and the bracket with
the curvature and gradient term. -/
theorem movingHessian_frameGauge (t : ℝ) {A : Form M} (hA : IsConnection A)
    (ψ : functionFields e) :
    movingHessian hD.smooth hD.slope t hA (frameGauge (F t) hA ψ) =
      frameVelocityField hD t (frameGauge (F t) hA ψ) +
        formProj (bracketMap (moverField hD t hA).1 ψ.1) := by
  refine formFields_ext ?_
  rw [toPair_movingHessian, Submodule.coe_add, map_add, Prod.snd_add, toPair_bracketMap_function,
    frameVelocityField, toPair_toFormFields, moverField, toPair_toFormFields, toPair_frameGauge]
  funext a x
  have h := starCovCurl_add_deriv_pathGradient hD.chainRule hD.covariant (t := t) hA
    (isSmoothPair_toPair ψ.1).1 (isSmoothPair_toPair ψ.1).2.1 a x
  simp only [Pi.add_apply, pathSlope, moverForm] at h ⊢
  rw [h, add_comm]

omit [T2Space M] in
/-- The components of the gauge action along a solution move by those of the linearised field. -/
theorem formVelocity_frameGauge (hZ : IsPathSolution e F G α β Z) (ψ : functionFields e) (s : ℝ)
    (a : Fin 3) (x : M) :
    formVelocity (fun r => (toPair (frameGauge (F r) (hZ.1 r) ψ : PairFields e)).2) s a x =
      (toPair (movingHessian hD.smooth hD.slope s (hZ.1 s)
        (frameGauge (F s) (hZ.1 s) ψ) : PairFields e)).2 a x := by
  have h := congrFun (congrFun (congrArg Prod.snd (pathLinearization_pureGauge hD.smooth
    hD.chainRule hD.covariant hZ (ξ := fun _ : ℝ => (toPair ψ.1).1)
    ((isSmoothPair_toPair ψ.1).1.comp contMDiff_snd)
    (fun _ x => (isSmoothPair_toPair ψ.1).2.1 x) s)) a) x
  rw [toPair_movingHessian, toPair_frameGauge]
  simp only [toPair_frameGauge]
  simp only [pathLinearization, timeDeriv, pathOperatorAt, extendedHessian, Prod.snd_sub,
    Prod.snd_add, Pi.sub_apply, Pi.add_apply, deriv_const, Pi.zero_apply, sub_eq_zero] at h
  have hz : covDeriv (F s) (Z s) (fun _ : M => (0 : ℍ[ℝ])) a x = 0 := by
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const, Ring.lie_def]
    exact add_zero 0
  refine h.trans ?_
  rw [hz]
  simp only [Pi.add_apply, pathSlope, zero_add]
  abel

/-- **The gauge action along a solution** moves by the linearised field. -/
theorem hasDerivAt_frameGauge (hZ : IsPathSolution e F G α β Z) (ψ : functionFields e) (t : ℝ) :
    HasDerivAt (fun s => frameGauge (e := e) (F s) (hZ.1 s) ψ)
      (movingHessian hD.smooth hD.slope t (hZ.1 t) (frameGauge (F t) (hZ.1 t) ψ)) t := by
  have hs := isSmoothPath_frameGauge hD hZ ψ
  have hd := formVelocity_frameGauge hD hZ ψ
  refine hasDerivAt_formFields (u' := fun s => movingHessian hD.smooth hD.slope s (hZ.1 s)
    (frameGauge (F s) (hZ.1 s) ψ)) (fun s a x => ?_) fun a => ?_
  · exact (hasDerivAt_formVelocity hs s a x).congr_deriv (hd s a x)
  · exact ((isSmoothPath_formVelocity hs) a).continuous.congr fun p => hd p.1 a p.2

omit [T2Space M] in
/-- The part of second order of the difference of two solutions. -/
theorem isConnection_pathRemainder (t : ℝ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) : IsConnection (pathRemainder e F G t A (0, b)).2 := by
  have hsub : ∀ {y z : Form M}, IsConnection y → IsConnection z → IsConnection (y - z) :=
    fun hy hz => by simpa [sub_eq_add_neg] using hy.add (hz.smul (-1))
  have hgc : ∀ {C : Form M}, IsConnection C → IsConnection (pathGradient e F G t C) := fun hC => by
    rw [pathGradient_eq]
    exact isConnection_matForm_cofactor e _ (hD.isConnection t _ (isConnection_matForm (F t) e hC))
  have hq : IsConnection fun a x => ⁅b (a + 1) x, b (a + 2) x⁆ := fun a =>
    ⟨(contDiff_mul.comp_contMDiff ((hb (a + 1)).1.prodMk_space (hb (a + 2)).1)).sub
      (contDiff_mul.comp_contMDiff ((hb (a + 2)).1.prodMk_space (hb (a + 1)).1)),
      fun x => by simp [Ring.lie_def, (hb (a + 1)).2 x, (hb (a + 2)).2 x]; ring⟩
  have h := hq.add (hsub (hsub (hgc (hA.add hb)) (hgc hA)) (hD.slope.isConnection t A b hA hb))
  convert h using 1
  funext a x
  simp [pathRemainder, pathSlope, Ring.lie_def]

/-- The part of second order, as a field. -/
def remainderField (t : ℝ) {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') :
    formFields e :=
  toFormFields e _ (isConnection_pathRemainder hD t hA
    (by simpa [sub_eq_add_neg] using hA'.add (hA.smul (-1)) : IsConnection (A' - A)))

omit [T2Space M] in
/-- The linearised field and the part of second order give the difference of the velocities. -/
theorem movingHessian_add_remainderField (t : ℝ) {A A' : Form M} (hA : IsConnection A)
    (hA' : IsConnection A') :
    (toPair (movingHessian hD.smooth hD.slope t hA (diffField e hA hA') +
      remainderField hD t hA hA' : PairFields e)).2 =
      matForm (pathVelocity e F t) (A' - A) + (moverForm e F G t A' - moverForm e F G t A) := by
  have hb : IsConnection (A' - A) := by simpa [sub_eq_add_neg] using hA'.add (hA.smul (-1))
  rw [map_add, Prod.snd_add, toPair_movingHessian, toPair_diffField, remainderField,
    toPair_toFormFields]
  funext a x
  have hu : IsSmoothPair ((0 : M → ℍ[ℝ]), A' - A) := ⟨contMDiff_const, fun _ => by simp, hb⟩
  have h := pathField_add_covDeriv (e := e) (F := F) (G := G) (t := t) hA hu a x
  simp only [add_sub_cancel] at h
  have hz : ∀ C : Form M, covDeriv (F t) C (0 : M → ℍ[ℝ]) a x = 0 := fun C => by
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero 0
  simp only [pathField, pathOperatorAt, extendedHessian, hz, Prod.snd_add, Pi.add_apply,
    zero_add, add_zero] at h
  simp only [Pi.add_apply, Pi.sub_apply, pathSlope, moverForm, matForm, smul_sub,
    Finset.sum_sub_distrib] at h ⊢
  linear_combination (norm := abel) -h

/-- **The difference of solutions of two data with the same frames** moves by the linearised field
of the first, the part of second order and the difference of the data at the second solution. -/
theorem hasDerivAt_diffField_pair {G' : ℝ → Form M → Form M} {K' : ℝ}
    (hD' : IsSliceData e F G' K') (hZ : IsPathSolution e F G α β Z)
    (hB : IsPathSolution e F G' α γ B) (t : ℝ) :
    HasDerivAt (fun s => diffField e (hZ.1 s) (hB.1 s))
      (movingHessian hD.smooth hD.slope t (hZ.1 t) (diffField e (hZ.1 t) (hB.1 t)) +
        (remainderField hD t (hZ.1 t) (hB.1 t) +
          (moverField hD' t (hB.1 t) - moverField hD t (hB.1 t)))) t := by
  have hd : ∀ s a x, (toPair (movingHessian hD.smooth hD.slope s (hZ.1 s)
      (diffField e (hZ.1 s) (hB.1 s)) + (remainderField hD s (hZ.1 s) (hB.1 s) +
        (moverField hD' s (hB.1 s) - moverField hD s (hB.1 s))) : PairFields e)).2
        a x = formVelocity B s a x - formVelocity Z s a x := fun s a x => by
    rw [← add_assoc, map_add, Prod.snd_add, map_sub, Prod.snd_sub,
      movingHessian_add_remainderField hD, formVelocity_eq hZ, formVelocity_eq hB]
    simp only [moverField, toPair_toFormFields, Pi.add_apply, Pi.sub_apply, matForm, smul_sub,
      Finset.sum_sub_distrib]
    abel
  refine hasDerivAt_formFields (u' := fun s => movingHessian hD.smooth hD.slope s (hZ.1 s)
    (diffField e (hZ.1 s) (hB.1 s)) + (remainderField hD s (hZ.1 s) (hB.1 s) +
      (moverField hD' s (hB.1 s) - moverField hD s (hB.1 s)))) (fun s a x => ?_)
    fun a => ?_
  · simp only [toPair_diffField, Pi.sub_apply]
    exact ((hasDerivAt_formVelocity hB.2.1 s a x).fun_sub
      (hasDerivAt_formVelocity hZ.2.1 s a x)).congr_deriv (hd s a x).symm
  · exact (((isSmoothPath_formVelocity hB.2.1) a).continuous.sub
      ((isSmoothPath_formVelocity hZ.2.1) a).continuous).congr fun p => (hd p.1 a p.2).symm

/-- **The difference of two solutions** moves by the linearised field and the part of second
order. -/
theorem hasDerivAt_diffField_path (hZ : IsPathSolution e F G α β Z)
    (hB : IsPathSolution e F G α γ B) (t : ℝ) :
    HasDerivAt (fun s => diffField e (hZ.1 s) (hB.1 s))
      (movingHessian hD.smooth hD.slope t (hZ.1 t) (diffField e (hZ.1 t) (hB.1 t)) +
        remainderField hD t (hZ.1 t) (hB.1 t)) t :=
  (hasDerivAt_diffField_pair hD hD hZ hB t).congr_deriv (by rw [sub_self, add_zero])

omit [T2Space M] in
/-- The part of second order with the difference of the data at the second solution is continuous
in time. -/
theorem continuous_remainderField_pair {G' : ℝ → Form M → Form M} {K' : ℝ}
    (hD' : IsSliceData e F G' K') (hZ : IsPathSolution e F G α β Z)
    (hB : IsPathSolution e F G' α γ B) :
    Continuous fun t => remainderField hD t (hZ.1 t) (hB.1 t) +
      (moverField hD' t (hB.1 t) - moverField hD t (hB.1 t)) := by
  refine continuous_induced_rng.2 (continuous_fields ?_ fun a => ?_)
  · exact (continuous_const (y := (0 : ℍ[ℝ]))).congr fun p =>
      (congrFun (mem_formFields.1 (remainderField hD p.1 (hZ.1 p.1) (hB.1 p.1) +
        (moverField hD' p.1 (hB.1 p.1) - moverField hD p.1 (hB.1 p.1))).2) p.2).symm
  have hsl := hD.continuous_slope Z (fun t => B t - Z t) hZ.2.1 hZ.1
    (fun i => (hB.2.1 i).sub (hZ.2.1 i))
    (fun t => by simpa [sub_eq_add_neg] using (hB.1 t).add ((hZ.1 t).smul (-1))) a
  have hcur : ∀ {G₁ : ℝ → Form M → Form M} {A : ℝ → Form M} {γ' : Form M},
      IsPathSolution e F G₁ α γ' A →
      Continuous fun p : ℝ × M => starCurvature (F p.1) (A p.1) a p.2 := fun {G₁ A γ'} hA => by
    have hU : IsSmoothPath fun t => matForm ((F t).transition e) (A t) :=
      isSmoothPath_matForm (contMDiff_transition_path_inv hD.smooth) hA.2.1
    have hC := isSmoothPath_matForm (T := fun t => cofactorField e (F t))
      (contMDiff_cofactorField_family e hD.smooth)
      (isSmoothPath_starCurvature (e := e) hU)
    refine (hC a).continuous.congr fun p => ?_
    have h := starCurvature_matForm_transition e (F p.1) (isConnection_matForm (F p.1) e (hA.1 p.1))
    rw [matForm_transition_symm] at h
    rw [h]
    rfl
  have hgr : ∀ {G₁ : ℝ → Form M → Form M} {K₁ : ℝ} {A : ℝ → Form M} {γ' : Form M},
      IsSliceData e F G₁ K₁ → IsPathSolution e F G₁ α γ' A →
      Continuous fun p : ℝ × M => pathGradient e F G₁ p.1 (A p.1) a p.2 :=
    fun {G₁ K₁ A γ'} hD₁ hA =>
      ((continuous_moverForm hD₁ hA a).sub (hcur hA)).congr fun p => by simp [moverForm]
  have hq : ∀ i j, Continuous fun p : ℝ × M =>
      (B p.1 i p.2 - Z p.1 i p.2) * (B p.1 j p.2 - Z p.1 j p.2) := fun i j =>
    ((hB.2.1 i).continuous.sub (hZ.2.1 i).continuous).mul
      ((hB.2.1 j).continuous.sub (hZ.2.1 j).continuous)
  refine ((((hq (a + 1) (a + 2)).sub (hq (a + 2) (a + 1)))).add
    (((hgr hD' hB).sub (hgr hD hZ)).sub hsl)).congr fun p => ?_
  simp [remainderField, moverField, moverForm, pathRemainder, pathSlope, Ring.lie_def]
  abel

omit [T2Space M] in
/-- The part of second order is continuous in time. -/
theorem continuous_remainderField (hZ : IsPathSolution e F G α β Z)
    (hB : IsPathSolution e F G α γ B) :
    Continuous fun t => remainderField hD t (hZ.1 t) (hB.1 t) := by
  simpa using continuous_remainderField_pair hD hD hZ hB

end Solutions

end FarTopology.InstantonClosed

end
