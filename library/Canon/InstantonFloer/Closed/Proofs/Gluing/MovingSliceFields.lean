/-
The linearised field of time dependent data on the fields of forms of the first frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceFields
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FrameInterior
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.HomotopyGaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathNonlinearMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AnnihilatorUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SquareMeanRemainder
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBochner

/-!
# The linearised field of time dependent data on fields

Along a path of frames the forms are read in the components of the moving frame, as fields of the
first frame.  Where the slope of the gradient is linear, as for interpolating data, the linearised
field at a connection is a linear map of these fields, and for interpolating data the remainder of
the field after it is of second order in square mean, uniformly in time.

## Main definitions

* `FarTopology.InstantonClosed.scaleFields`, `FarTopology.InstantonClosed.scaleForms`,
  `FarTopology.InstantonClosed.scaleFunctions`: multiplication by a smooth function.
* `FarTopology.InstantonClosed.homotopyDeriv`: the derivative of the gradient of interpolating
  data.
* `FarTopology.InstantonClosed.HasLinearSlope`: time dependent data with a linear slope.
* `FarTopology.InstantonClosed.frameGauge`, `FarTopology.InstantonClosed.movingHessian`: the
  gauge action and the linearised field.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_homotopyGradient_zero`: the derivative.
* `FarTopology.InstantonClosed.exists_norm_pathRemainder_le`: the remainder is of second order.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

section Scale

variable (e) in
/-- Multiplication of the fields by a smooth function. -/
def scaleFields (f : C^∞⟮𝓡 3, M; ℝ⟯) : End ℝ (PairFields e) where
  toFun u := FrameFields.mk e.isFrame (fun x => f x • u x) (f.contMDiff.smul u.contMDiff)
  map_add' u v := FrameFields.ext' <| funext fun x => by simp
  map_smul' c u := FrameFields.ext' <| funext fun x => by simp [smul_comm c]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Multiplication is pointwise. -/
@[simp]
theorem scaleFields_apply (f : C^∞⟮𝓡 3, M; ℝ⟯) (u : PairFields e) (x : M) :
    scaleFields e f u x = f x • u x := rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of a multiple. -/
theorem toPair_scaleFields (f : C^∞⟮𝓡 3, M; ℝ⟯) (u : PairFields e) :
    toPair (scaleFields e f u) =
      (fun x => f x • (toPair u).1 x, fun a x => f x • (toPair u).2 a x) := rfl

variable (e) in
/-- Multiplication of the form fields by a smooth function. -/
def scaleForms (f : C^∞⟮𝓡 3, M; ℝ⟯) : formFields e →ₗ[ℝ] formFields e :=
  (scaleFields e f).restrict fun u hu => mem_formFields.2 <| funext fun x => by
    simp [toPair_scaleFields, mem_formFields.1 hu]

variable (e) in
/-- Multiplication of the function fields by a smooth function. -/
def scaleFunctions (f : C^∞⟮𝓡 3, M; ℝ⟯) : functionFields e →ₗ[ℝ] functionFields e :=
  (scaleFields e f).restrict fun u hu => mem_functionFields.2 <| by
    funext a x
    simp [toPair_scaleFields, mem_functionFields.1 hu]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field of a multiple of a form field. -/
@[simp]
theorem coe_scaleForms (f : C^∞⟮𝓡 3, M; ℝ⟯) (u : formFields e) :
    (scaleForms e f u : PairFields e) = scaleFields e f u.1 := rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field of a multiple of a function field. -/
@[simp]
theorem coe_scaleFunctions (f : C^∞⟮𝓡 3, M; ℝ⟯) (u : functionFields e) :
    (scaleFunctions e f u : PairFields e) = scaleFields e f u.1 := rfl

variable [CompactSpace M]

/-- Multiplication is symmetric. -/
theorem inner_scaleFields (f : C^∞⟮𝓡 3, M; ℝ⟯) (u v : PairFields e) :
    ⟪scaleFields e f u, v⟫ = ⟪u, scaleFields e f v⟫ := by
  rw [FrameFields.inner_def, FrameFields.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp [real_inner_smul_left, real_inner_smul_right])

/-- A larger multiplier gives a larger inner product with the field. -/
theorem inner_scaleFields_le (f g : C^∞⟮𝓡 3, M; ℝ⟯) (u : PairFields e)
    (h : ∀ x, f x ≤ g x) : ⟪scaleFields e f u, u⟫ ≤ ⟪scaleFields e g u, u⟫ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ k : C^∞⟮𝓡 3, M; ℝ⟯, Integrable (fun x => ⟪scaleFields e k u x, u x⟫)
      (Manifold.frameVolume e.toFun) := fun k =>
    ((scaleFields e k u).contMDiff.continuous.inner u.contMDiff.continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [FrameFields.inner_def, FrameFields.inner_def]
  refine integral_mono (hint f) (hint g) fun x => ?_
  simp only [scaleFields_apply, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_right (h x) real_inner_self_nonneg

/-- A bounded multiplier is bounded in square mean. -/
theorem norm_scaleFields_le (f : C^∞⟮𝓡 3, M; ℝ⟯) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C)
    (u : PairFields e) : ‖scaleFields e f u‖ ≤ C * ‖u‖ := by
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  refine meanNorm_le_mul e.isFrame u.contMDiff.continuous hC fun x => ?_
  rw [scaleFields_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

end Scale

section Components

variable [CompactSpace M]

/-- The square mean of a form field. -/
theorem norm_sq_toFormFields {b : Form M} (hb : IsConnection b) :
    ‖toFormFields e b hb‖ ^ 2 = l2Inner e b b := by
  rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner]
  exact (inner_formField hb _).trans (congrArg (l2Inner e b)
    (congrArg Prod.snd (toPair_formField (e := e) hb)))

/-- A form pointwise bounded by a multiple of another is so bounded in square mean. -/
theorem norm_toFormFields_le {b c : Form M} (hb : IsConnection b) (hc : IsConnection c) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ a x, ‖b a x‖ ≤ C * ∑ k, ‖c k x‖) :
    ‖toFormFields e b hb‖ ≤ 3 * C * ‖toFormFields e c hc‖ := by
  simp only [Submodule.coe_norm]
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  refine meanNorm_le_mul e.isFrame (toFormFields e c hc).1.contMDiff.continuous (by positivity)
    fun x => ?_
  have hv : ∀ {d : Form M} (hd : IsConnection d),
      ‖(toFormFields e d hd).1 x‖ ^ 2 = ∑ k, ‖d k x‖ ^ 2 := fun {d} hd => by
    have h0 := congrFun (congrArg Prod.fst (toPair_toFormFields (e := e) d hd)) x
    have h1 := congrArg Prod.snd (toPair_toFormFields (e := e) d hd)
    rw [Submodule.coe_norm, ← pairVec_toPair, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [pairVec, Fin.sum_univ_three]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, hv hb, hv hc, Fin.sum_univ_three]
  have hsum : (∑ k, ‖c k x‖) ^ 2 ≤ 3 * ∑ k, ‖c k x‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖c k x‖)
  have hk : ∀ a, ‖b a x‖ ^ 2 ≤ 3 * C ^ 2 * ∑ k, ‖c k x‖ ^ 2 := fun a => by
    have := pow_le_pow_left₀ (norm_nonneg _) (h a x) 2
    nlinarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg C)]
  linarith [hk 0, hk 1, hk 2]

/-- A bounded field of matrices is bounded in square mean. -/
theorem norm_toFormFields_matForm_le {T : M → Matrix (Fin 3) (Fin 3) ℝ} {b : Form M}
    (hTb : IsConnection (matForm T b)) (hb : IsConnection b) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x a k, |T x a k| ≤ C) :
    ‖toFormFields e (matForm T b) hTb‖ ≤ 3 * C * ‖toFormFields e b hb‖ :=
  norm_toFormFields_le hTb hb hC fun a x => by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h x a k) (norm_nonneg _)

end Components

section Path

omit [MeasurableSpace M] [BorelSpace M]

variable {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}

variable (e F G) in
/-- The slope of the gradient of time dependent data at a connection along a form. -/
def pathSlope (t : ℝ) (A b : Form M) : Form M :=
  fun a x => deriv (fun r : ℝ => pathGradient e F G t (A + r • b) a x) 0

variable (e F G) in
/-- The slope of the gradient of time dependent data is a linear map of smooth imaginary forms. -/
structure HasLinearSlope : Prop where
  /-- It gives smooth imaginary forms. -/
  isConnection : ∀ t A b, IsConnection A → IsConnection b → IsConnection (pathSlope e F G t A b)
  /-- It is additive. -/
  add : ∀ t A b c, IsConnection A → IsConnection b → IsConnection c →
    pathSlope e F G t A (b + c) = pathSlope e F G t A b + pathSlope e F G t A c
  /-- It is homogeneous. -/
  smul : ∀ t A b, IsConnection A → IsConnection b → ∀ r : ℝ,
    pathSlope e F G t A (r • b) = r • pathSlope e F G t A b

/-- The gauge action of a connection in a frame `f`, on the fields of `e`. -/
def frameGauge (f : OrientedFrame o) {A : Form M} (hA : IsConnection A) :
    functionFields e →ₗ[ℝ] formFields e :=
  formProj ∘ₗ liftPairMap (extendedHessian f A)
    (fun _ hu => isSmoothPair_extendedHessian f hA hu)
    (fun _ _ hu hv => extendedHessian_add f A hu hv)
    (fun _ r hu => extendedHessian_smul f A hu r) ∘ₗ (functionFields e).subtype

/-- The form of the gauge action is the covariant derivative in the frame `f`. -/
theorem toPair_frameGauge (f : OrientedFrame o) {A : Form M} (hA : IsConnection A)
    (ψ : functionFields e) :
    (toPair (frameGauge f hA ψ : PairFields e)).2 = covDeriv f A (toPair ψ.1).1 := by
  simp only [frameGauge, LinearMap.comp_apply, Submodule.subtype_apply, toPair_formProj,
    toPair_liftPairMap]
  have hψ : (toPair ψ.1).2 = 0 := mem_functionFields.1 ψ.2
  funext a y
  simp only [extendedHessian, starCovCurl, hψ]
  simp [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, Ring.lie_def]
  abel

variable (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)

include hF

/-- The velocity of a path of frames is smooth on a slice. -/
theorem contMDiff_pathVelocity_slice (t : ℝ) (a b : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => pathVelocity e F t x a b := by
  simp only [pathVelocity, Matrix.mul_apply, Matrix.of_apply, congrFun (inv_transition e (F t))]
  exact contMDiff_finsetSum fun c _ =>
    (contMDiff_slice (contMDiff_timeDeriv fun p => hF a c p) t).mul
      (contMDiff_transition (F t) e c b)

/-- The trace of the velocity of a path of frames. -/
def velocityTrace (t : ℝ) : C^∞⟮𝓡 3, M; ℝ⟯ :=
  ⟨fun x => (pathVelocity e F t x).trace, by
    simp only [Matrix.trace, Matrix.diag]
    exact contMDiff_finsetSum fun a _ => contMDiff_pathVelocity_slice hF t a a⟩

variable (hG : HasLinearSlope e F G)

include hG

/-- The linearised field keeps smooth pairs. -/
theorem isSmoothPair_pathOperatorAt (t : ℝ) {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) : IsSmoothPair (pathOperatorAt e F G t A u) := by
  obtain ⟨h0, hre, h1⟩ := isSmoothPair_extendedHessian (e := F t) hA hu
  refine ⟨h0.add ((velocityTrace hF t).contMDiff.smul hu.1), fun x => ?_, ?_⟩
  · simp [pathOperatorAt, hre x, hu.2.1 x]
  · exact h1.add ((hG.isConnection t A u.2 hA hu.2.2).add
      (isConnection_matForm_of_smooth (contMDiff_pathVelocity_slice hF t) hu.2.2))

omit hF in
/-- The linearised field is additive. -/
theorem pathOperatorAt_add (t : ℝ) {A : Form M} (hA : IsConnection A) {u v : Pair M}
    (hu : IsSmoothPair u) (hv : IsSmoothPair v) :
    pathOperatorAt e F G t A (u + v) = pathOperatorAt e F G t A u + pathOperatorAt e F G t A v := by
  have h := hG.add t A u.2 v.2 hA hu.2.2 hv.2.2
  simp only [pathOperatorAt, extendedHessian_add _ A hu hv, Prod.snd_add, Prod.fst_add, matForm_add]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [Prod.fst_add, Pi.add_apply, smul_add]
    abel
  · simp only [Prod.snd_add, Pi.add_apply]
    rw [show deriv (fun s : ℝ => pathGradient e F G t (A + s • (u.2 + v.2)) a x) 0 = _ from
      congrFun (congrFun h a) x]
    simp only [Pi.add_apply, pathSlope]
    abel

omit hF in
/-- The linearised field is homogeneous. -/
theorem pathOperatorAt_smul (t : ℝ) {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) (r : ℝ) :
    pathOperatorAt e F G t A (r • u) = r • pathOperatorAt e F G t A u := by
  have h := hG.smul t A u.2 hA hu.2.2 r
  simp only [pathOperatorAt, extendedHessian_smul _ A hu r, Prod.smul_snd, Prod.smul_fst,
    matForm_smul]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [smul_add, smul_comm r]
  · simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_add]
    rw [show deriv (fun s : ℝ => pathGradient e F G t (A + s • r • u.2) a x) 0 = _ from
      congrFun (congrFun h a) x]
    rfl

/-- The linearised field of time dependent data on forms. -/
def movingHessian (t : ℝ) {A : Form M} (hA : IsConnection A) : formFields e →ₗ[ℝ] formFields e :=
  formProj ∘ₗ liftPairMap (pathOperatorAt e F G t A)
    (fun _ hu => isSmoothPair_pathOperatorAt hF hG t hA hu)
    (fun _ _ hu hv => pathOperatorAt_add hG t hA hu hv)
    (fun _ r hu => pathOperatorAt_smul hG t hA hu r) ∘ₗ (formFields e).subtype

/-- The form of the linearised field. -/
theorem toPair_movingHessian (t : ℝ) {A : Form M} (hA : IsConnection A) (x : formFields e) :
    (toPair (movingHessian hF hG t hA x : PairFields e)).2 =
      starCovCurl (F t) A (toPair x.1).2 + pathSlope e F G t A (toPair x.1).2 +
        matForm (pathVelocity e F t) (toPair x.1).2 := by
  simp only [movingHessian, LinearMap.comp_apply, Submodule.subtype_apply, toPair_formProj,
    toPair_liftPairMap, pathOperatorAt, Prod.snd_add]
  have hx : (toPair x.1).1 = 0 := mem_formFields.1 x.2
  funext a y
  simp only [extendedHessian, covDeriv, hx]
  simp [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, Ring.lie_def, pathSlope]
  abel

end Path

variable [CompactSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [CompactSpace M] in
/-- The gradient of interpolating data in the first frame is smooth and imaginary. -/
theorem isConnection_baseGradient (t : ℝ) {B : Form M} (hB : IsConnection B) :
    IsConnection (H.baseGradient t B) := by
  have h := P'.isConnection_gradient π' (isConnection_matForm e e' hB)
  refine (((P.isConnection_gradient π hB).smul _).add (IsConnection.smul ?_ _)).add
    (P.isConnection_gradient (coeffPath H t) hB)
  exact fun i =>
    ⟨contMDiff_finsetSum fun j _ => (contMDiff_inv_det_transpose e e' i j).smul (h j).1,
    fun x => by simp [matForm, Fin.sum_univ_three, (h 0).2 x, (h 1).2 x, (h 2).2 x]⟩

/-- The derivative of the gradient of interpolating data, in the moving frame, at a connection
along a form. -/
def homotopyDeriv (t : ℝ) (A b : Form M) : Form M :=
  matForm (cofactorField e (H.frame t)) (baseGradientDeriv H t
    (matForm ((H.frame t).transition e) A) (matForm ((H.frame t).transition e) b))

omit [CompactSpace M] in
/-- The gradient through the first frame. -/
theorem homotopyGradient_eq (t : ℝ) (A : Form M) :
    H.gradient t A = matForm (cofactorField e (H.frame t))
      (H.baseGradient t (matForm ((H.frame t).transition e) A)) := by
  rw [Homotopy.gradient, ← inv_transition]
  rfl

/-- **The derivative of the gradient of interpolating data.** -/
theorem hasDerivAt_homotopyGradient_zero (t : ℝ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (a : Fin 3) (x : M) :
    HasDerivAt (fun r : ℝ => H.gradient t (A + r • b) a x) (homotopyDeriv H t A b a x) 0 := by
  refine (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
    (hasDerivAt_baseGradient H t (isConnection_matForm (H.frame t) e hA)
      (isConnection_matForm (H.frame t) e hb) k x).const_smul
        (cofactorField e (H.frame t) x a k)).congr_of_eventuallyEq (.of_eq (funext fun r => ?_))
  simp only [homotopyGradient_eq, matForm_add, matForm_smul]
  rfl

/-- The derivative of the gradient in the definition of the linearised field. -/
theorem deriv_homotopyGradient (t : ℝ) {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    (fun a x => deriv (fun r : ℝ => H.gradient t (A + r • b) a x) 0) = homotopyDeriv H t A b :=
  funext fun a => funext fun x => (hasDerivAt_homotopyGradient_zero H t hA hb a x).deriv

/-- The derivative of the gradient is smooth and imaginary. -/
theorem isConnection_homotopyDeriv (t : ℝ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) : IsConnection (homotopyDeriv H t A b) :=
  isConnection_matForm_cofactor e _ (isConnection_baseGradientDeriv H
    (isConnection_matForm (H.frame t) e hA) (isConnection_matForm (H.frame t) e hb))

/-- The derivative of the gradient is additive. -/
theorem homotopyDeriv_add (t : ℝ) {A b c : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (hc : IsConnection c) :
    homotopyDeriv H t A (b + c) = homotopyDeriv H t A b + homotopyDeriv H t A c := by
  have hA₁ := isConnection_matForm (H.frame t) e hA
  have hb₁ := isConnection_matForm (H.frame t) e hb
  have hc₁ := isConnection_matForm (H.frame t) e hc
  simp only [homotopyDeriv, baseGradientDeriv, matForm_add, gradientDeriv_add P π hA₁ hb₁ hc₁,
    gradientDeriv_add P _ hA₁ hb₁ hc₁,
    gradientDeriv_add P' π' (isConnection_matForm e e' hA₁) (isConnection_matForm e e' hb₁)
      (isConnection_matForm e e' hc₁), smul_add]
  abel

/-- The derivative of the gradient is homogeneous. -/
theorem homotopyDeriv_smul (t : ℝ) {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (r : ℝ) : homotopyDeriv H t A (r • b) = r • homotopyDeriv H t A b := by
  have hA₁ := isConnection_matForm (H.frame t) e hA
  have hb₁ := isConnection_matForm (H.frame t) e hb
  simp only [homotopyDeriv, baseGradientDeriv, matForm_smul, gradientDeriv_smul P π hA₁ hb₁,
    gradientDeriv_smul P _ hA₁ hb₁,
    gradientDeriv_smul P' π' (isConnection_matForm e e' hA₁) (isConnection_matForm e e' hb₁),
    smul_comm _ r, ← smul_add, matForm_smul]

/-- **Interpolating data have a linear slope.** -/
theorem hasLinearSlope_homotopy : HasLinearSlope e H.frame H.baseGradient where
  isConnection t A b hA hb := by
    rw [show pathSlope e H.frame H.baseGradient t A b = homotopyDeriv H t A b from
      deriv_homotopyGradient H t hA hb]
    exact isConnection_homotopyDeriv H t hA hb
  add t A b c hA hb hc := by
    rw [show pathSlope e H.frame H.baseGradient t A b = homotopyDeriv H t A b from
      deriv_homotopyGradient H t hA hb, show pathSlope e H.frame H.baseGradient t A c =
      homotopyDeriv H t A c from deriv_homotopyGradient H t hA hc]
    exact (deriv_homotopyGradient H t hA (hb.add hc)).trans (homotopyDeriv_add H t hA hb hc)
  smul t A b hA hb r := by
    rw [show pathSlope e H.frame H.baseGradient t A b = homotopyDeriv H t A b from
      deriv_homotopyGradient H t hA hb]
    exact (deriv_homotopyGradient H t hA (hb.smul r)).trans (homotopyDeriv_smul H t hA hb r)

variable [T2Space M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] in
/-- A continuous field of matrices has bounded entries. -/
theorem exists_abs_entry_le {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, Continuous fun x => T x a b) : ∃ C, 0 ≤ C ∧ ∀ x a b, |T x a b| ≤ C := by
  choose S hS using fun a b => isCompact_univ.exists_bound_of_continuousOn (hT a b).continuousOn
  refine ⟨∑ a, ∑ b, |S a b|, by positivity, fun x a b => ?_⟩
  exact ((hS a b x trivial).trans (le_abs_self _)).trans
    ((Finset.single_le_sum (f := fun b => |S a b|) (fun b _ => abs_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, |S a b|)
        (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)))

omit [T2Space M] in
/-- The square means of two frames are comparable. -/
theorem exists_norm_toFormFields_le_frame (e f : OrientedFrame o) : ∃ C, 0 ≤ C ∧
    ∀ (b : Form M) (hb : IsConnection b),
      ‖toFormFields e b hb‖ ≤ C * ‖toFormFields f b hb‖ := by
  obtain ⟨C, hC, h⟩ := exists_integral_frameVolume_le f e
  refine ⟨√C, Real.sqrt_nonneg _, fun b hb => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  rw [mul_pow, Real.sq_sqrt hC, norm_sq_toFormFields hb, norm_sq_toFormFields hb]
  simp only [l2Inner, real_inner_self_eq_norm_sq]
  exact h _ (continuous_finsetSum _ fun a _ => (hb a).1.continuous.norm.pow 2)
    fun x => Finset.sum_nonneg fun a _ => sq_nonneg _

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The supremum of a form moved by bounded matrices. -/
theorem norm_matForm_apply_le {T : M → Matrix (Fin 3) (Fin 3) ℝ} {b : Form M} {C R : ℝ}
    (hC : 0 ≤ C) (hT : ∀ x a k, |T x a k| ≤ C) (hb : ∀ a x, ‖b a x‖ ≤ R) (a : Fin 3) (x : M) :
    ‖matForm T b a x‖ ≤ 3 * C * R := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C * R) fun k _ => ?_).trans
    (by simp; linarith))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hT x a k) (hb k x) (norm_nonneg _) hC

/-- The remainder of the gradient of interpolating data in the first frame is of second order in
square mean. -/
theorem exists_norm_baseGradientRemainder_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ t (B b : Form M),
    IsConnection B → ∀ (hb : IsConnection b) (R : ℝ), 0 < R → (∀ a x, ‖b a x‖ ≤ R) →
      ∀ hr : IsConnection
          (H.baseGradient t (B + b) - H.baseGradient t B - baseGradientDeriv H t B b),
        ‖toFormFields e _ hr‖ ≤ K * R * ‖toFormFields e b hb‖ := by
  obtain ⟨K₁, hK₁, hP⟩ := exists_sqMean_gradientRemainder_le P
  obtain ⟨K₂, hK₂, hP'⟩ := exists_sqMean_gradientRemainder_le P'
  obtain ⟨N₀, hN₀⟩ := H.coeff_bound 0
  simp only [iteratedDeriv_zero] at hN₀
  set Nm : M → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ
  obtain ⟨D, hD, hDb⟩ := exists_abs_entry_le (T := Nm)
    fun i j => (contMDiff_inv_det_transpose e e' i j).continuous
  obtain ⟨S, hS, hSb⟩ := exists_abs_entry_le (T := e.transition e')
    fun i j => (contMDiff_transition e e' i j).continuous
  obtain ⟨V, hV, hVb⟩ := exists_norm_toFormFields_le_frame e e'
  obtain ⟨W, hW, hWb⟩ := exists_norm_toFormFields_le_frame e' e
  have hn : ∀ {f : OrientedFrame o} (Q : PerturbationFamily f) (ρ : Q.Element), 0 ≤ Q.norm ρ :=
    fun Q ρ => tsum_nonneg fun i => mul_nonneg (Q.weight_pos i).le (abs_nonneg _)
  have hN₀0 : 0 ≤ N₀ := (hn P (coeffPath H 0)).trans (hN₀ 0).2
  refine ⟨K₁ * P.norm π + 3 * D * (V * (K₂ * P'.norm π' * (3 * S + 1) * (W * (3 * S)))) + K₁ * N₀,
    by have := hn P π; have := hn P' π'; positivity, fun t B b hB hb R hR hbR hr => ?_⟩
  have hsub : ∀ {y z : Form M}, IsConnection y → IsConnection z → IsConnection (y - z) :=
    fun hy hz => by simpa [sub_eq_add_neg] using hy.add (hz.smul (-1))
  have hrem : ∀ {f : OrientedFrame o} (Q : PerturbationFamily f) (ρ : Q.Element) {y z : Form M},
      IsConnection y → IsConnection z → IsConnection (gradientRemainder Q ρ y z) :=
    fun Q ρ y z hy hz => hsub (hsub (Q.isConnection_gradient ρ (hy.add hz))
      (Q.isConnection_gradient ρ hy)) (isConnection_gradientDeriv Q ρ hy hz)
  have hbound : ∀ {f : OrientedFrame o} {Q : PerturbationFamily f} {K : ℝ}, 0 ≤ K →
      (∀ (ρ : Q.Element) (A c : Form M) (r : ℝ), IsConnection A → IsConnection c → 0 < r →
        (∀ a x, ‖c a x‖ ≤ r) → l2Inner f (gradientRemainder Q ρ A c) (gradientRemainder Q ρ A c) ≤
          (K * Q.norm ρ * r) ^ 2 * l2Inner f c c) →
      ∀ (ρ : Q.Element) {y z : Form M} (hy : IsConnection y) (hz : IsConnection z) {r : ℝ},
        0 < r → (∀ a x, ‖z a x‖ ≤ r) → ‖toFormFields f _ (hrem Q ρ hy hz)‖ ≤
          K * Q.norm ρ * r * ‖toFormFields f z hz‖ :=
      fun {f Q K} hK h ρ {y z} hy hz {r} hr hzr => by
    have := hn Q ρ
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow _ ‖_‖, norm_sq_toFormFields, norm_sq_toFormFields]
    exact h ρ y z r hy hz hr hzr
  set ρ := coeffPath H t
  have hB₂ := isConnection_matForm e e' hB
  have hb₂ := isConnection_matForm e e' hb
  have h₁ := hrem P π hB hb
  have h₂ := hrem P' π' hB₂ hb₂
  have h₂' : IsConnection (matForm Nm (gradientRemainder P' π'
      (matForm (e.transition e') B) (matForm (e.transition e') b))) := fun i =>
    ⟨contMDiff_finsetSum fun j _ => (contMDiff_inv_det_transpose e e' i j).smul (h₂ j).1,
      fun x => by simp [matForm, Fin.sum_univ_three, (h₂ 0).2 x, (h₂ 1).2 x, (h₂ 2).2 x]⟩
  have h₃ := hrem P ρ hB hb
  have heq : H.baseGradient t (B + b) - H.baseGradient t B - baseGradientDeriv H t B b =
      (1 - Real.smoothTransition t) • gradientRemainder P π B b + Real.smoothTransition t •
        matForm Nm (gradientRemainder P' π' (matForm (e.transition e') B)
          (matForm (e.transition e') b)) + gradientRemainder P ρ B b := by
    funext a x
    simp only [Homotopy.baseGradient, baseGradientDeriv, gradientRemainder, ρ, coeffPath, Nm,
      PerturbationFamily.gradient, matForm_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, matForm,
      smul_sub, Finset.sum_sub_distrib]
    abel
  have hfield : toFormFields e _ hr = (1 - Real.smoothTransition t) • toFormFields e _ h₁ +
      Real.smoothTransition t • toFormFields e _ h₂' + toFormFields e _ h₃ := formFields_ext <| by
    simp [heq]
  have e₁ := hbound hK₁ hP π hB hb hR hbR
  have e₃ := (hbound hK₁ hP ρ hB hb hR hbR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN₀ t).2 hK₁) hR.le) (norm_nonneg _))
  have hbR' : ∀ a x, ‖matForm (e.transition e') b a x‖ ≤ (3 * S + 1) * R := fun a x =>
    (norm_matForm_apply_le hS hSb hbR a x).trans (by nlinarith)
  have e₂ : ‖toFormFields e _ h₂'‖ ≤
      3 * D * (V * (K₂ * P'.norm π' * (3 * S + 1) * (W * (3 * S)))) * R *
        ‖toFormFields e b hb‖ := by
    have := hn P' π'
    calc _ ≤ 3 * D * ‖toFormFields e _ h₂‖ := norm_toFormFields_matForm_le h₂' h₂ hD hDb
      _ ≤ 3 * D * (V * ‖toFormFields e' _ h₂‖) := by gcongr; exact hVb _ h₂
      _ ≤ 3 * D * (V * (K₂ * P'.norm π' * ((3 * S + 1) * R) * ‖toFormFields e' _ hb₂‖)) := by
          gcongr; exact hbound hK₂ hP' π' hB₂ hb₂ (by positivity) hbR'
      _ ≤ 3 * D * (V * (K₂ * P'.norm π' * ((3 * S + 1) * R) *
            (W * (3 * S * ‖toFormFields e b hb‖)))) := by
          gcongr
          exact (hWb _ hb₂).trans (mul_le_mul_of_nonneg_left
            (norm_toFormFields_matForm_le hb₂ hb hS hSb) hW)
      _ = _ := by ring
  rw [hfield]
  refine norm_add₃_le.trans ?_
  have g₁ := norm_smul_le (1 - Real.smoothTransition t) (toFormFields e _ h₁)
  have g₂ := norm_smul_le (Real.smoothTransition t) (toFormFields e _ h₂')
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one t))] at g₁
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)] at g₂
  have hs := Real.smoothTransition.nonneg t
  have hs' := Real.smoothTransition.le_one t
  nlinarith [norm_nonneg (toFormFields e _ h₁), norm_nonneg (toFormFields e _ h₂')]

omit [T2Space M] in
/-- The remainder of the field of time dependent data is of second order when that of the gradient
in the first frame is and the frames are bounded. -/
theorem norm_pathRemainder_le_of_gradient {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    {t C K R : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {A b d : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (hd : IsConnection d)
    (hG : ∀ B, IsConnection B → IsConnection (G t B))
    (hder : ∀ a x, HasDerivAt (fun s : ℝ => pathGradient e F G t (A + s • b) a x)
      (matForm (cofactorField e (F t)) d a x) 0)
    (hU : ∀ x i j, |(F t).transition e x i j| ≤ C)
    (hcof : ∀ x i j, |cofactorField e (F t) x i j| ≤ C) (hR : 0 < R) (hbR : ∀ a x, ‖b a x‖ ≤ R)
    (hrem : ∀ hr : IsConnection (G t (matForm ((F t).transition e) A +
        matForm ((F t).transition e) b) - G t (matForm ((F t).transition e) A) - d),
      ‖toFormFields e _ hr‖ ≤ K * ((3 * C + 1) * R) *
        ‖toFormFields e _ (isConnection_matForm (F t) e hb)‖)
    (hN : IsConnection (pathRemainder e F G t A (0, b)).2) :
    ‖toFormFields e _ hN‖ ≤
      (6 + 3 * C * (K * (3 * C + 1) * (3 * C))) * R * ‖toFormFields e b hb‖ := by
  have hsub : ∀ {y z : Form M}, IsConnection y → IsConnection z → IsConnection (y - z) :=
    fun hy hz => by simpa [sub_eq_add_neg] using hy.add (hz.smul (-1))
  have hA₁ := isConnection_matForm (F t) e hA
  have hb₁ := isConnection_matForm (F t) e hb
  have hr := hsub (hsub (hG _ (hA₁.add hb₁)) (hG _ hA₁)) hd
  have hR' := (hrem hr).trans (mul_le_mul_of_nonneg_left
    (norm_toFormFields_matForm_le hb₁ hb hC hU) (by positivity))
  set r : Form M := G t (matForm ((F t).transition e) A + matForm ((F t).transition e) b) -
    G t (matForm ((F t).transition e) A) - d with hr_def
  set q : Form M := fun a x => ⁅b (a + 1) x, b (a + 2) x⁆
  have heq : (pathRemainder e F G t A (0, b)).2 = q + matForm (cofactorField e (F t)) r := by
    funext a x
    simp only [pathRemainder, (hder a x).deriv, hr_def]
    simp [pathGradient, q, inv_transition, matForm_add, matForm, cofactorField, smul_sub,
      Finset.sum_sub_distrib, Ring.lie_def]
  have hq : IsConnection (matForm (cofactorField e (F t)) r) :=
    isConnection_matForm_cofactor e _ hr
  have hq' : IsConnection q := by
    simpa [heq] using hsub hN hq
  have hfield : toFormFields e _ hN = toFormFields e q hq' + toFormFields e _ hq :=
    formFields_ext <| by simp [heq]
  have e₁ : ‖toFormFields e q hq'‖ ≤ 3 * (2 * R) * ‖toFormFields e b hb‖ :=
    norm_toFormFields_le hq' hb (by positivity) fun a x => by
      simp only [q, Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hk : ∀ k, ‖b k x‖ ≤ ∑ k, ‖b k x‖ := fun k =>
        Finset.single_le_sum (f := fun k => ‖b k x‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)
      nlinarith [hbR (a + 1) x, hk (a + 2), norm_nonneg (b (a + 2) x), norm_nonneg (b (a + 1) x)]
  have e₂ := (norm_toFormFields_matForm_le hq hr hC hcof).trans
    (mul_le_mul_of_nonneg_left hR' (by positivity))
  rw [hfield]
  refine (norm_add_le _ _).trans ?_
  nlinarith

/-- **The remainder of the field is of second order in square mean**, uniformly in time. -/
theorem exists_norm_pathRemainder_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ t (A b : Form M) (_ : IsConnection A)
    (hb : IsConnection b) (R : ℝ), 0 < R → (∀ a x, ‖b a x‖ ≤ R) →
      ∀ hN : IsConnection (pathRemainder e H.frame H.baseGradient t A (0, b)).2,
        ‖toFormFields e _ hN‖ ≤ K * R * ‖toFormFields e b hb‖ := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_baseGradientRemainder_le H
  obtain ⟨C, hC, hCb⟩ := exists_isFramePathBounded_homotopy H
  refine ⟨6 + 3 * C * (K * (3 * C + 1) * (3 * C)), by positivity,
    fun t A b hA hb R hR hbR hN => ?_⟩
  have hA₁ := isConnection_matForm (H.frame t) e hA
  have hb₁ := isConnection_matForm (H.frame t) e hb
  exact norm_pathRemainder_le_of_gradient hC hK hA hb (isConnection_baseGradientDeriv H hA₁ hb₁)
    (fun B hB => isConnection_baseGradient H t hB) (hasDerivAt_homotopyGradient_zero H t hA hb)
    (fun x a k => (hCb.entries t x a k).2.1) (fun x a k => (hCb.entries t x a k).2.2.1) hR hbR
    (fun hr => hKb t _ _ hA₁ hb₁ ((3 * C + 1) * R) (by positivity) (fun a x =>
      (norm_matForm_apply_le hC (fun x a k => (hCb.entries t x a k).2.1) hbR a x).trans
        (by nlinarith)) hr) hN

end FarTopology.InstantonClosed

end
