/-
The equation of a moving velocity and the early end as one smooth map.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.MovingVelocityEquation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex

/-!
# The model map along a path of frames

Let `F` be a path of frames and `G` gradients depending on a parameter, both at rest on the two
rays outside `[-R, R]`.  A pair of the moving frame is read as a field `u` of `e`, in the third order.  Its
weighted velocity `w = (cosh t) ^ r u'` lives in the second order, where its equation has the
moving Hessian as principal part: the unknown is a solution pair of that part with its primitive.
The forms of the weighted time derivative of the first order equation, the coclosedness of the
velocity less the drift of the frames, shifted, and the equation of the early end in the slice at
`α` form one smooth map.

## Main definitions

* `FarTopology.InstantonClosed.velocityPairs`: the unknowns.
* `FarTopology.InstantonClosed.movingForcing`: the terms beside the principal part.
* `FarTopology.InstantonClosed.MovingVelocityModel`: the map.

## Main results

* `FarTopology.InstantonClosed.completeSpace_velocityPairs`: the unknowns form a Banach space.
* `FarTopology.InstantonClosed.exists_movingVelocityModel`: the map exists.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The derivative in the time of the moving Hessian from the third order to the second. -/
def frameRate (F : ℝ → OrientedFrame o) (t : ℝ) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  deriv (fun s => orderHessian e (F s) 2) t

/-- The rate is bounded smooth and vanishes where the frames do not move. -/
theorem isBddSmooth_frameRate {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) :
    (∀ j, IsBddSmooth j (frameRate e F)) ∧ ∀ t, R < |t| → frameRate e F t = 0 := by
  refine ⟨forall_isBddSmooth_deriv fun j => isBddSmooth_orderHessian F hF hl hr 2 j,
    fun t ht => ?_⟩
  rw [frameRate, EventuallyEq.deriv_eq (f := fun _ => orderHessian e (F t) 2) ?_, deriv_const]
  filter_upwards [eventually_eq_outside hl hr ht] with s hs
  rw [hs]

variable (e) in
/-- The weak solutions of the moving Hessian in the second order. -/
abbrev velocityGraph (F : ℝ → OrientedFrame o) :
    Submodule ℝ ((ℝ →ᵇ Completion (PairFields e)) × (ℝ →ᵇ Completion (PairFields e))) :=
  weakGraph toCompletion (movingOrderHessian e F 2)
    ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))

variable (e) in
/-- The inclusion applied time by time. -/
def inclusionPath : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)) :=
  mulOp (BoundedContinuousFunction.const ℝ (trivialScale e).inclusion)

/-- The inclusion applied time by time, at a time. -/
@[simp]
theorem inclusionPath_apply (f : ℝ →ᵇ Completion (PairFields e)) (t : ℝ) :
    inclusionPath e f t = (trivialScale e).inclusion (f t) := rfl

variable (e) in
/-- The paths over the fields of `e`. -/
abbrev FieldPaths : Type := ℝ →ᵇ Completion (PairFields e)

variable (e) in
/-- The primitive of the second member less the inclusion of the third. -/
def primitiveGap (J : FieldPaths e →L[ℝ] FieldPaths e) :
    (FieldPaths e × FieldPaths e) × FieldPaths e →L[ℝ] FieldPaths e :=
  (inclusionPath e).comp (ContinuousLinearMap.snd ℝ (FieldPaths e × FieldPaths e) (FieldPaths e)) -
    J.comp ((ContinuousLinearMap.snd ℝ (FieldPaths e) (FieldPaths e)).comp
      (ContinuousLinearMap.fst ℝ (FieldPaths e × FieldPaths e) (FieldPaths e)))

variable (e) in
/-- **The unknowns**: a weak solution pair and the path of the third order which the inclusion
carries to the primitive of the solution. -/
def velocityPairs (F : ℝ → OrientedFrame o) (J : FieldPaths e →L[ℝ] FieldPaths e) :
    Submodule ℝ ((FieldPaths e × FieldPaths e) × FieldPaths e) :=
  (velocityGraph e F).prod ⊤ ⊓ LinearMap.ker (primitiveGap e J : _ →ₗ[ℝ] FieldPaths e)

/-- The unknowns form a Banach space. -/
theorem completeSpace_velocityPairs {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (J : FieldPaths e →L[ℝ] FieldPaths e) : CompleteSpace (velocityPairs e F J) := by
  have h : IsClosed (velocityPairs e F J : Set ((FieldPaths e × FieldPaths e) × FieldPaths e)) :=
    ((isClosed_weakGraph (continuous_movingOrderHessian e F hF 2) 0).prod isClosed_univ).inter
      (primitiveGap e J).isClosed_ker
  exact h.completeSpace_coe

variable {F : ℝ → OrientedFrame o} {J : FieldPaths e →L[ℝ] FieldPaths e}

variable (e F J) in
/-- The value of the principal part. -/
def pairRhs : velocityPairs e F J →L[ℝ] FieldPaths e :=
  (ContinuousLinearMap.fst ℝ (FieldPaths e) (FieldPaths e)).comp
    ((ContinuousLinearMap.fst ℝ (FieldPaths e × FieldPaths e) (FieldPaths e)).comp
      (velocityPairs e F J).subtypeL)

variable (e F J) in
/-- The weighted velocity. -/
def pairVelocity : velocityPairs e F J →L[ℝ] FieldPaths e :=
  (ContinuousLinearMap.snd ℝ (FieldPaths e) (FieldPaths e)).comp
    ((ContinuousLinearMap.fst ℝ (FieldPaths e × FieldPaths e) (FieldPaths e)).comp
      (velocityPairs e F J).subtypeL)

variable (e F J) in
/-- The primitive in the third order. -/
def pairPrimitive : velocityPairs e F J →L[ℝ] FieldPaths e :=
  (ContinuousLinearMap.snd ℝ (FieldPaths e × FieldPaths e) (FieldPaths e)).comp
    (velocityPairs e F J).subtypeL

/-- The velocity solves the principal part with the value. -/
theorem isWeakPath_pair (p : velocityPairs e F J) :
    IsWeakPath toCompletion (movingOrderHessian e F 2)
      ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (pairRhs e F J p) (pairVelocity e F J p) :=
  p.2.1.1

/-- The primitive lies over that of the velocity. -/
theorem inclusion_pairPrimitive (p : velocityPairs e F J) (t : ℝ) :
    (trivialScale e).inclusion (pairPrimitive e F J p t) = J (pairVelocity e F J p) t :=
  congrArg (fun f : FieldPaths e => f t) (sub_eq_zero.1 (LinearMap.mem_ker.1 p.2.2))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (e) in
/-- **The terms beside the principal part** at the time, the parameter, the field `u` of the third
order and the weighted velocity `w`. -/
def movingForcing (F : ℝ → OrientedFrame o) (r R : ℝ)
    (Φ : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e))
    (Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e))
    (L L' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
    (z : ℝ × (X × (Completion (PairFields e) × Completion (PairFields e)))) :
    Completion (PairFields e) :=
  orderForms e (le_refl 2) ((r * Real.tanh z.1) • z.2.2.2 +
      cutWeight r R z.1 • frameRate e F z.1 z.2.2.1 +
      fderiv ℝ Φ (z.1, (z.2.1, (trivialScale e).inclusion z.2.2.1))
        (cutWeight r R z.1, (0, z.2.2.2))) -
    (ContinuousLinearMap.id ℝ (Completion (PairFields e)) - orderForms e (le_refl 2))
      ((r * Real.tanh z.1) • z.2.2.2 +
        orderHessian e (F z.1) 2 (cutWeight r R z.1 • L' z.1 z.2.2.1)) +
    Λ z.1 ((trivialScale e).inclusion z.2.2.1)
      (z.2.2.2 - cutWeight r R z.1 • L z.1 ((trivialScale e).inclusion z.2.2.1))

/-- The terms are a time map. -/
theorem isTimeMap_movingForcing
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) (r : ℝ)
    {Φ : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e)} (hΦ : IsTimeMap Φ)
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)} (hΛ : ∀ j, IsBddSmooth j Λ)
    {L L' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hL : ∀ j, IsBddSmooth j L) (hL' : ∀ j, IsBddSmooth j L') :
    IsTimeMap (movingForcing e F r R Φ Λ L L') := by
  set H := Completion (PairFields e)
  have hc : IsTimeMap fun z : ℝ × (X × (H × H)) => cutWeight r R z.1 :=
    IsTimeMap.of_path (isBddSmooth_cutWeight r R)
  have hs : IsTimeMap fun z : ℝ × (X × (H × H)) => r * Real.tanh z.1 :=
    IsTimeMap.of_path fun j => (isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ r)
  have hu : IsTimeMap fun z : ℝ × (X × (H × H)) => z.2.2.1 :=
    IsTimeMap.linear ((ContinuousLinearMap.fst ℝ H H).comp (ContinuousLinearMap.snd ℝ X (H × H)))
  have hw : IsTimeMap fun z : ℝ × (X × (H × H)) => z.2.2.2 :=
    IsTimeMap.linear ((ContinuousLinearMap.snd ℝ H H).comp (ContinuousLinearMap.snd ℝ X (H × H)))
  have hq : IsTimeMap fun z : ℝ × (X × (H × H)) => z.2.1 :=
    IsTimeMap.linear (ContinuousLinearMap.fst ℝ X (H × H))
  have hi := hu.map (trivialScale e).inclusion
  have hp : ∀ {A : ℝ → H →L[ℝ] H}, (∀ j, IsBddSmooth j A) →
      IsTimeMap fun z : ℝ × (X × (H × H)) => A z.1 := fun hA => IsTimeMap.of_path hA
  have h1 := ((hs.smul hw).add (hc.smul ((hp (isBddSmooth_frameRate hF hl hr).1).clmApply hu))).add
    (((hΦ.fderiv).comp (hq.prod hi)).clmApply (hc.prod ((IsTimeMap.const (0 : X)).prod hw)))
  have h2 := (hs.smul hw).add ((hp fun j => isBddSmooth_orderHessian F hF hl hr 2 j).clmApply
    (hc.smul ((hp hL').clmApply hu)))
  have h3 : IsTimeMap fun z : ℝ × (X × (H × H)) => Λ z.1 := IsTimeMap.of_path hΛ
  exact ((h1.map (orderForms e (le_refl 2))).sub (h2.map (ContinuousLinearMap.id ℝ H -
    orderForms e (le_refl 2)))).add
      ((h3.clmApply hi).clmApply (hw.sub (hc.smul ((hp hL).clmApply hi))))

variable [ConnectedSpace M]

/-- **The model along a path of frames at `α` with the weight `r`**: the primitive, the fields,
the brackets and the drifts in the second and the third order, and the smooth map with its
derivative. -/
structure MovingVelocityModel (e : OrientedFrame o) (F : ℝ → OrientedFrame o)
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (G : X → ℝ → Form M → Form M) (hG : ∀ q t b, IsConnection b → IsConnection (G q t b))
    {α : Form M} (hα : IsConnection α) (r R : ℝ) where
  /-- The primitive with the weight. -/
  primitive : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))
  /-- Its values. -/
  primitive_apply : ∀ f t, primitive f t = ∫ s in Iic t, Real.exp (-weightLog r s) • f s
  /-- Its derivative. -/
  hasDerivAt_primitive : ∀ f t,
    HasDerivAt (primitive f) (Real.exp (-weightLog r t) • f t) t
  /-- It starts at zero. -/
  tendsto_primitive_atBot : ∀ f, Tendsto (primitive f) atBot (𝓝 0)
  /-- Its limit. -/
  tendsto_primitive_atTop : ∀ f,
    Tendsto (primitive f) atTop (𝓝 (∫ s, Real.exp (-weightLog r s) • f s))
  /-- The field in the second order. -/
  field : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e)
  /-- It is a time map. -/
  isTimeMap_field : IsTimeMap field
  /-- Its values. -/
  field_embed : ∀ t q u, field (t, (q, (trivialScale e).embed 2 u)) =
    (trivialScale e).embed 2 (movingTerm e F hF (hG q) t u)
  /-- It does not move where the data do not. -/
  fderiv_field_time : ∀ t p, R < |t| → fderiv ℝ field (t, p) (1, 0) = 0
  /-- The field in the third order. -/
  highField : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e)
  /-- It is a time map. -/
  isTimeMap_highField : IsTimeMap highField
  /-- Its values. -/
  highField_embed : ∀ t q u, highField (t, (q, (trivialScale e).embed 3 u)) =
    (trivialScale e).embed 3 (movingTerm e F hF (hG q) t u)
  /-- The brackets of the moving gauge fixing. -/
  gauge : ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)
  /-- Their values. -/
  gauge_embed : ∀ t u v, gauge t ((trivialScale e).embed 2 u) ((trivialScale e).embed 2 v) =
    (trivialScale e).embed 2
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap u v - formPart (bracketMap u v)))
  /-- The brackets in the third order. -/
  highGauge : ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)
  /-- Their values. -/
  highGauge_embed : ∀ t u v,
    highGauge t ((trivialScale e).embed 3 u) ((trivialScale e).embed 3 v) =
    (trivialScale e).embed 3
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap u v - formPart (bracketMap u v)))
  /-- The drift. -/
  drift : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)
  /-- Its values. -/
  drift_embed : ∀ t u, drift t ((trivialScale e).embed 2 u) = (trivialScale e).embed 2
    (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u)
  /-- The drift in the third order. -/
  highDrift : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)
  /-- Its values. -/
  highDrift_embed : ∀ t u, highDrift t ((trivialScale e).embed 3 u) = (trivialScale e).embed 3
    (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u)
  /-- The terms beside the principal part form a time map. -/
  isTimeMap_forcing : IsTimeMap (movingForcing e F r R field gauge drift highDrift)
  /-- The map. -/
  map : X × (Completion (PairFields e) × velocityPairs e F primitive) →
    (ℝ →ᵇ Completion (PairFields e)) × Completion (PairFields e)
  /-- It is smooth. -/
  contDiff_map : ContDiff ℝ ∞ map
  /-- Its row of paths. -/
  map_fst : ∀ q x p t, (map (q, (x, p))).1 t = pairRhs e F primitive p t -
    movingForcing e F r R field gauge drift highDrift
      (t, (q, (x + pairPrimitive e F primitive p t, pairVelocity e F primitive p t)))
  /-- Its row of the early end, read one order lower. -/
  map_snd : ∀ q x p, (map (q, (x, p))).2 = x + (trivialScale e).inclusion
    ((((trivialScale e).shiftConst + 2 * r) • x - (2 * r) • orderForms e (n := 3) (by norm_num) x +
        highGauge (-(R + 1)) ((trivialScale e).embed 3 (formField e α hα)) x) +
      (orderForms e (n := 3) (by norm_num) (highField (-(R + 1), (q, x))) -
        (trivialScale e).embed 3 (functionEnd (extendedHessianEnd isConnection_trivial
          (formField e α hα) + bracketMap (formField e α hα) (formField e α hα)))))
  /-- The derivative of the row of paths. -/
  fderiv_map_fst : ∀ q x p dq dx dp t,
    (fderiv ℝ map (q, (x, p)) (dq, (dx, dp))).1 t = pairRhs e F primitive dp t -
      fderiv ℝ (fun z => movingForcing e F r R field gauge drift highDrift (t, z))
        (q, (x + pairPrimitive e F primitive p t, pairVelocity e F primitive p t))
        (dq, (dx + pairPrimitive e F primitive dp t, pairVelocity e F primitive dp t))
  /-- The derivative of the row of the early end. -/
  fderiv_map_snd : ∀ q x p dq dx dp,
    (fderiv ℝ map (q, (x, p)) (dq, (dx, dp))).2 = dx + (trivialScale e).inclusion
      ((((trivialScale e).shiftConst + 2 * r) • dx -
          (2 * r) • orderForms e (n := 3) (by norm_num) dx +
          highGauge (-(R + 1)) ((trivialScale e).embed 3 (formField e α hα)) dx) +
        fderiv ℝ (fun z : X × Completion (PairFields e) =>
          orderForms e (n := 3) (by norm_num) (highField (-(R + 1), z)) -
            (trivialScale e).embed 3 (functionEnd (extendedHessianEnd isConnection_trivial
              (formField e α hα) + bracketMap (formField e α hα) (formField e α hα))))
          (q, x) (dq, dx))

variable {R : ℝ} {G : X → ℝ → Form M → Form M}

/-- **The model exists** for every positive weight. -/
theorem exists_movingVelocityModel
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    (hG : ∀ q t b, IsConnection b → IsConnection (G q t b))
    (hGl : ∀ q s t, s < -R → t < -R → G q s = G q t)
    (hGr : ∀ q s t, R < s → R < t → G q s = G q t) (hΨ : HasGradientMaps e G) {α : Form M}
    (hα : IsConnection α) {r : ℝ} (hr0 : 0 < r) :
    Nonempty (MovingVelocityModel e F hF G hG hα r R) := by
  obtain ⟨J, hJ, hJd, hJb, hJt⟩ := exists_weightedPrimitive
    (H := Completion (PairFields e)) (w := fun s => Real.exp (-weightLog r s))
    (continuous_iff_continuousAt.2 fun t => ((hasDerivAt_weightLog r t).neg.exp).continuousAt)
    (integrable_exp_neg_weightLog hr0)
  obtain ⟨Φ, Λ, L, hΦ, hΦv, hΦt, hΛ, hΛv, hL, hLv⟩ :=
    exists_movingFields hF hG hl hr hGl hGr hΨ (le_refl 2)
  obtain ⟨Φ', Λ', L', hΦ', hΦ'v, -, hΛ', hΛ'v, hL', hL'v⟩ :=
    exists_movingFields hF hG hl hr hGl hGr hΨ (n := 3) (by norm_num)
  have hΞ := isTimeMap_movingForcing hF hl hr r hΦ hΛ hL hL'
  obtain ⟨hm1, hm2, hm3⟩ := timeMap_members hΞ.contDiff hΞ.bound
  have hN : ContDiff ℝ ∞ fun z : X × Completion (PairFields e) =>
      orderForms e (n := 3) (by norm_num) (Φ' (-(R + 1), z)) -
        (trivialScale e).embed 3 (functionEnd (extendedHessianEnd isConnection_trivial
          (formField e α hα) + bracketMap (formField e α hα) (formField e α hα))) :=
    ((orderForms e (n := 3) (by norm_num)).contDiff.comp
      (hΦ'.contDiff.comp (contDiff_prodMk_right _))).sub contDiff_const
  obtain ⟨M₁, hM, hM1, hM2, hM1d, hM2d⟩ := exists_movingVelocityEquation hm1 hm2 hm3 hN
    (trivialScale e).inclusion
    (((trivialScale e).shiftConst + 2 * r) • ContinuousLinearMap.id ℝ _ -
      (2 * r) • orderForms e (n := 3) (by norm_num) +
      Λ' (-(R + 1)) ((trivialScale e).embed 3 (formField e α hα)))
    (pairPrimitive e F J) (pairVelocity e F J) (pairRhs e F J)
  exact ⟨⟨J, hJ, hJd, hJb, hJt, Φ, hΦ, hΦv, hΦt, Φ', hΦ', hΦ'v, Λ, hΛv, Λ', hΛ'v, L, hLv, L', hL'v,
    hΞ, M₁, hM, hM1, hM2, hM1d, hM2d⟩⟩

end FarTopology.InstantonClosed

end
