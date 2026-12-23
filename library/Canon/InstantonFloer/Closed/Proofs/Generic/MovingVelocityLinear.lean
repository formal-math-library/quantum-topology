/-
The terms of the derivative of the moving model map at a reading.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.GradientTermPath
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityReading
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingGradient
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionPieceInverse
import Canon.InstantonFloer.Closed.Proofs.Gluing.TwoGradientFields

/-!
# The linearised moving field

Where the gradient is that of a perturbation and a moved one of a second frame, the linearised
field is minus the term of the linearised operator, and its functions are the drift of the
functions.  So at a reading the row of paths of the moving model has in the velocity
that term, the drift of the functions and the reflection times the rate of the weight: a path of
order zero, which far out is the term less the rate times the reflection.

## Main results

* `FarTopology.InstantonClosed.orderForms_movingField`: the forms of the field.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.velocityPart_embed`: the row on fields.
* `FarTopology.InstantonClosed.exists_velocityPartPath`: its extensions.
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
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

section Gradient

variable {P : PerturbationFamily e} {P' : PerturbationFamily e'} {n : ℕ} {F : ℝ → OrientedFrame o}
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}

omit [T2Space M] [ConnectedSpace M] in
/-- The field of the components times the root. -/
theorem formField_densityComponents {A : ℝ → Form M} (t : ℝ) (hA : IsConnection (A t))
    (hC : IsConnection (densityComponents e F A t)) :
    formField e (densityComponents e F A t) hC =
      frameFields e (F t) (formField (F t) (A t) hA) :=
  toPair_injective <| by
    rw [toPair_formField, toPair_frameFields, toPair_formField]
    exact Prod.ext (funext fun x => by simp) rfl

variable {G : ℝ → Form M → Form M} {hG : ∀ t b, IsConnection b → IsConnection (G t b)} {t : ℝ}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The functions of the field are the drift of the functions. -/
theorem sub_formPart_movingTerm (u : PairFields e) :
    movingTerm e F hF hG t u - formPart (movingTerm e F hF hG t u) =
      mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) (u - formPart u) := by
  refine toPair_injective ?_
  rw [map_sub, toPair_formPart]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show ((movingTerm e F hF hG t u) x).1 0 - 0 =
      ((mulField (driftTerm e F t)
        (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) (u - formPart u)) x).1 0
    simp [movingTerm, driftTerm, inverseRoot, fromGradient, bracketValue, formValue,
      Ring.lie_def]
  · show _ - _ = ((mulField (driftTerm e F t)
        (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) (u - formPart u)) x).1 a.succ
    simp [driftTerm, formValue]

omit [ConnectedSpace M] in
/-- The forms of the field. -/
theorem orderForms_movingField (hn : 2 ≤ n)
    {Φ : Completion (PairFields e) → Completion (PairFields e)} (hΦc : Continuous Φ)
    (hΦ : ∀ u, Φ ((trivialScale e).embed n u) =
      (trivialScale e).embed n (movingTerm e F hF hG t u))
    {L : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hL : ∀ u, L ((trivialScale e).embed n u) = (trivialScale e).embed n
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u))
    (x : Completion (PairFields e)) :
    orderForms e hn (Φ x) = Φ x - L (x - orderForms e hn x) := by
  refine ((trivialScale e).denseRange_embed n).induction_on x
    (isClosed_eq ((orderForms e hn).continuous.comp hΦc) (hΦc.sub (by fun_prop))) fun u => ?_
  rw [hΦ, orderForms_embed, orderForms_embed, ← map_sub, hL, ← map_sub,
    ← sub_formPart_movingTerm (hG := hG) u, sub_sub_cancel]

end Gradient

section Row

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ → OrientedFrame o}
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

/-- The row in the velocity from the linearised field and the forms of its derivative. -/
theorem velocity_row_eq {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (P : Y →ₗ[ℝ] Y) (τ : ℝ)
    {v Pv D Λ K L : Y} (hPv : P v = Pv) (hPD : P D = D - L) (hlin : D + Λ = -K) :
    -(P (τ • v + D) - (τ • v - P (τ • v)) + Λ) = K + L + (-τ) • ((2 : ℝ) • Pv - v) := by
  rw [eq_sub_of_add_eq' hlin, map_add, map_smul, hPv, hPD]
  module

/-- The projection of the derivative from that of the map. -/
theorem apply_fderiv_of_eq_sub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : Y → Y} (hΦ : Differentiable ℝ Φ) {P L : Y →L[ℝ] Y}
    (h : ∀ x, P (Φ x) = Φ x - L (x - P x)) (x v : Y) :
    P (fderiv ℝ Φ x v) = fderiv ℝ Φ x v - L (v - P v) := by
  have h1 := (P.hasFDerivAt.comp x (hΦ x).hasFDerivAt).congr_of_eventuallyEq
    (.of_forall fun y => (h y).symm)
  have h2 : HasFDerivAt (fun y => Φ y - L (y - P y))
      (fderiv ℝ Φ x - L.comp (ContinuousLinearMap.id ℝ Y - P)) x :=
    (hΦ x).hasFDerivAt.sub (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub P.hasFDerivAt))
  exact congrArg (fun T : _ →L[ℝ] _ => T v) (h1.unique h2)

/-- The derivative of a map of the time and the position in the position. -/
theorem fderiv_slice_apply {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Φ : ℝ × (X × Y) → Z} (hΦ : IsTimeMap Φ) (t : ℝ)
    (q : X) (x v : Y) :
    fderiv ℝ (fun y => Φ (t, (q, y))) x v = fderiv ℝ Φ (t, (q, x)) (0, (0, v)) := by
  rw [show fderiv ℝ (fun y => Φ (t, (q, y))) x = _ from
    ((hΦ.contDiff.differentiable (by simp) (t, (q, x))).hasFDerivAt.comp x
      ((hasFDerivAt_prodMk_right t (q, x)).comp x (hasFDerivAt_prodMk_right q x))).fderiv]
  rfl

variable (m : MovingVelocityModel e F hF G hG hα r R)

omit [ConnectedSpace M] in
/-- The terms beside the principal part are affine in the velocity. -/
theorem fderiv_forcing_velocity (t : ℝ) (q : X) (u w v : Completion (PairFields e)) :
    fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift) (t, (q, (u, w)))
        (0, (0, (0, v))) =
      orderForms e (le_refl 2) ((r * Real.tanh t) • v +
        fderiv ℝ m.field (t, (q, (trivialScale e).inclusion u)) (0, (0, v))) -
      ((r * Real.tanh t) • v - orderForms e (le_refl 2) ((r * Real.tanh t) • v)) +
      m.gauge t ((trivialScale e).inclusion u) v := by
  set Ξ := movingForcing e F r R m.field m.gauge m.drift m.highDrift
  set D := orderForms e (le_refl 2) ((r * Real.tanh t) • v +
      fderiv ℝ m.field (t, (q, (trivialScale e).inclusion u)) (0, (0, v))) -
    ((r * Real.tanh t) • v - orderForms e (le_refl 2) ((r * Real.tanh t) • v)) +
    m.gauge t ((trivialScale e).inclusion u) v
  have h1 := (m.isTimeMap_forcing.contDiff.differentiable (by simp) (t, (q, (u, w)))).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (f := fun s : ℝ => (t, (q, (u, w + s • v))))
      ((hasDerivAt_const 0 t).prodMk ((hasDerivAt_const 0 q).prodMk ((hasDerivAt_const 0 u).prodMk
        (((hasDerivAt_id 0).smul_const v).const_add w)))) (by simp)
  simp only [one_smul] at h1
  refine h1.unique ((((hasDerivAt_id 0).smul_const D).const_add (Ξ (t, (q, (u, w))))).congr_deriv
    (one_smul ℝ D) |>.congr_of_eventuallyEq (.of_forall fun s => ?_))
  have hsplit : ((cutWeight r R t, ((0 : X), w + s • v)) : ℝ × (X × Completion (PairFields e))) =
      (cutWeight r R t, ((0 : X), w)) + s • ((0 : ℝ), ((0 : X), v)) := by simp
  simp only [Ξ, D, Function.comp_apply, id_eq, movingForcing, hsplit, map_add, map_smul,
    map_sub, smul_add, smul_sub, _root_.sub_apply, ContinuousLinearMap.id_apply,
    smul_comm s (r * Real.tanh t)]
  module

variable {P : PerturbationFamily e} {P' : PerturbationFamily e'} {η : ℝ → P.Element}
  {η' : ℝ → P'.Element} {q : X}

variable (P P' F) in
/-- The term of the velocity in the row of paths on fields. -/
theorem exists_velocityPartPath {A : ℝ → Form M} {hA : ∀ t, IsConnection (A t)}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial
      (fun t => movingPathTerm P P' F hF η η' t (hA t)) B) (r : ℝ) :
    ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t =>
        movingPathTerm P P' F hF η η' t (hA t) +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) *
            (functionEnd : Module.End ℝ (PairFields e)) +
          (-(r * Real.tanh t)) • ((2 : ℝ) • (formPart : Module.End ℝ (PairFields e)) - 1)) B' ∧
      ∀ t, R ≤ |t| → B' t = B t + (-(r * Real.tanh t)) •
        ((2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
          ContinuousLinearMap.id ℝ (Completion (PairFields e))) := by
  have hdl := (driftTerm_eq_zero_of_ray (e := e) F hF).2 hl
  have hdr := (driftTerm_eq_zero_of_ray (e := e) F hF).1 hr
  obtain ⟨_, hdrift⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial
    (isSmoothFamily_multipliers F hF).1
    (fun t ht => (hdl t ht).trans (hdl _ le_rfl).symm)
    fun t ht => (hdr t ht).trans (hdr _ le_rfl).symm
  obtain ⟨_, hfun⟩ :=
    (isJetBounded_functionEnd (e := e)).exists_isZeroOrderPath isConnection_trivial
  obtain ⟨_, h1⟩ := hdrift.exists_comp hfun
  have hrefl : IsJetBounded ((2 : ℝ) • (formPart : Module.End ℝ (PairFields e)) - 1) :=
    (isJetBounded_formPart.smul 2).sub IsJetBounded.one
  obtain ⟨_, h2⟩ := hrefl.exists_isZeroOrderPath isConnection_trivial
  obtain ⟨_, h3⟩ := h2.exists_smul (s := fun t => -(r * Real.tanh t)) fun j => by
    simpa using (isBddSmooth_tanh j).map (-(ContinuousLinearMap.mul ℝ ℝ r))
  obtain ⟨_, h4⟩ := hB.exists_add h1
  obtain ⟨B', hB'⟩ := h4.exists_add h3
  refine ⟨B', hB', fun t ht => DFunLike.coe_injective
    (Completion.denseRange_coe.equalizer (B' t).continuous
      (ContinuousLinearMap.continuous _) (funext fun u => ?_))⟩
  have hd0 : driftTerm e F t = 0 := (le_abs.1 ht).elim (hdr t) fun h => hdl t (by linarith)
  show B' t u = _
  simp only [Function.comp_apply]
  rw [hB'.apply_coe]
  simp only [_root_.add_apply, hB.apply_coe]
  simp only [_root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, IsJetBounded.extension_coe, ← Completion.coe_smul,
    ← Completion.coe_sub, ← Completion.coe_add]
  refine congrArg _ ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.one_apply]
  simp only [show mulField (driftTerm e F t)
    (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) (functionEnd u) = 0 from
      FrameFields.ext' (funext fun x => by simp [hd0]), add_zero]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The functions and the reflection on fields. -/
theorem velocityTerm_apply (K D : Module.End ℝ (PairFields e)) (τ : ℝ) (v : PairFields e) :
    ((K + D * (functionEnd : Module.End ℝ (PairFields e)) + (-τ) •
      ((2 : ℝ) • (formPart : Module.End ℝ (PairFields e)) - 1) :
        Module.End ℝ (PairFields e))) v =
      K v + D (v - formPart v) + (-τ) • ((2 : ℝ) • formPart v - v) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.one_apply, functionEnd]

namespace MovingVelocityModel

variable {m} {A : ℝ → Form M} {w : Completion (PairFields e) × velocityPairs e F m.primitive}

omit [ConnectedSpace M] in
/-- The point of a reading of a path in the moving frame, one order lower. -/
theorem Reads.inclusion_point {hC : ∀ t, IsConnection (densityComponents e F A t)}
    (hw : m.Reads (densityComponents e F A) hC w) (t : ℝ) (hA : IsConnection (A t)) :
    (trivialScale e).inclusion
        ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t) =
      (trivialScale e).embed 2 (frameFields e (F t) (formField (F t) (A t) hA)) :=
  (congrArg (trivialScale e).inclusion (hw t)).trans
    (((trivialScale e).inclusion_embed 2 _).trans
      (congrArg _ (formField_densityComponents t hA (hC t))))

/-- **The row of paths in the velocity on fields** at a reading. -/
theorem Reads.velocityPart_embed
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    (hη : ∀ t b, IsConnection b → G q t b = P.gradient (η t) b + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') b)))
    (hA : ∀ t, IsConnection (A t)) {hC : ∀ t, IsConnection (densityComponents e F A t)}
    (hw : m.Reads (densityComponents e F A) hC w)
    {N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t v, N t v = -fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift)
      (t, (q, ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t,
        pairVelocity e F m.primitive w.2 t))) (0, (0, (0, v))))
    (t : ℝ) (v : PairFields e) :
    N t ((trivialScale e).embed 2 v) = (trivialScale e).embed 2
      ((movingPathTerm P P' F hF η η' t (hA t) +
        mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) *
          (functionEnd : Module.End ℝ (PairFields e)) +
        (-(r * Real.tanh t)) • ((2 : ℝ) • (formPart : Module.End ℝ (PairFields e)) - 1) :
          Module.End ℝ (PairFields e)) v) := by
  have hpt := hw.inclusion_point t (hA t)
  have hΦd : Differentiable ℝ fun y => m.field (t, (q, y)) :=
    (m.isTimeMap_field.contDiff.comp ((contDiff_prodMk_right t).comp
      (contDiff_prodMk_right q))).differentiable (by simp)
  have hlin := (fderiv_add_twoGradient_of_values hF (hG q) (η := η) (η' := η') (hη t) hl hr
    (le_refl 2) hΦd.continuous (m.field_embed t q) (m.gauge_embed t) (hA t) v).trans (map_neg _ _)
  have hfun := apply_fderiv_of_eq_sub hΦd (fun y => orderForms_movingField (hG := hG q)
    (le_refl 2) hΦd.continuous (m.field_embed t q) (m.drift_embed t) y)
    ((trivialScale e).embed 2 (frameFields e (F t) (formField (F t) (A t) (hA t))))
    ((trivialScale e).embed 2 v)
  rw [hN, fderiv_forcing_velocity, hpt, ← fderiv_slice_apply m.isTimeMap_field,
    velocityTerm_apply]
  refine (velocity_row_eq (orderForms e (le_refl 2)).toLinearMap _ (orderForms_embed _ v) hfun
    hlin).trans ?_
  rw [orderForms_embed, ← map_sub, m.drift_embed]
  simp only [map_add, map_sub, map_smul]

end MovingVelocityModel

end Row

end FarTopology.InstantonClosed

end
