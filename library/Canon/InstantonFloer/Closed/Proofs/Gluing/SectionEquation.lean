/-
The equation of a glued section from the weak equation of its fields.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyOperator
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSectionTransfer
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSliceFields

/-!
# The equation of a glued section

Let the fields of a path of connections `A` plus a decaying path of fields solve weakly, in an order
of the scale, the equation of a moving Hessian whose forcing is the field `Φ` there and terms
without form part, such as those of a gauge fixing.  The weak equation holds point by point, and
its form row is the equation of a path of frames and gradients at `A + b` in the gauge of `γ`, for
the decaying section `(γ, b)` whose fields the path is.  So the defect of `A`, the linearised
operator at `A` and the remainder of second order cancel, as the half-line of points needs.

## Main results

* `FarTopology.InstantonClosed.snd_toPair_frameHessian_add_movingTerm`: the form row of the field.
* `FarTopology.InstantonClosed.deriv_eq_of_isWeakPath`: weak solutions by smooth families.
* `FarTopology.InstantonClosed.formPart_mulField_sub_formPart`: the brackets of the gauge fixing
  have no form part.
* `FarTopology.InstantonClosed.exists_section_equation`: the section and its equation.
* `FarTopology.InstantonClosed.exists_homotopy_section_equation`: for interpolating data.
-/

open Set UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {F : ℝ → OrientedFrame o}
  {G : ℝ → Form M → Form M} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hG : ∀ t b, IsConnection b → IsConnection (G t b))

include hF hG in
/-- **The form row of the field** at a pair `(γ, c)` read in the frame of the time: the velocity of
the density and the field of the equation at `c` with the gauge direction of `γ`. -/
theorem snd_toPair_frameHessian_add_movingTerm (t : ℝ) (w : PairFields (F t)) (a : Fin 3) (x : M) :
    (toPair (frameHessian e (F t) (frameFields e (F t) w) +
        movingTerm e F hF hG t (frameFields e (F t) w))).2 a x =
      deriv (fun s => rootDensity e (F s) x) t • (toPair w).2 a x +
        rootDensity e (F t) x • (pathField e F G t (toPair w).2 a x +
          covDeriv (F t) (toPair w).2 (toPair w).1 a x) := by
  set c := (toPair w).2
  set γ := (toPair w).1
  have hc : IsConnection c := (isSmoothPair_toPair w).2.2
  set w' := formField (F t) c hc
  have h0 := congrFun (congrFun (congrArg Prod.snd
    (toPair_formPart_frameHessian_add_movingTerm F hF hG t hc)) a) x
  simp only [map_add, Prod.snd_add, Pi.add_apply, toPair_formPart] at h0
  have hw' : ∀ x, (w' x).1 0 = 0 ∧ ∀ b : Fin 3, (w' x).1 b.succ = c b x := fun x =>
    ⟨congrFun (congrArg Prod.fst (toPair_formField (e := F t) hc)) x,
      fun b => congrFun (congrFun (congrArg Prod.snd (toPair_formField (e := F t) hc)) b) x⟩
  -- the moving Hessian sees the function by its derivatives
  have key₁ : (toPair (frameHessian e (F t) (frameFields e (F t) w))).2 a x =
      (toPair (frameHessian e (F t) (frameFields e (F t) w'))).2 a x +
        rootDensity e (F t) x • (F t).deriv a γ x := by
    have hq : ∀ v : PairFields (F t),
        (toPair (frameFields e (F t) (extendedHessianEnd isConnection_trivial v))).2 a x =
          rootDensity e (F t) x •
            (starCovCurl (F t) 0 (toPair v).2 a x + covDeriv (F t) 0 (toPair v).1 a x) :=
        fun v => by
      have h : (toPair (extendedHessianEnd (e := F t) isConnection_trivial v)).2 a x =
          (extendedHessian (F t) 0 (toPair v)).2 a x := by rw [toPair_extendedHessianEnd]
      exact (congrArg (rootDensity e (F t) x • ·) h).trans (by simp [extendedHessian, add_comm])
    rw [frameHessian_apply, frameHessian_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply, hq, hq, toPair_formField, ← smul_add, add_assoc]
    congr 2
    have hz : ∀ y : ℍ[ℝ], y + 0 = 0 + 0 + y := fun y => by simp
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact hz _
  -- the field by the bracket
  have key₂ : (toPair (movingTerm e F hF hG t (frameFields e (F t) w))).2 a x =
      (toPair (movingTerm e F hF hG t (frameFields e (F t) w'))).2 a x +
        rootDensity e (F t) x • ⁅c a x, γ x⁆ := by
    have hgr : ∀ (v : PairFields (F t)) b, (toPair v).2 = c →
        (formField e (G t (toPair (mulField _ (contMDiff_slice
          (isSmoothFamily_multipliers F hF).2.2.1 t) (frameFields e (F t) v))).2)
          (hG t _ (isSmoothPair_toPair (e := e) _).2.2) x).1 b.succ =
          G t (matForm (fun x => (e.transition (F t) x)⁻¹) c) b x := fun v b hv => by
      refine (congrFun (congrFun (congrArg Prod.snd (toPair_formField (e := e)
        (hG t _ (isSmoothPair_toPair (e := e) _).2.2))) b) x).trans ?_
      rw [toPair_intoGradient F hF t v, hv]
    have hr := (rootDensity_pos e (F t) x).ne'
    show (movingTerm e F hF hG t (frameFields e (F t) w) x).1 a.succ =
      (movingTerm e F hF hG t (frameFields e (F t) w') x).1 a.succ + _
    simp only [movingTerm, FrameFields.coe_add, Pi.add_apply, mulField_apply,
      Submodule.coe_add, PiLp.add_apply, driftTerm, fromGradient, _root_.add_apply,
      coe_pairMultiplier, Fin.cons_succ, hgr w _ rfl,
      hgr w' _ (congrArg Prod.snd (toPair_formField (e := F t) hc) :), frameFields_apply,
      formPart_apply, coe_formValue, Submodule.coe_smul, PiLp.smul_apply, inverseRoot,
      _root_.smul_apply, ContinuousLinearMap.id_apply, bracketMap_apply, coe_hessianBracket]
    simp [bracketValue, (hw' x).1, (hw' x).2, Ring.lie_def, smul_smul,
      show ∀ b : Fin 3, (w x).1 b.succ = c b x from fun _ => rfl,
      show (w x).1 0 = γ x from rfl]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    match_scalars <;> field_simp
  simp only [map_add, Prod.snd_add, Pi.add_apply]
  rw [key₁, key₂, covDeriv]
  linear_combination (norm := module) h0

omit hF in
/-- **A weak solution by a smooth family of fields solves point by point.** -/
theorem deriv_eq_of_isWeakPath [T2Space M] {n : ℕ} {f : ℝ → Completion (PairFields e)}
    {u r : ℝ → PairFields e} (hu : IsSmoothFamily fun t => ⇑(u t))
    (hf : ∀ t, f t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (r t))
    (h : IsWeakPath toCompletion (movingOrderHessian e F n) 0 f
      fun t => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (u t))
    (t : ℝ) (x : M) :
    deriv (fun s => u s x) t = (r t + frameHessian e (F t) (u t)) x := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set D : PairFields e := FrameFields.mk e.isFrame (fun y => deriv (fun s => u s y) t)
    (contMDiff_slice (contMDiff_timeDeriv hu) t)
  suffices hD : D = r t + frameHessian e (F t) (u t) from
    congrFun (congrArg DFunLike.coe hD) x
  refine ext_inner_right ℝ fun φ => ?_
  obtain ⟨ψ, rfl⟩ := (hT.shiftEquiv ^ n).surjective φ
  have hpair : ∀ v : PairFields e,
      ⟪hT.embed n v, toCompletion ψ⟫ = ⟪v, (hT.shiftEquiv ^ n) ψ⟫ := fun v => by
    rw [toCompletion_apply, SolvableOperator.embed_apply, Completion.inner_coe,
      hT.inner_shiftEquiv_pow]
  have hhess : ⟪hT.embed n (u t), movingOrderHessian e F n t ψ⟫ =
      -⟪frameHessian e (F t) (u t), (hT.shiftEquiv ^ n) ψ⟫ := by
    rw [movingOrderHessian, orderOperator_apply, SolvableOperator.embed_apply,
      Completion.inner_coe, hT.inner_shiftEquiv_pow, LinearEquiv.apply_symm_apply,
      LinearMap.neg_apply, inner_neg_right, inner_frameHessian]
  set φ := (hT.shiftEquiv ^ n) ψ
  have hs : IsSmoothFamily fun s y => ⟪u s y, φ y⟫ :=
    (contDiff_inner (𝕜 := ℝ)).comp_contMDiff
      (hu.prodMk_space (φ.contMDiff.comp contMDiff_snd))
  have h' := hasDerivAt_integral_family (e := e)
    (fun s => (contMDiff_slice hs s).continuous) (contMDiff_timeDeriv hs).continuous
    (fun s y => ((contDiff_time hs y).differentiable (by simp) s).hasDerivAt) t
  have hv : ∀ y, deriv (fun s => ⟪u s y, φ y⟫) t = ⟪D y, φ y⟫ := fun y => by
    rw [(((contDiff_time hu y).differentiable (by simp) t).hasDerivAt.inner ℝ
      (hasDerivAt_const t (φ y))).deriv, inner_zero_right, zero_add]
    rfl
  simp only [hv, ← FrameFields.inner_def] at h'
  have h'' := h ψ t
  simp only [hf, hpair, hhess, Pi.zero_apply, zero_apply, inner_zero_left, sub_zero,
    sub_neg_eq_add] at h''
  rw [inner_add_left]
  exact h'.unique h''

variable [T2Space M] [ConnectedSpace M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **The brackets of the gauge fixing have no form part**: those of the values of the bilinear
maps of `exists_smooth_movingFieldMap`. -/
theorem formPart_mulField_sub_formPart (t : ℝ) (y : PairFields e) :
    formPart (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
      (y - formPart y)) = 0 := by
  refine FrameFields.ext' (funext fun x => Subtype.ext (PiLp.ext fun k => ?_))
  simp only [formPart_apply, FrameFields.coe_sub, Pi.sub_apply, mulField_apply, inverseRoot,
    _root_.smul_apply, ContinuousLinearMap.id_apply, coe_formValue, FrameFields.coe_zero,
    Pi.zero_apply]
  exact Fin.cases (by simp) (fun a => by simp) k

include hF hG in
/-- **The equation of a glued section.**  Where the fields of connections `A` plus the fields `p` of
a decaying section solve weakly the moving equation with the field `Φ` and forcings without form
part, the section solves the equation near `A`. -/
theorem exists_section_equation {R : ℝ} (hFl : ∀ t, t ≤ -R → F t = F (-R))
    (hFr : ∀ t, R ≤ t → F t = F R) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hs : IsSmoothPath A) {p : ℝ → PairFields e} (hp : (fun t => toPair (p t)) ∈ sections e)
    {n : ℕ} {f : ℝ → Completion (PairFields e)}
    (hf : ∀ t, ∃ z : PairFields e, formPart z = 0 ∧
      f t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (z + movingTerm e F hF hG t (frameFields e (F t) (formField (F t) (A t) (hA t)) + p t)))
    (h : IsWeakPath toCompletion (movingOrderHessian e F n) 0 f
      fun t => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (frameFields e (F t) (formField (F t) (A t) (hA t)) + p t)) :
    ∃ v : smoothPaths M, (v : PairPath M) ∈ sections e ∧ pathPairFields e F v = p ∧
      ∀ t a x, deriv (fun s => A s a x) t - pathField e F G t (A t) a x +
        (pathLinearization e F G A (v : PairPath M) t).2 a x -
          (pathRemainder e F G t (A t) ((v : PairPath M) t)).2 a x = 0 := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hp
  have hbf : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => Real.exp (weightExponent (-δ) δ t) • p t := by
    rw [show (fun t => Real.exp (weightExponent (-δ) δ t) • p t) = hb.fieldPath from
      funext fun t => toPair_injective (by rw [hb.toPair_fieldPath, map_smul])]
    exact hb.isBddFieldPath_fieldPath isConnection_trivial
  obtain ⟨v, rfl, hv⟩ := exists_pathPairFields_eq hF hFl hFr hbf
  refine ⟨v, mem_sections_iff.2 ⟨δ, hδ, hv⟩, rfl, fun t a x => ?_⟩
  choose z hz hfz using hf
  set w : ∀ s, PairFields (F s) := fun s => formField (F s) (A s) (hA s) + smoothField (F s) v s
  have hsum : ∀ s, frameFields e (F s) (formField (F s) (A s) (hA s)) + pathPairFields e F v s =
      frameFields e (F s) (w s) := fun s => (map_add _ _ _).symm
  have hw : ∀ s, toPair (w s) = (((v : PairPath M) s).1, A s + ((v : PairPath M) s).2) :=
    fun s => by
    rw [map_add, toPair_formField, toPair_smoothField]
    exact Prod.ext (zero_add _) rfl
  simp only [hsum] at hfz h
  have hu : IsSmoothFamily fun s => ⇑(frameFields e (F s) (w s)) := by
    simp only [← hsum, FrameFields.coe_add]
    exact (isSmoothFamily_movingPiece hF hA hs).add
      ((isSmoothFamily_rootDensity (e := e) F hF).smul (isSmoothFamily_smoothField F v))
  -- the form component of the equation at the point
  have hx := deriv_eq_of_isWeakPath hu hfz h t x
  let L : imaginaryValues →L[ℝ] ℍ[ℝ] :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ).comp imaginaryValues.subtypeL
  have hcomp : HasDerivAt (fun s => L (frameFields e (F s) (w s) x))
      (deriv (fun s => rootDensity e (F s) x) t • (toPair (w t)).2 a x + rootDensity e (F t) x •
        (pathField e F G t (toPair (w t)).2 a x +
          covDeriv (F t) (toPair (w t)).2 (toPair (w t)).1 a x)) t := by
    refine (L.hasFDerivAt.comp_hasDerivAt t
      ((contDiff_time hu x).differentiable (by simp) t).hasDerivAt).congr_deriv ?_
    rw [hx, ← snd_toPair_frameHessian_add_movingTerm hF hG t (w t) a x,
      add_comm (frameHessian e (F t) _), add_assoc]
    show (toPair (z t + (movingTerm e F hF hG t (frameFields e (F t) (w t)) +
      frameHessian e (F t) (frameFields e (F t) (w t))))).2 a x = _
    rw [map_add, Prod.snd_add, Pi.add_apply, Pi.add_apply,
      show (toPair (z t)).2 = (toPair (formPart (z t))).2 by rw [toPair_formPart], hz t]
    simp
  have hval : (fun s => L (frameFields e (F s) (w s) x)) =
      fun s => rootDensity e (F s) x • (A s + ((v : PairPath M) s).2) a x := funext fun s => by
    show rootDensity e (F s) x • (toPair (w s)).2 a x = _
    rw [hw]
  rw [hval, hw] at hcomp
  have hAd := (contDiff_time (hs a) x).differentiable (by simp) t
  have hvd := (contDiff_time (F := fun t => ((v : PairPath M) t).2 a) (v.2.1.2 a) x).differentiable
    (by simp) t
  have hprod := (((contDiff_time (isSmoothFamily_rootDensity (e := e) F hF) x).differentiable
    (by simp) t).hasDerivAt.fun_smul (hAd.fun_add hvd).hasDerivAt)
  refine (deriv_add_eq_pathField_iff (hA t) (isSmoothPair_slice v.2 t) hAd hvd).1 ?_
  have heq := hcomp.unique hprod
  rw [add_comm] at heq
  exact smul_right_injective ℍ[ℝ] (rootDensity_pos e (F t) x).ne' (add_right_cancel heq).symm

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The equation of a glued section of interpolating data**, as the half-line of points needs. -/
theorem exists_homotopy_section_equation (H : Homotopy P π P' π') {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (hs : IsSmoothPath A) {p : ℝ → PairFields e}
    (hp : (fun t => toPair (p t)) ∈ sections e) {n : ℕ} {f : ℝ → Completion (PairFields e)}
    (hf : ∀ t, ∃ z : PairFields e, formPart z = 0 ∧
      f t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (z + movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb) t
          (frameFields e (H.frame t) (formField (H.frame t) (A t) (hA t)) + p t)))
    (h : IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0 f
      fun t => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (frameFields e (H.frame t) (formField (H.frame t) (A t) (hA t)) + p t)) :
    ∃ v : smoothPaths M, (v : PairPath M) ∈ sections e ∧ movingField H v = p ∧
      ∀ t a x, deriv (fun s => A s a x) t - pathField e H.frame H.baseGradient t (A t) a x +
        (H.linearizedOperator A (v : PairPath M) t).2 a x -
          (pathRemainder e H.frame H.baseGradient t (A t) ((v : PairPath M) t)).2 a x = 0 :=
  exists_section_equation (R := 1) H.smooth_frame _
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hA hs hp hf h

end FarTopology.InstantonClosed

end
