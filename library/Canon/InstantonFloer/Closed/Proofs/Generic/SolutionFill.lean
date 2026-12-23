/-
The derivative of the moving model at a solution of interpolating data: Fredholm and filled.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingFill
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionModelData
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositePieceUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingRays
import Canon.InstantonFloer.Closed.Proofs.Grading.CompositeValue

/-!
# The fill at a solution between two frames

Interpolating data rest at the first frame before the time `0` and at the second from the time
`1`.  Read in the fields of the first frame the late end is the end of the second data moved by
the isometry, so it has end operators with small weights at a non-degenerate critical point, and
the forms there are reached by a shifted Hessian of the second data.  So the derivative of the
moving model at a reading of a solution is Fredholm, and a closed subspace with it, the directions
and the free rows is everything where the linearised equation has weighted solutions.

## Main results

* `FarTopology.InstantonClosed.exists_isEndOperator_shiftedRest_moved`: the late end.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.isFredholm_fderiv_solution`: Fredholm.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.eq_top_of_solutionDirections`: the fill.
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

omit [T2Space M] [ConnectedSpace M] in
/-- The forms of fields commute with the change of frame. -/
theorem formPart_frameFields_comm (f : OrientedFrame o) (u : PairFields f) :
    formPart (frameFields e f u) = frameFields e f (formPart u) :=
  toPair_injective <| by
    simp only [toPair_formPart, toPair_frameFields]
    exact Prod.ext (funext fun x => by simp) rfl

omit [T2Space M] [ConnectedSpace M] in
variable (e e') in
/-- The reflection in the functions commutes with the change of frame. -/
theorem completionConj_reflection :
    completionConj e e' ((2 : ℝ) • (isJetBounded_formPart (e := e')).extension -
        ContinuousLinearMap.id ℝ (Completion (PairFields e'))) =
      (2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
        ContinuousLinearMap.id ℝ (Completion (PairFields e)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  | ih u =>
    obtain ⟨w, rfl⟩ := (frameFields e e').surjective u
    rw [completionConj_apply, ← completionCongr_coe, LinearIsometryEquiv.symm_apply_apply]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
      IsJetBounded.extension_coe, completionCongr_coe, formPart_frameFields_comm]

omit [ConnectedSpace M] in
variable (e) in
/-- **The late end in order zero**: where the frame rests at the second one, an end with an
injective shifted Hessian gives the moved term less the rate times the reflection an end
operator. -/
theorem exists_isEndOperator_shiftedRest_moved {P' : PerturbationFamily e'} {π' : P'.Element}
    {F : ℝ → OrientedFrame o} {t : ℝ} (ht : F t = e') {c : Form M} (hc : IsConnection c)
    (hnd : IsNondegenerate P' π' c) {s : ℝ}
    (hinj : Function.Injective (shiftedHessianEnd P' π' hc (-s) s)) :
    ∃ G, IsEndOperator toCompletion (Cylinder.movingHessian e F t)
      (movedTerm e e' isConnection_trivial (endTerm P' π' hc) + (-s) •
        ((2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
          ContinuousLinearMap.id ℝ (Completion (PairFields e)))) G := by
  obtain ⟨G₀, hG₀⟩ := exists_isEndOperator_shiftedRest e' (F := fun _ => e') (t := t) rfl hc hnd
    hinj
  rw [Cylinder.movingHessian, frameHessian_self] at hG₀
  obtain ⟨G, hG⟩ := exists_isEndOperator_movingHessian e e' isConnection_trivial ht hG₀
  refine ⟨G, ?_⟩
  rwa [movedTerm_trivial, map_add, map_smul, completionConj_reflection, ← movedTerm_trivial] at hG

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element}

/-- **The term at a solution with its ends**, written with the two moving perturbations. -/
theorem exists_solutionPath (H : Homotopy P π P' π') {a : lp (fun _ : ℕ => P.Element) 1}
    {α β : Form M} {A : ℝ → Form M} (hA : (withPath H a).IsFlowLine α β A) (hα : IsConnection α)
    (hβ : IsConnection β) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' H.frame H.smooth_frame
        (fun s => (1 - Real.smoothTransition s) • π + coeffElement (withPath H a) s)
        (fun s => Real.smoothTransition s • π') t (hA.1 t)) B ∧
      Tendsto B atBot (𝓝 (endTerm P π hα)) ∧
      Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial (endTerm P' π' hβ))) := by
  refine (exists_homotopyPath (withPath H a) α β hA hα hβ).imp fun B hB => ?_
  obtain ⟨C, κ, -, hB, -, -, hm, hp⟩ := hB
  refine ⟨?_, hm, hp⟩
  convert hB using 1
  exact funext (movingPathTerm_eq_homotopyTerm (withPath H a) hA.1)

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Before the time `0` the gradient is that of the first perturbation. -/
theorem baseGradient_of_neg (H : Homotopy P π P' π') {t : ℝ} (ht : t ≤ 0) :
    H.baseGradient t = P.gradient π := by
  funext B i x
  have hc := coeff_eq_zero_of_notMem_Ioo H (t := t) fun h => not_le.2 h.1 ht
  simp [Homotopy.baseGradient, Real.smoothTransition.zero_of_nonpos ht, hc]

namespace MovingVelocityModel.Reads

variable {H : Homotopy P π P' π'} {a : lp (fun _ : ℕ => P.Element) 1} {α α₀ β : Form M}
  {A : ℝ → Form M} (hA : (withPath H a).IsFlowLine α β A) (hβ : IsConnection β)
  (hαn : IsNondegenerate P π α₀) {hα₀ : IsConnection α₀} {r : ℝ}
  {m : MovingVelocityModel e H.frame H.smooth_frame
    (fun q : lp (fun _ : ℕ => P.Element) 1 => (withPath H q).baseGradient)
    (fun q t _ hb => isConnection_baseGradient (withPath H q) t hb) hα₀ r 1}
  {w : Completion (PairFields e) × velocityPairs e H.frame m.primitive}
  (hr0 : 0 < r) (h₂ : Function.Injective (shiftedHessianEnd P π hα₀ (2 * r) 0))
  (hinjm : Function.Injective (shiftedHessianEnd P π hα₀ r (-r)))
  (hβn : IsNondegenerate P' π' β)
  (hinjp : Function.Injective (shiftedHessianEnd P' π' hβ (-r) r))
  (hC : IsEndPath e α₀ (fun i x => rootDensity e e' x • β i x)
    (densityComponents e H.frame A))
  (hw : m.Reads (densityComponents e H.frame A) hC.1 w) (hαα : α = α₀)

include hA hβ hαn hr0 h₂ hinjm hβn hinjp hC hw hαα in
/-- **The derivative at a reading of a solution is Fredholm** for a small weight. -/
theorem isFredholm_fderiv_solution :
    ((fderiv ℝ m.map (a, w)).comp (ContinuousLinearMap.inr ℝ (lp (fun _ : ℕ => P.Element) 1)
      (Completion (PairFields e) × velocityPairs e H.frame m.primitive))).IsFredholm := by
  subst hαα
  have hrest := frame_rays_of_one_le (H := H) (le_refl (1 : ℝ))
  refine (exists_solutionPath H hA hα₀ hβ).elim fun B hB => ?_
  have hm' := exists_isEndOperator_shiftedRest e (F := H.frame) (t := -1)
    (H.frame_left (-1) (by norm_num)) hα₀ hαn (s := -r) (by simpa using hinjm)
  rw [neg_neg] at hm'
  refine hm'.elim fun Gm hGm => (exists_isEndOperator_shiftedRest_moved e (F := H.frame)
    (H.frame_right 1 le_rfl) hβ hβn hinjp).elim fun Gp hGp => ?_
  refine (bijective_earlyRow (m := m) (q := a) (P := P) (π := π)
    (fun t ht => H.frame_left t (by linarith)) hrest.2
    (fun t ht => baseGradient_of_neg (withPath H a) (by linarith)) hαn h₂ hC
    (isConnection_rootDensity_smul e' hβ) hw).elim fun D₂ hD₂ => ?_
  exact isFredholm_fderiv (m := m) (q := a) (Pl := P) (P' := P')
    (η := fun s => (1 - Real.smoothTransition s) • π + coeffElement (withPath H a) s)
    (η' := fun s => Real.smoothTransition s • π') hrest.1 hrest.2
    (fun t b hb => baseGradient_eq (withPath H a) t hb) hw hB.1 hB.2.1 hB.2.2 hGm hGp
    zero_le_one hr0 hD₂.1 hD₂.2

include hA hβ hαn hr0 h₂ hinjm hβn hinjp hC hw hαα in
/-- **The fill at a solution**: where the linearised equation with the directions of `S` has
weighted solutions, a closed subspace with the derivative in these directions and in the unknown
and with the free rows is everything. -/
theorem eq_top_of_solutionDirections
    (hvel : Tendsto (pairVelocity e H.frame m.primitive w.2) atTop (𝓝 0) ∧
      Tendsto (pairVelocity e H.frame m.primitive w.2) atBot (𝓝 0))
    {p : ℝ} (hsurj : Function.Surjective (shiftedHessianEnd P' π' hβ p 0))
    {σ : lp (fun _ : ℕ => P.Element) 1 →ₗ[ℝ] smoothPaths M}
    (hσ : ∀ q, (∀ t, t ∉ Icc (0 : ℝ) 1 → (σ q : PairPath M) t = 0) ∧
      ∀ t, (σ q : PairPath M) t = (0, -matForm (cofactorField e (H.frame t))
        (P.gradient (coefficientPath P q t) (matForm ((H.frame t).transition e) (A t)))))
    {S : Submodule ℝ (lp (fun _ : ℕ => P.Element) 1)} {s : ℝ} (hrs : r ≤ s)
    (hsol : ∀ g : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (g : PairPath M) t) →
      ∃ v ∈ S.map σ, ∃ u : smoothPaths M,
        IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) ∧
          ∀ t, (pathLinearization e H.frame (withPath H a).baseGradient A u t).2 +
            ((v : PairPath M) t).2 = ((g : PairPath M) t).2)
    {W : Submodule ℝ (FieldPaths e × Completion (PairFields e))}
    (hW : IsClosed (W : Set (FieldPaths e × Completion (PairFields e))))
    (hrange : ∀ dq ∈ S, ∀ d, fderiv ℝ m.map (a, w) (dq, d) ∈ W) (hfree : freeRows e ≤ W) :
    W = ⊤ := by
  subst hαα
  have hrest := frame_rays_of_one_le (H := H) (le_refl (1 : ℝ))
  have hl := hrest.1
  have hr := hrest.2
  have hfun : ∀ f : FieldPaths e, (∀ t, orderForms e (le_refl 2) (f t) = 0) → (f, 0) ∈ W :=
    fun f hf => hfree ⟨hf, rfl⟩
  -- the limits of the term of the velocity
  refine (exists_solutionPath H hA hα₀ hβ).elim fun B hB => ?_
  have hm' := exists_isEndOperator_shiftedRest e (F := H.frame) (t := -1)
    (H.frame_left (-1) (by norm_num)) hα₀ hαn (s := -r) (by simpa using hinjm)
  rw [neg_neg] at hm'
  refine hm'.elim fun Gm hGm => (exists_isEndOperator_shiftedRest_moved e (F := H.frame)
    (H.frame_right 1 le_rfl) hβ hβn hinjp).elim fun Gp hGp => ?_
  refine (bijective_earlyRow (m := m) (q := a) (P := P) (π := π)
    (fun t ht => H.frame_left t (by linarith)) hr
    (fun t ht => baseGradient_of_neg (withPath H a) (by linarith)) hαn h₂ hC
    (isConnection_rootDensity_smul e' hβ) hw).elim fun D₂ hD₂ => ?_
  refine (exists_rowTerms m.isTimeMap_forcing a
    (BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e H.frame m.primitive w.2)
    (pairVelocity e H.frame m.primitive w.2)).elim fun N hK => hK.elim fun _ hN => ?_
  refine (exists_velocityLimits (m := m) (q := a) (Pl := P) (P' := P')
    (η := fun s => (1 - Real.smoothTransition s) • π + coeffElement (withPath H a) s)
    (η' := fun s => Real.smoothTransition s • π') hl hr
    (fun t b hb => baseGradient_eq (withPath H a) t hb) hw hB.1 hB.2.1 hB.2.2 hGm hGp hα₀
    (isConnection_rootDensity_smul e' hβ) hC
    (fun s t hs ht => (baseGradient_of_neg (withPath H a) (by linarith)).trans
      (baseGradient_of_neg (withPath H a) (by linarith)).symm)
    (fun s t hs ht => ((baseGradient_eq_of_rays (withPath H a)).1 s hs.le).trans
      ((baseGradient_eq_of_rays (withPath H a)).1 t ht.le).symm) hN.1).elim
    fun Nm h => h.elim fun Np hlim => ?_
  refine m.eq_top_of_targets zero_le_one hl hr hr0 a w hvel.1 hvel.2 hN.1 hlim.2.1 hlim.1
    hlim.2.2.2 hlim.2.2.1 (fun y => (hD₂.1.2 y).imp fun x hx => (hD₂.2 x 0).trans hx) hW
    (by rintro _ ⟨d, rfl⟩; exact hrange 0 S.zero_mem d) hfun fun χ hχ hc u₀ hu₀ => ?_
  -- the bumps of forms
  refine m.exists_formTarget_mem a w hw hl hr (H.frame_left (-1) (by norm_num)) hr0 hrs
    hvel.1 hvel.2 (fun t v => orderForms_fderiv_field_solution H m le_rfl t (hA.1 t) v)
    (σ := σ) (fun dq t => (orderForms_fderiv_field_sequence H m t (hA.1 t) ((hσ dq).2 t)).trans
      (map_neg _ _))
    (fun dq => (eventually_lt_atBot 0).mono fun t ht =>
      (hσ dq).1 t fun h => ht.not_ge h.1)
    (isMovingOperator_linearizedOperator (withPath H a) hA.1) (fun g hg => ?_)
    (P := (trivialScale e).embed 2
      (formField e _ (isConnection_rootDensity_smul e' hβ)))
    ((tendsto_point hC hα₀ (isConnection_rootDensity_smul e' hβ) hw).2.congr fun t => ?_)
    (fun u hu => ?_) hW hrange hfun hχ hc hu₀
  · obtain ⟨v, ⟨dq, hdq, rfl⟩, u, hu, h⟩ := hsol g hg
    exact ⟨dq, hdq, u, hu, fun t => by
      rw [← h t, ← pathLinearization_homotopy (withPath H a) A]; rfl⟩
  · exact m.inclusion_point_eq w hw t
  · -- the forms at the late end
    have h2 : H.frame (1 + 1) = e' := H.frame_right _ (by norm_num)
    obtain ⟨u', rfl⟩ := (frameFields e e').surjective u
    obtain ⟨v, hv⟩ := hsurj u'
    refine ⟨frameFields e e' v, ?_⟩
    have hder := orderForms_fderiv_field_solution H m le_rfl (1 + 1) (a := a) (A := fun _ => β) hβ
      (frameFields e e' v)
    simp only [h2] at hder
    rw [map_add, hder, orderHessian_embed, H.frame_right 1 le_rfl, orderForms_embed, ← map_add,
      homotopyTerm_late (withPath H a) (by norm_num) hβ, frameHessian_apply,
      LinearIsometryEquiv.symm_apply_apply]
    refine congrArg _ ?_
    rw [← hu, formPart_frameFields_comm e', formPart_frameFields_comm, ← hv, map_neg,
      formPart_frameFields_comm, shiftedHessianEnd]
    refine toPair_injective ?_
    simp [toPair_formPart, toPair_frameFields, functionEnd]

end MovingVelocityModel.Reads

end FarTopology.InstantonClosed

end
