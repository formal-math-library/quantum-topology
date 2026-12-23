/-
The equations of the two solutions of a composite in the form of two moving perturbations.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeInverse

/-!
# Unique solvability along the solutions of a composite

Along a path the term of interpolating data is that of two moving perturbations, and so is that of
reversed data moved to the fields of the first frame, as both belong to the same operators.  So
along the two solutions of a pair of regular data without kernel the equations with these terms
have one bounded solution for every bounded right hand side, and on long necks paths near the
spliced one have framings without unknowns and equations.

* `FarTopology.InstantonClosed.movingPathTerm_eq_homotopyTerm`,
  `FarTopology.InstantonClosed.movingPathTerm_eq_conj_homotopyTerm`: the terms.
* `FarTopology.InstantonClosed.existsUnique_isWeakPath_movingPathTerm`,
  `FarTopology.InstantonClosed.existsUnique_isWeakPath_movingPathTerm_reversed`: the solvability.
* `FarTopology.InstantonClosed.exists_radius_solvable_composite_of_isRegular`: the equations.
* `FarTopology.InstantonClosed.exists_radius_isPathFraming_composite_of_isRegular`: the framings.
-/

open Set Filter Module Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [T2Space M] in
/-- A moving equation read through the fields of another frame has the conjugate term. -/
theorem Cylinder.IsMovingOperator.changeFields {F : ℝ → OrientedFrame o}
    {X : ℝ → End ℝ (PairFields e')}
    {D : PairPath M → PairPath M} (h : IsMovingOperator e' F X D) :
    IsMovingOperator e F (fun t => (frameFields e e').toLinearEquiv.conj (X t)) D := fun u t => by
  obtain ⟨w, hw, hd⟩ := h u t
  refine ⟨w, hw, fun φ => ?_⟩
  have hp : ∀ s, pathPairFields e F u s = frameFields e e' (pathPairFields e' F u s) := fun s => by
    show frameFields e (F s) _ = frameFields e e' (frameFields e' (F s) _)
    rw [frameFields_frameFields]
  obtain ⟨ψ, rfl⟩ := (frameFields e e').surjective φ
  refine (hd ψ).congr_of_eventuallyEq (.of_forall fun s => ?_) |>.congr_deriv ?_
  · simp only [hp, LinearIsometryEquiv.inner_map_map]
  · rw [hp t, frameHessian_frameFields, ← frameFields_frameFields e e' (F t),
      LinearEquiv.conj_apply_apply]
    simp only [LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.toLinearEquiv_symm,
      LinearIsometryEquiv.symm_apply_apply, ← map_sub, ← map_add,
      LinearIsometryEquiv.inner_map_map]

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element}

/-- **The term of interpolating data** is that of its two moving perturbations. -/
theorem movingPathTerm_eq_homotopyTerm (H : Homotopy P π P' π') {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (t : ℝ) :
    movingPathTerm P P' H.frame H.smooth_frame
      (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
      (fun s => Real.smoothTransition s • π') t (hA t) = homotopyTerm H t (hA t) := by
  have h := isMovingOperator_linearizedOperator H hA
  rw [show H.linearizedOperator A = pathOperator (fun t => H.operatorAt t (A t)) fun _ => 0 from
    funext fun u => funext fun s => by
      simp [Homotopy.linearizedOperator, pathOperator, deformedOperator, sub_eq_add_neg]] at h
  have h' := isMovingOperator_pathLinearization P P' H.frame H.smooth_frame
    (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
    (fun s => Real.smoothTransition s • π') (G := H.baseGradient)
    (fun s B hB => baseGradient_eq H s hB) hA
  rw [← pathOperator_pathOperatorAt_zero] at h'
  exact h'.term_eq h (.of_forall fun _ => rfl) fun v _ => rfl

omit [CompactSpace M] [T2Space M] in
/-- The gradients of reversed data are those of two perturbations. -/
theorem reversedGradient_eq_twoGradient (K : Homotopy P' π' P π) (t : ℝ) {B : Form M}
    (hB : IsConnection B) :
    reversedGradient K t B = P.gradient (Real.smoothTransition t • π) B +
      matForm (cofactorField e' e)
        (P'.gradient ((1 - Real.smoothTransition t) • π' + coeffElement K t)
          (matForm (e.transition e') B)) := by
  rw [reversedGradient, ← cofactorField_eq_inv_det_smul,
    baseGradient_eq K _ (isConnection_matForm e e' hB), matForm_transition_symm, matForm_add,
    matForm_cofactorField_symm, add_comm]

/-- **The term of reversed data moved to the first frame** is that of its two moving
perturbations. -/
theorem movingPathTerm_eq_conj_homotopyTerm (K : Homotopy P' π' P π) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (t : ℝ) :
    movingPathTerm P P' K.frame (isSmoothFamily_reversedFrame K)
      (fun s => Real.smoothTransition s • π)
      (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) t (hA t) =
      (frameFields e e').toLinearEquiv.conj (homotopyTerm K t (hA t)) := by
  have h := (isMovingOperator_linearizedOperator K hA).changeFields (e := e)
  rw [show K.linearizedOperator A = pathOperator (fun t => K.operatorAt t (A t)) fun _ => 0 from
    funext fun u => funext fun s => by
      simp [Homotopy.linearizedOperator, pathOperator, deformedOperator, sub_eq_add_neg]] at h
  have h' := isMovingOperator_pathLinearization P P' K.frame (isSmoothFamily_reversedFrame K)
    (fun s => Real.smoothTransition s • π)
    (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) (G := reversedGradient K)
    (fun s B hB => reversedGradient_eq_twoGradient K s hB) hA
  rw [← pathOperator_pathOperatorAt_zero] at h'
  exact h'.term_eq h (.of_forall fun _ => rfl) fun v _ => pathOperatorAt_reversed K t (A t) v

omit [T2Space M] in
/-- A path of extensions of conjugate terms is the conjugate of that of the terms. -/
theorem eq_comp_completionConj_of_coe {X : ℝ → End ℝ (PairFields e')}
    (B₀ : ℝ →ᵇ (Completion (PairFields e') →L[ℝ] Completion (PairFields e')))
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (hB₀ : ∀ t (v : PairFields e'), B₀ t (v : Completion (PairFields e')) =
      (X t v : Completion (PairFields e')))
    (hB : ∀ t (u : PairFields e), B t (u : Completion (PairFields e)) =
      (((frameFields e e').toLinearEquiv.conj (X t) u : PairFields e) :
        Completion (PairFields e))) :
    B = B₀.comp _ (completionConj e e').lipschitz :=
  BoundedContinuousFunction.ext fun t => ContinuousLinearMap.coeFn_injective (eq_of_forall_coe
    (B t).continuous ((completionConj e e' (B₀ t)).continuous) fun u => by
      obtain ⟨w, rfl⟩ := (frameFields e e').surjective u
      rw [hB]
      show _ = completionConj e e' (B₀ t) _
      rw [completionConj_apply, ← completionCongr_coe, LinearIsometryEquiv.symm_apply_apply,
        hB₀, completionCongr_coe, LinearEquiv.conj_apply_apply]
      simp)

variable [ConnectedSpace M] {δ δ' : ℝ}

/-- Along a solution without kernel of regular data the equation with the term of its two moving
perturbations is uniquely solvable. -/
theorem existsUnique_isWeakPath_movingPathTerm (H : Homotopy P π P' π')
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hreg : H.IsRegular) {α β : Form M} {A : ℝ → Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hflow : H.IsFlowLine α β A)
    (hker : ∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0)
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (hB : IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' H.frame
      H.smooth_frame (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
      (fun s => Real.smoothTransition s • π') t (hflow.1 t)) B)
    (f : ℝ →ᵇ Completion (PairFields e)) : ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v := by
  obtain ⟨B₀, hB₀, h0⟩ := exists_orderZeroInverse H hM hα hβ hδ hδ' hreg hflow hker
  obtain rfl : B = B₀ := BoundedContinuousFunction.ext fun t =>
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (B t).continuous (B₀ t).continuous
      fun u => by rw [hB.apply_coe, hB₀, movingPathTerm_eq_homotopyTerm H hflow.1])
  exact h0 f

/-- Along a solution without kernel of regular reversed data, moved by a gauge transformation, the
equation in the fields of the first frame is uniquely solvable. -/
theorem existsUnique_isWeakPath_movingPathTerm_reversed (K : Homotopy P' π' P π)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hreg : K.IsRegular) {α β : Form M} {A : ℝ → Form M}
    (hα : α ∈ criticalSet P' π' ∧ IsIrreducible e' α)
    (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β) (hflow : K.IsFlowLine α β A)
    (hker : ∀ u ∈ sections e', K.linearizedOperator A u = 0 → u = 0)
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (hB : IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' K.frame
      (isSmoothFamily_reversedFrame K) (fun s => Real.smoothTransition s • π)
      (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) t (hflow.1 t)) B)
    (f : ℝ →ᵇ Completion (PairFields e)) : ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e K.frame) B f v := by
  obtain ⟨B₀, hB₀, h0⟩ := exists_orderZeroInverse K hM hα hβ hδ' hδ hreg hflow hker
  obtain rfl := eq_comp_completionConj_of_coe B₀ B hB₀ fun t u => by
    rw [hB.apply_coe, movingPathTerm_eq_conj_homotopyTerm K hflow.1]
  exact existsUnique_isWeakPath_movingCongr K.frame B₀ h0 f

variable (H : Homotopy P π P' π') (K : Homotopy P' π' P π) (d : OrientationData P π)
  (d' : OrientationData P' π') {a z : IrreducibleCriticalClass P π}
  {b : IrreducibleCriticalClass P' π'} {L L' : ℝ → Form M} {h k : M → ℍ[ℝ]}

/-- The equations along the two solutions of a pair of regular data are uniquely solvable: the
inputs of the glued inverse near the spliced pair. -/
theorem existsUnique_compositePieces
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hregH : H.IsRegular) (hregK : K.IsRegular)
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b)
    (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z) :
    (∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' H.frame
        H.smooth_frame (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
        (fun s => Real.smoothTransition s • π') t (hL.2.1.1 t)) B →
      ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v) ∧
      ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' K.frame
        (isSmoothFamily_reversedFrame K) (fun s => Real.smoothTransition s • π)
        (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) t
        ((isEndPath_movedSolution H K d d' hL hL').1 t)) B →
      ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e K.frame) B f v := by
  have hb := rep_mem_criticalSet d' b
  have hbh := gaugeTransform_mem_criticalSet P' π' hL.1 hb
  have hbi := isIrreducible_gaugeTransform (isIrreducible_rep d' b) hL.1
  have hkh := mul_mem_gaugeGroup hL'.1 hL.1
  have hflow := homotopy_isFlowLine_gaugeTransform K hL.1 hb.1
    (isConnection_gaugeTransform e hL'.1 (isConnection_rep d z)) hL'.2.1
  rw [← gaugeTransform_mul e hL'.1 hL.1] at hflow
  exact ⟨fun B hB => existsUnique_isWeakPath_movingPathTerm H hM hδ hδ' hregH
      ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩ ⟨hbh, hbi⟩ hL.2.1 hL.2.2 B hB,
    fun B hB => existsUnique_isWeakPath_movingPathTerm_reversed K hM hδ hδ' hregK ⟨hbh, hbi⟩
      ⟨gaugeTransform_mem_criticalSet P π hkh (rep_mem_criticalSet d z),
        isIrreducible_gaugeTransform (isIrreducible_rep d z) hkh⟩ hflow
      (kernel_gaugeTransform_eq_zero K hL.1 hL'.2.1.1 hL'.2.2) B hB⟩

/-- **The equations of long necks near a spliced pair of regular data** are uniformly solvable. -/
theorem exists_radius_solvable_composite_of_isRegular
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hregH : H.IsRegular) (hregK : K.IsRegular)
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b)
    (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z) :
    ∃ c, 0 ≤ c ∧ ∃ ρ > 0, ∀ᶠ T in atTop, ∀ (hT : 1 ≤ T) (C : ℝ → Form M)
      (hC : ∀ t, IsConnection (C t)),
      (∀ t i x, ‖C t i x - compositePath K d' b h L L' T t i x‖ ≤ ρ) →
      ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' (compositeFrame H K T)
          (isSmoothFamily_compositeFrame H K (fun _ ht => if_pos ht)
            (fun _ hs => compositeFrame_of_nonneg H K hT hs) hT)
          (fun s => (1 - Real.smoothTransition (s + T) + Real.smoothTransition (s - T)) • π +
            coeffElement H (s + T))
          (fun s => (Real.smoothTransition (s + T) - Real.smoothTransition (s - T)) • π' +
            coeffElement K (s - T)) t (hC t)) B →
        (∀ v : ℝ →ᵇ Completion (PairFields e), IsWeakPath toCompletion
          (Cylinder.movingHessian e (compositeFrame H K T)) B 0 v → v = 0) ∧
        ∀ f : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
          IsWeakPath toCompletion (Cylinder.movingHessian e (compositeFrame H K T)) B f v ∧
            ‖v‖ ≤ c * ‖f‖ :=
  (existsUnique_compositePieces H K d d' hM hδ hδ' hregH hregK hL hL').elim
    (exists_radius_solvable_composite H K d d' hL hL')

/-- **Framings near a spliced pair of regular data**: hnear of
`eventually_isRigidSign_composite`. -/
theorem exists_radius_isPathFraming_composite_of_isRegular
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ')
    (hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c)
    (hregH : H.IsRegular) (hregK : K.IsRegular)
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b)
    (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z) :
    ∃ ρ > 0, ∀ᶠ T in atTop, ∀ q ∈ criticalSet P π, ∀ C, IsEndPath e (d.rep a) q C →
      (∀ t i x, ‖C t i x - compositePath K d' b h L L' T t i x‖ ≤ ρ) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => pathOperatorAt e (compositeFrame H K T)
          (concatGradient H K T) t (C t)) c :=
  (existsUnique_compositePieces H K d d' hM hδ hδ' hregH hregK hL hL').elim
    (exists_radius_isPathFraming_composite H K d d' hnd hL hL')

end FarTopology.InstantonClosed

end
