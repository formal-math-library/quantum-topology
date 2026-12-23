/-
The derivatives of the field of the moving model of two moving perturbations along a path.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingGradientMaps
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityReading
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionEquation
import Canon.InstantonFloer.Closed.Proofs.Gluing.TwoGradientFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SemilinearRegularity

/-!
# The rows of the model of two moving perturbations

Let the gradients be those of two perturbations moving with the time and a parameter.  At the
fields of a path of connections with ends the forms of the derivative of the field in the position
are minus those of the term of the linearised operator.  The derivative in the parameter is minus
the fields of sections depending linearly on it, which vanish where the data rest.

## Main results

* `FarTopology.InstantonClosed.MovingVelocityModel.orderForms_fderiv_field_of_moving`: the
  position.
* `FarTopology.InstantonClosed.MovingVelocityModel.exists_parameterDirections`: the parameter.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {P' : PerturbationFamily e'} {F : ℝ → OrientedFrame o}
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b} {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {G : X → ℝ → Form M → Form M}
  {hGc : ∀ q t b, IsConnection b → IsConnection (G q t b)} {α : Form M} {hα : IsConnection α}
  {r R : ℝ} {c : ℝ × X → P.Element} {c' : ℝ × X → P'.Element}

-- the fields on the completions unfold slowly
set_option maxHeartbeats 400000 in
/-- **The position**: the forms of the derivative of the field are minus those of the term of the
linearised operator. -/
theorem MovingVelocityModel.orderForms_fderiv_field_of_moving
    (m : MovingVelocityModel e F hF G hGc hα r R)
    (hG : ∀ q t b, IsConnection b → G q t b = P.gradient (c (t, q)) b +
      matForm (cofactorField e' e) (P'.gradient (c' (t, q)) (matForm (e.transition e') b)))
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) (q : X) {A : ℝ → Form M}
    (t : ℝ) (hA : IsConnection (A t)) (hC : IsConnection (densityComponents e F A t))
    (v : PairFields e) :
    orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (formField e (densityComponents e F A t) hC)))
        (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart
        (movingPathTerm P P' F hF (fun s => c (s, q)) (fun s => c' (s, q)) t hA v)) := by
  set hT := trivialScale e
  have hu : formField e (densityComponents e F A t) hC =
      frameFields e (F t) (formField (F t) (A t) hA) := (frameFields_formField (F t) hA).symm
  rw [hu]
  set φ := fun x => m.field (t, (q, x))
  have hd : Differentiable ℝ m.field := m.isTimeMap_field.contDiff.differentiable (by simp)
  have hφ : ∀ x, HasFDerivAt φ ((fderiv ℝ m.field (t, (q, x))).comp
      ((ContinuousLinearMap.inr ℝ ℝ (X × Completion (PairFields e))).comp
        (ContinuousLinearMap.inr ℝ X (Completion (PairFields e))))) x := fun x =>
    (hd _).hasFDerivAt.comp x ((hasFDerivAt_prodMk_right t _).comp x
      (hasFDerivAt_prodMk_right q x))
  have h := fderiv_add_twoGradient_of_values hF (hGc q) (η := fun s => c (s, q))
    (η' := fun s => c' (s, q)) (t := t) (hG q t) hl hr (le_refl 2) (φ := φ)
    (continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt) (fun u => m.field_embed t q u)
    (B := m.gauge t) (m.gauge_embed t) hA v
  rw [(hφ _).fderiv, m.gauge_embed, ← eq_sub_iff_add_eq, ← map_sub] at h
  refine (congrArg (orderForms e (le_refl 2)) h).trans ((orderForms_embed _ _).trans
    (congrArg _ ?_))
  rw [map_sub, map_neg, sub_eq_self]
  exact formPart_mulField_sub_formPart hF t _

-- the fields on the completions unfold slowly
set_option maxHeartbeats 800000 in
/-- **The parameter**: its derivative of the field is minus the fields of sections linear in it,
zero where the data rest. -/
theorem MovingVelocityModel.exists_parameterDirections
    (m : MovingVelocityModel e F hF G hGc hα r R)
    (hG : ∀ q t b, IsConnection b → G q t b = P.gradient (c (t, q)) b +
      matForm (cofactorField e' e) (P'.gradient (c' (t, q)) (matForm (e.transition e') b)))
    (hc : IsTimeMap c) (hc' : IsTimeMap c') {π : P.Element}
    (hrest : ∀ t q, R < |t| → c (t, q) = π ∧ c' (t, q) = 0) (hR : 0 ≤ R)
    (hFe : ∀ t, R ≤ |t| → F t = e) (q : X) {α' β' : Form M} (hα' : IsConnection α')
    (hβ' : IsConnection β') {A : ℝ → Form M} (hA : IsEndPath e α' β' A) :
    ∃ σ : X →ₗ[ℝ] smoothPaths M,
      (∀ dq t, (σ dq : PairPath M) t = (0, -matForm (cofactorField e (F t))
        (P.gradient (fderiv ℝ (fun p => c (t, p)) q dq) (matForm ((F t).transition e) (A t)) +
          matForm (cofactorField e' e) (P'.gradient (fderiv ℝ (fun p => c' (t, p)) q dq)
            (matForm (e.transition e') (matForm ((F t).transition e) (A t))))))) ∧
      (∀ dq, (σ dq : PairPath M) ∈ sections e) ∧
      (∀ dq t, R < |t| → (σ dq : PairPath M) t = 0) ∧
      (∀ dq t (h : IsConnection (densityComponents e F A t)),
        fderiv ℝ m.field (t, (q, (trivialScale e).embed 2
            (formField e (densityComponents e F A t) h))) (0, (dq, 0)) =
          -(trivialScale e).embed 2 (pathPairFields e F (σ dq) t)) ∧
      ∀ dq t (h : IsConnection (densityComponents e F A t)),
        orderForms e (le_refl 2) (fderiv ℝ m.field (t, (q, (trivialScale e).embed 2
            (formField e (densityComponents e F A t) h))) (0, (dq, 0))) =
          -(trivialScale e).embed 2 (formPart (pathPairFields e F (σ dq) t)) := by
  set hT := trivialScale e
  obtain ⟨hl, hr⟩ := constant_rays hR hFe
  have hA₁ : ∀ t, IsConnection (matForm ((F t).transition e) (A t)) := fun t =>
    isConnection_matForm (F t) e (hA.1 t)
  have hcd : ∀ t p, DifferentiableAt ℝ (fun p => c (t, p)) p := fun t p =>
    (hc.contDiff.comp (contDiff_prodMk_right t)).differentiable (by simp) p
  have hc'd : ∀ t p, DifferentiableAt ℝ (fun p => c' (t, p)) p := fun t p =>
    (hc'.contDiff.comp (contDiff_prodMk_right t)).differentiable (by simp) p
  set ρ := fun t => fderiv ℝ (fun p => c (t, p)) q
  set ρ' := fun t => fderiv ℝ (fun p => c' (t, p)) q
  -- the gradients of the derivatives in the frames of the times
  let Y : X →ₗ[ℝ] ℝ → Form M :=
    { toFun := fun dq t => matForm (cofactorField e (F t))
        (P.gradient (ρ t dq) (matForm ((F t).transition e) (A t)) +
          matForm (cofactorField e' e) (P'.gradient (ρ' t dq)
            (matForm (e.transition e') (matForm ((F t).transition e) (A t)))))
      map_add' := fun x y => funext fun t => by
        simp only [Pi.add_apply, map_add, gradient_add_element P _ _ (hA₁ t),
          gradient_add_element P' _ _ (isConnection_matForm e e' (hA₁ t)), matForm_add]
        abel
      map_smul' := fun s x => funext fun t => by
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul,
          gradient_smul_element P _ _ (hA₁ t),
          gradient_smul_element P' _ _ (isConnection_matForm e e' (hA₁ t)), matForm_smul,
          ← smul_add] }
  have hY : ∀ dq t, IsConnection (Y dq t) := fun dq t => isConnection_matForm_cofactor e _
    (isConnection_twoGradient P P' _ _ (hA₁ t))
  have hY0 : ∀ dq t, R < |t| → Y dq t = 0 := fun dq t ht => by
    have h1 : ρ t = 0 := (congrArg (fun f => fderiv ℝ f q)
      (funext fun p => (hrest t p ht).1 : (fun p => c (t, p)) = fun _ => π)).trans
        (fderiv_const_apply π)
    have h2 : ρ' t = 0 := (congrArg (fun f => fderiv ℝ f q)
      (funext fun p => (hrest t p ht).2 : (fun p => c' (t, p)) = fun _ => (0 : P'.Element))).trans
        (fderiv_const_apply 0)
    have h0 : ∀ {f : OrientedFrame o} (Q : PerturbationFamily f) (Z : Form M),
        Q.gradient (0 : Q.Element) Z = 0 := fun Q Z => by
      funext a x
      show ∑' i, (0 : ℝ) • Q.grad i Z a x = 0
      simp
    show matForm _ (P.gradient (ρ t dq) _ + matForm _ (P'.gradient (ρ' t dq) _)) = 0
    simp [h1, h2, h0, matForm_zero_right]
  set p : X → ℝ → PairFields e := fun dq t =>
    -frameFields e (F t) (formField (F t) (Y dq t) (hY dq t))
  have hform : ∀ dq t, formPart (p dq t) = p dq t := fun dq t => by
    simp only [p, map_neg, frameFields_formField (F t) (hY dq t), formPart_formField]
  -- the fields of a path with ends
  have hD : IsEndPath e α' β' (densityComponents e F A) :=
    IsEndPath.densityComponents hF hFe hA hα' hβ'
  have hu := isBddPairPath_sub_of_ends hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 hα' hβ'
    (c := (0 : Form M)) (isConnection_trivial (M := M))
  have hfield : ∀ t, hu.fieldPath t = frameFields e (F t) (formField (F t) (A t) (hA.1 t)) :=
    fun t => toPair_injective (by
      rw [IsBddPairPath.toPair_fieldPath, frameFields_formField, toPair_formField, sub_zero]
      rfl)
  have hder : ∀ {n : ℕ}, 2 ≤ n →
      ∀ {Φ : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e)},
        Differentiable ℝ Φ → (∀ t q u, Φ (t, (q, hT.embed n u)) =
          hT.embed n (movingTerm e F hF (hGc q) t u)) →
        ∀ dq t, fderiv ℝ Φ (t, (q, hT.embed n (hu.fieldPath t))) (0, (dq, 0)) =
          -hT.embed n (p dq t) := fun {n} hn {Φ} hΦ hΦv dq t => by
    rw [hfield, fderiv_parameter_twoGradient_of_values hF hGc (c := fun p => c (t, p))
      (c' := fun p => c' (t, p)) (t := t) (fun p b hb => hG p t b hb) hl hr hn hΦ
      (fun p u => hΦv t p u) (hcd t q) (hc'd t q) (hA.1 t) dq]
    simp only [p, map_neg, neg_neg]
    rfl
  have hgm := hasGradientMaps_of_moving hc hc' hG
  have hp : ∀ dq, IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial) (p dq) := fun dq n j => by
    have hn : 2 ≤ n + 2 := by omega
    obtain ⟨L, T, K, K', hL, hT', hK, hK', hv⟩ := exists_smooth_equationLifts F hF hn hl hr
    obtain ⟨Ψ, hΨt, hΨv⟩ := hgm (n + 2) hn
    obtain ⟨Φ, Λ, hΦ, hΦJ, -, -⟩ := exists_parameterField (hT.embed (n + 2))
      (fun u v => SolvableOperator.scaleMap₂_embed
        (isScaleBounded₂_bracketMap (e := e) isConnection_trivial hn) u v)
      (orderForms_embed hn) hL hT' hK hK' hv hΨt
    have hΦv : ∀ t q u, Φ (t, (q, hT.embed (n + 2) u)) =
        hT.embed (n + 2) (movingTerm e F hF (hGc q) t u) := fun t q u =>
      hΦJ t q u _ (hΨv t q _ (hGc q t _ (isSmoothPair_toPair _).2.2))
    have hΞ := ((hΦ.fderiv.comp ((IsTimeMap.const q).prod IsTimeMap.position)).clmApply
      (IsTimeMap.const ((0 : ℝ), (dq, (0 : Completion (PairFields e)))))).map
        (-(hT.inclusion.comp hT.inclusion))
    have hb := (hu.isBddFieldPath_fieldPath isConnection_trivial (n + 2) j).comp_time
      hΞ.contDiff hΞ.bound
    refine (congrArg (IsBddSmooth j) (funext fun t => ?_)).mp hb
    show -(hT.inclusion (hT.inclusion (fderiv ℝ Φ (t, (q, hT.embed (n + 2) (hu.fieldPath t)))
      (0, (dq, 0))))) = hT.embed n (p dq t)
    rw [hder hn (hΦ.contDiff.differentiable (by simp)) hΦv, map_neg, map_neg, neg_neg,
      hT.inclusion_embed, hT.inclusion_embed]
  -- the weight where they move
  set w := fun t => Real.exp (weightExponent (-1) 1 t) * cutWeight 0 R t
  have hw : ∀ j, IsBddSmooth j w := fun j => isBddSmooth_of_eq_zero j (a := -(R + 2)) (b := R + 2)
    ((contDiff_weightExponent (-1) 1).exp.mul
      (contDiff_of_forall_isBddSmooth (isBddSmooth_cutWeight 0 R)))
    (fun t ht => by
      simp [w, cutWeight, Real.smoothTransition.zero_of_nonpos (x := t + R + 2) (by linarith)])
    fun t ht => by
      simp [w, cutWeight, Real.smoothTransition.zero_of_nonpos (x := R + 2 - t) (by linarith)]
  have hu' : ∀ dq, ∃ u : smoothPaths M, pathPairFields e F u = p dq ∧
      (u : PairPath M) ∈ sections e := fun dq => by
    obtain ⟨u, hu₁, hu₂⟩ := exists_pathPairFields_eq hF hl hr (c := -1) (d := 1) (p := p dq) (by
      intro n j
      refine (congrArg (IsBddSmooth j) (funext fun t => ?_)).mp
        ((hw j).bilinear (hp dq n j) (ContinuousLinearMap.lsmul ℝ ℝ))
      rw [ContinuousLinearMap.lsmul_apply, map_smul]
      rcases lt_or_ge R |t| with ht | ht
      · have h0 : p dq t = 0 := toPair_injective (by
          simp only [p, map_neg, toPair_frameFields, toPair_formField, hY0 dq t ht, map_zero]
          refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;> simp)
        simp [h0]
      · simp [w, cutWeight_of_abs_le (r := 0) (R := R) (t := t) (by linarith), weightLog])
    exact ⟨u, hu₁, mem_sections_iff.2 ⟨1, one_pos, hu₂⟩⟩
  choose u hu₁ hu₂ using hu'
  have hval : ∀ dq t, (u dq : PairPath M) t = (0, -Y dq t) := fun dq t => by
    have h := congrFun (hu₁ dq) t
    simp only [p, ← map_neg, pathPairFields] at h
    have h' := congrArg toPair ((frameFields e (F t)).injective h)
    rw [toPair_smoothField, map_neg, toPair_formField] at h'
    exact h'.trans (by simp)
  let σ : X →ₗ[ℝ] smoothPaths M :=
    { toFun := u
      map_add' := fun x y => Subtype.ext (funext fun t => by
        rw [Submodule.coe_add, Pi.add_apply, hval, hval, hval, map_add]
        simp only [Pi.add_apply, Prod.mk_add_mk, add_zero, neg_add])
      map_smul' := fun s x => Subtype.ext (funext fun t => by
        rw [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, hval, hval, map_smul]
        simp only [Pi.smul_apply, Prod.smul_mk, smul_zero, smul_neg]) }
  have hfd : ∀ dq t (h : IsConnection (densityComponents e F A t)),
      fderiv ℝ m.field (t, (q, hT.embed 2 (formField e (densityComponents e F A t) h)))
        (0, (dq, 0)) = -hT.embed 2 (pathPairFields e F (σ dq) t) := fun dq t h => by
    rw [show σ dq = u dq from rfl, hu₁, ← hder (le_refl 2)
      (m.isTimeMap_field.contDiff.differentiable (by simp)) m.field_embed dq t, hfield,
      show formField e (densityComponents e F A t) h = _ from
        (frameFields_formField (F t) (hA.1 t)).symm]
  refine ⟨σ, fun dq t => hval dq t, hu₂, fun dq t ht => ?_, hfd, fun dq t h => ?_⟩
  · show (u dq : PairPath M) t = 0
    rw [hval, hY0 dq t ht, neg_zero]
    rfl
  · rw [hfd, map_neg, orderForms_embed, show σ dq = u dq from rfl, hu₁]

end FarTopology.InstantonClosed

end
