/-
The data of the regularity model at a solution of interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.GradientPath
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingDirections
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityMap
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionOnto
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingGradient
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionEquation
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionPieceInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.PathAnnihilator

/-!
# The data of the model at a solution

At a solution of interpolating data with the path of a sequence added the field of the model has
for derivative in the position minus the term beside the moving Hessian, and in the sequence minus
the fields of a path of forms: the moved gradients of the added perturbations, which live in the
times in `[0, 1]`.  At a solution irreducible at a time in `(0, 1)` these paths separate the paths
of forms orthogonal to the range, and a damping gives the equation gaps at both ends.

## Main results

* `FarTopology.InstantonClosed.MovingVelocityModel.orderForms_fderiv_field_position`: the position.
* `FarTopology.InstantonClosed.orderForms_fderiv_field_solution`: it is the linearised equation.
* `FarTopology.InstantonClosed.exists_solutionDirections`: the paths of the directions.
* `FarTopology.InstantonClosed.orderForms_fderiv_field_sequence`: the sequence.
* `FarTopology.InstantonClosed.eq_zero_of_orthogonal_solutionDirections`: they separate.
* `FarTopology.InstantonClosed.exists_solutionDampedData`: the damped equation.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A derivative along the last factor of a map known there on a dense set. -/
theorem fderiv_apply_snd_snd_eq_of_denseRange {Q X Y S : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℝ × (Q × X) → Y} (hf : Differentiable ℝ f) {g : X → Y}
    (hg : Differentiable ℝ g) {E : S → X} (hE : DenseRange E) {t : ℝ} {q : Q}
    (h : ∀ u, f (t, (q, E u)) = g (E u)) (x v : X) :
    fderiv ℝ f (t, (q, x)) (0, (0, v)) = fderiv ℝ g x v := by
  have heq : (fun y => f (t, (q, y))) = g := funext fun y =>
    hE.induction_on y (isClosed_eq (hf.continuous.comp (by fun_prop)) hg.continuous) h
  have hd : HasFDerivAt (fun y : X => (t, (q, y))) ((0 : X →L[ℝ] ℝ).prod
      ((0 : X →L[ℝ] Q).prod (ContinuousLinearMap.id ℝ X))) x :=
    (hasFDerivAt_const t x).prodMk ((hasFDerivAt_const q x).prodMk (hasFDerivAt_id x))
  have h' := (hf (t, (q, x))).hasFDerivAt.comp x hd
  rw [show (f ∘ fun y => (t, (q, y))) = g from heq] at h'
  rw [h'.fderiv]
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- **The derivative of the field of a model in the position**, in the forms: at a form the drift,
the brackets and the moved derivative of the gradient. -/
theorem MovingVelocityModel.orderForms_fderiv_field_position {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : ℝ → OrientedFrame o}
    {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
    {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
    {α : Form M} {hα : IsConnection α} {r R : ℝ} (m : MovingVelocityModel e F hF G hG hα r R)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {t : ℝ} {q : X}
    {Ψ : Completion (PairFields e) → Completion (PairFields e)} (hΨd : Differentiable ℝ Ψ)
    (hΨ : ∀ u (h : IsConnection (G q t (toPair u).2)), Ψ ((trivialScale e).embed 2 u) =
      (trivialScale e).embed 2 (formField e (G q t (toPair u).2) h))
    {b : Form M} (hb : IsConnection b) (v w : PairFields e)
    (hw : fderiv ℝ Ψ ((trivialScale e).embed 2
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t)
          (formField e b hb)))
        ((trivialScale e).embed 2
          (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) v)) =
      (trivialScale e).embed 2 w) :
    orderForms e (le_refl 2)
        (fderiv ℝ m.field (t, (q, (trivialScale e).embed 2 (formField e b hb)))
          (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (formPart
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) v +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
            (bracketMap (formField e b hb) v) +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t) w)) := by
  obtain ⟨L, T, K, K', -, -, -, -, hv⟩ := exists_smooth_equationLifts F hF (le_refl 2) hl hr
  let B := SolvableOperator.scaleMap₂
    (isScaleBounded₂_bracketMap (e := e) isConnection_trivial (le_refl 2))
  obtain ⟨h0, h1⟩ := lowerOrderField_values (Ψ := fun _ => Ψ) ((trivialScale e).embed 2)
    (B := B) (f := orderForms e (le_refl 2)) (q := bracketMap) (p := formPart)
    (fun u v => SolvableOperator.scaleMap₂_embed _ u v) (orderForms_embed (le_refl 2))
    (t := t) (fun u => (hv t u).1) (fun u => (hv t u).2.1) (fun u => (hv t u).2.2.1)
    (fun u => (hv t u).2.2.2) hΨd
  have hval := fderiv_apply_snd_snd_eq_of_denseRange
    (m.isTimeMap_field.contDiff.differentiable (by simp))
    (fun x => (hasFDerivAt_lowerOrderField L T K K' _ (Ψ := fun _ => Ψ) hΨd x).differentiableAt)
    ((trivialScale e).denseRange_embed 2)
    (fun u => (m.field_embed t q u).trans
      (h0 u _ (hΨ _ (hG q t _ (isSmoothPair_toPair _).2.2))).symm)
    ((trivialScale e).embed 2 (formField e b hb)) ((trivialScale e).embed 2 v)
  have hgauge : orderForms e (le_refl 2)
      (T t (gaugeBracket B (orderForms e (le_refl 2))
        ((trivialScale e).embed 2 (formField e b hb)) ((trivialScale e).embed 2 v))) = 0 := by
    show orderForms e (le_refl 2) (T t (B _ _ - orderForms e (le_refl 2) (B _ _))) = 0
    rw [show B ((trivialScale e).embed 2 (formField e b hb)) ((trivialScale e).embed 2 v) =
        (trivialScale e).embed 2 (bracketMap (formField e b hb) v) from
      SolvableOperator.scaleMap₂_embed _ _ _, orderForms_embed, ← map_sub, (hv t _).2.1,
      orderForms_embed, formPart_mulField_sub_formPart (hF := hF), map_zero]
  have h2 := congrArg (orderForms e (le_refl 2)) (h1 (formField e b hb) v w hw)
  rw [map_add, hgauge, add_zero, formPart_formField, bracketMap_gaugePart_add hb v,
    orderForms_embed] at h2
  exact (congrArg _ hval).trans h2

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {α : Form M} {hα : IsConnection α} {r R : ℝ}
  {hG : ∀ (q : lp (fun _ : ℕ => P.Element) 1) t b, IsConnection b →
    IsConnection ((withPath H q).baseGradient t b)}
  (m : MovingVelocityModel e H.frame H.smooth_frame
    (fun q : lp (fun _ : ℕ => P.Element) 1 => (withPath H q).baseGradient) hG hα r R)

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Frames that rest outside `[0, 1]` rest outside a larger interval. -/
theorem frame_rays_of_one_le {H : Homotopy P π P' π'} (hR : 1 ≤ R) :
    (∀ t, t ≤ -R → H.frame t = H.frame (-R)) ∧ ∀ t, R ≤ t → H.frame t = H.frame R :=
  ⟨fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-R) (by linarith)],
    fun t ht => by rw [H.frame_right t (by linarith), H.frame_right R hR]⟩

/-- **The derivative in the position at a solution is the linearised equation.** -/
theorem orderForms_fderiv_field_solution (hR : 1 ≤ R) {a : lp (fun _ : ℕ => P.Element) 1}
    (t : ℝ) {A : ℝ → Form M} (hA : IsConnection (A t)) (v : PairFields e) :
    orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (a, (trivialScale e).embed 2 (formField e (fun i x => rootDensity e (H.frame t) x •
          A t i x) (isConnection_rootDensity_smul (e := e) (H.frame t) hA))))
        (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart (homotopyTerm (withPath H a) t hA v)) := by
  obtain ⟨Ψ, hΨc, -, hΨv, hΨd, -, -⟩ := exists_gradientMaps (withPath H a) (le_refl 2)
  set u := mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.2.1 t)
    (formField e _ (isConnection_rootDensity_smul (e := e) (H.frame t) hA))
  obtain ⟨W, hW, hWd, hWv⟩ := hΨd t u
    (mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.2.1 t) v)
  rw [m.orderForms_fderiv_field_position (frame_rays_of_one_le hR).1 (frame_rays_of_one_le hR).2
    ((differentiable_of_uncurry hΨc).1 t) (fun u h => hΨv t u h) _ v _ hWv, ← map_neg formPart]
  refine congrArg _ (congrArg _ ?_)
  rw [← frameFields_formField (H.frame t) hA]
  refine linearTerm_eq_neg_homotopyTerm (withPath H a) t hA v hW fun i x => ?_
  obtain ⟨w, rfl⟩ := (frameFields e (H.frame t)).surjective v
  have h := hWd i x
  simp only [u] at h
  rw [← frameFields_formField (H.frame t) hA,
    toPair_intoGradient H.frame H.smooth_frame t (formField (H.frame t) (A t) hA),
    toPair_intoGradient H.frame H.smooth_frame t w, toPair_formField] at h
  show HasDerivAt (fun s : ℝ => (withPath H a).baseGradient t (matForm
    (fun y => (e.transition (H.frame t) y)⁻¹) (A t + s • (toPair
      ((frameFields e (H.frame t)).symm (frameFields e (H.frame t) w))).2)) i x) (W i x) 0
  rw [LinearIsometryEquiv.symm_apply_apply]
  simp only [matForm_add, matForm_smul]
  exact h

/-- **The paths of the directions**: minus the moved gradients of the added paths, sections which
vanish outside the times in `[0, 1]`, linear in the sequence. -/
theorem exists_solutionDirections {β : Form M} {a : lp (fun _ : ℕ => P.Element) 1}
    {A : ℝ → Form M} (hA : (withPath H a).IsFlowLine α β A) (hα : IsConnection α)
    (hβ : IsConnection β) :
    ∃ σ : lp (fun _ : ℕ => P.Element) 1 →ₗ[ℝ] smoothPaths M, ∀ q,
      (σ q : PairPath M) ∈ sections e ∧ (∀ t, t ∉ Icc (0 : ℝ) 1 → (σ q : PairPath M) t = 0) ∧
        ∀ t, (σ q : PairPath M) t = (0, -matForm (cofactorField e (H.frame t))
          (P.gradient (coefficientPath P q t) (matForm ((H.frame t).transition e) (A t)))) := by
  have := P.completeSpace_element
  obtain ⟨hcd, -⟩ := contDiff_coefficientPath P
  set F := H.frame
  set T := fun t => matForm ((F t).transition e) (A t)
  have hT : ∀ t, IsConnection (T t) := fun t => isConnection_matForm (F t) e (hA.1 t)
  have hl : ∀ t, t ≤ -1 → F t = F (-1) := fun t ht =>
    (H.frame_left t (by linarith)).trans (H.frame_left (-1) (by norm_num)).symm
  have hr : ∀ t, (1 : ℝ) ≤ t → F t = F 1 := fun t ht =>
    (H.frame_right t ht).trans (H.frame_right 1 le_rfl).symm
  -- the components in the first frame
  have hpath : IsBddPairPath e fun t => (0, A t - 0) :=
    isBddPairPath_sub_of_ends hA.1 hA.2.1 hA.2.2.2.1 hA.2.2.2.2 hα hβ isConnection_trivial
  have hf : IsBddFieldPath (trivialScale e) fun t => formField e (A t) (hA.1 t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => toPair_injective (by
      rw [hpath.toPair_fieldPath, toPair_formField, sub_zero]))).mp
      (hpath.isBddFieldPath_fieldPath isConnection_trivial)
  have hZ : IsSmoothFamily fun t x => componentMap 0 ((F t).transition e x) :=
    isSmoothFamily_componentMap (s := fun _ _ => 0) contMDiff_const
      fun a b => contMDiff_transition_from_frame H a b
  obtain ⟨_, hZp⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hZ (R := 1)
    (fun t ht => by rw [hl t ht]) fun t ht => by rw [hr t ht]
  have hf₁ : IsBddFieldPath (trivialScale e) fun t => formField e (T t) (hT t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => mulField_componentMap_formField _ _ _)).mp
      (hZp.isBddFieldPath isConnection_trivial hf)
  obtain ⟨_, hKp⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial
    (isSmoothFamily_multipliers F H.smooth_frame).2.2.2 (R := 1)
    (fun t ht => (frameMultipliers_congr F (hl t ht)).2.2)
    fun t ht => (frameMultipliers_congr F (hr t ht)).2.2
  set p := fun (q : lp (fun _ : ℕ => P.Element) 1) (t : ℝ) =>
    -mulField _ (contMDiff_slice (isSmoothFamily_multipliers F H.smooth_frame).2.2.2 t)
      (formField e (P.gradient (coefficientPath P q t) (T t)) (P.isConnection_gradient _ (hT t)))
  have hpb : ∀ q, IsBddFieldPath (trivialScale e)
      fun t => Real.exp (weightExponent 0 0 t) • p q t := fun q => by
    have hc : ∀ j, IsBddSmooth j (coefficientPath P q) := fun j =>
      isBddSmooth_of_eq_zero j (hcd q) (a := 0) (b := 1)
        (fun t ht => coefficientPath_eq_zero P q fun h => by linarith [h.1])
        fun t ht => coefficientPath_eq_zero P q fun h => by linarith [h.2]
    have hgr : IsBddFieldPath (trivialScale e) fun t => formField e
        (P.gradient (coefficientPath P q t) (T t)) (P.isConnection_gradient _ (hT t)) := by
      refine IsBddFieldPath.of_two_le fun n hn j => ?_
      obtain ⟨Φ, hΦc, hΦb, hΦ⟩ := exists_lift_gradient P (isConnection_trivial (M := M)) hn
      have hz : ∀ t, IsConnection (T t - 0) := fun t => by rw [sub_zero]; exact hT t
      have hx : ∀ j, IsBddSmooth j fun t =>
          (trivialScale e).embed n (formField e (T t - 0) (hz t)) := fun j => by
        simpa only [sub_zero] using hf₁ n j
      simp only [← hΦ _ (hT _) (hz _)]
      convert (((hx j).map (ContinuousLinearMap.inr ℝ P.Element _)).comp_contDiff
        (hΦc.fderiv_right (m := ∞) (by simp)) (exists_bound_iteratedFDeriv_fderiv hΦb)).clmApply
          ((hc j).map (ContinuousLinearMap.inl ℝ P.Element (Completion (PairFields e))))
          using 1
      funext t
      simp
    intro n j
    simpa [p, weightExponent, map_neg] using
      (hKp.isBddFieldPath isConnection_trivial hgr n j).map (-ContinuousLinearMap.id ℝ _)
  choose u hu _hub using fun q => exists_pathPairFields_eq H.smooth_frame hl hr (hpb q)
  have hp_add : ∀ q q', p (q + q') = p q + p q' := fun q q' => funext fun t => by
    have h := coefficientPath_add_smul P q q' 1 t
    rw [one_smul, one_smul] at h
    simp only [p, Pi.add_apply, ← neg_add, ← map_add]
    refine congrArg Neg.neg (congrArg _ (toPair_injective ?_))
    simp only [map_add, toPair_formField, Prod.mk_add_mk, add_zero, h,
      gradient_add_element P _ _ (hT t)]
  have hp_smul : ∀ (c : ℝ) q, p (c • q) = c • p q := fun c q => funext fun t => by
    have h := coefficientPath_add_smul P 0 q c t
    have h0 : coefficientPath P (0 : lp (fun _ : ℕ => P.Element) 1) t = 0 := by
      simp [coefficientPath]
    rw [zero_add, h0, zero_add] at h
    simp only [p, Pi.smul_apply, smul_neg, ← map_smul]
    refine congrArg Neg.neg (congrArg _ (toPair_injective ?_))
    simp only [map_smul, toPair_formField, Prod.smul_mk, smul_zero, h,
      gradient_smul_element P _ _ (hT t)]
  have hinj := injective_pathPairFields (e := e) (F := F)
  refine ⟨{ toFun := u
            map_add' := fun q q' => hinj (by rw [map_add, hu, hu, hu, hp_add])
            map_smul' := fun c q => hinj (by rw [map_smul, hu, hu, hp_smul, RingHom.id_apply]) },
    fun q => ?_⟩
  have hneg : ∀ (z : PairFields e) (x : M), (-z) x = -z x := fun _ _ => rfl
  have hval : ∀ t, (u q : PairPath M) t = (0, -matForm (cofactorField e (F t))
      (P.gradient (coefficientPath P q t) (T t))) := fun t => by
    have h := congrFun (hu q) t
    rw [← toPair_smoothField (e := e) (u q) t]
    refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_)
    · have hx := congrArg (fun z : imaginaryValues => z.1 0) (congrFun (congrArg (⇑) h) x)
      have hr0 := (rootDensity_pos e (F t) x).ne'
      simp only [p, pathPairFields_apply, hneg, mulField_apply, fromGradient, coe_pairMultiplier,
        Fin.cons_zero, Submodule.coe_smul, NegMemClass.coe_neg, PiLp.neg_apply, PiLp.smul_apply,
        zero_smul, neg_zero] at hx
      exact smul_right_injective _ hr0 (hx.trans (smul_zero _).symm)
    · have hx := congrArg (fun z : imaginaryValues => z.1 i.succ) (congrFun (congrArg (⇑) h) x)
      have hr0 := (rootDensity_pos e (F t) x).ne'
      have hg : ∀ c, (formField e (P.gradient (coefficientPath P q t) (T t))
          (P.isConnection_gradient _ (hT t)) x).1 c.succ =
            P.gradient (coefficientPath P q t) (T t) c x := fun c =>
        congrFun (congrFun (congrArg Prod.snd
          (toPair_formField (e := e) (P.isConnection_gradient _ (hT t)))) c) x
      simp only [p, pathPairFields_apply, hneg, mulField_apply,
        fromGradient, coe_pairMultiplier, Fin.cons_succ, Submodule.coe_smul, NegMemClass.coe_neg,
        PiLp.neg_apply, PiLp.smul_apply, hg, mul_smul, ← Finset.smul_sum, ← smul_neg] at hx
      exact smul_right_injective _ hr0 hx
  have hout : ∀ t, t ∉ Icc (0 : ℝ) 1 → (u q : PairPath M) t = 0 := fun t ht => by
    rw [hval, coefficientPath_eq_zero P q ht]
    refine Prod.ext rfl (funext fun i => funext fun x => ?_)
    simp [matForm, show P.gradient 0 (T t) = 0 from gradient_zero_element P (T t)]
  exact ⟨mem_sections_of_eq_zero (u q).2 (R := 1) fun t ht => hout t fun h => by
      have : |t| ≤ 1 := abs_le.2 ⟨by linarith [h.1], h.2⟩
      linarith, hout, hval⟩

omit [ConnectedSpace M] in
/-- **The derivative of the field in the sequence** is minus the fields of the directions. -/
theorem orderForms_fderiv_field_sequence {a : lp (fun _ : ℕ => P.Element) 1} (t : ℝ)
    {A : ℝ → Form M} (hA : IsConnection (A t)) {dq : lp (fun _ : ℕ => P.Element) 1}
    {s : smoothPaths M} (hs : (s : PairPath M) t = (0, -matForm (cofactorField e (H.frame t))
      (P.gradient (coefficientPath P dq t) (matForm ((H.frame t).transition e) (A t))))) :
    orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (a, (trivialScale e).embed 2 (formField e (fun i x => rootDensity e (H.frame t) x •
          A t i x) (isConnection_rootDensity_smul (e := e) (H.frame t) hA))))
        (0, (dq, 0))) =
      (trivialScale e).embed 2 (-formPart (pathPairFields e H.frame s t)) := by
  have := P.completeSpace_element
  set z := formField e (fun i x => rootDensity e (H.frame t) x • A t i x)
    (isConnection_rootDensity_smul (e := e) (H.frame t) hA)
  have hA₁ : IsConnection (matForm ((H.frame t).transition e) (A t)) :=
    isConnection_matForm _ _ hA
  have hinto : (toPair (mulField _ (contMDiff_slice
      (isSmoothFamily_multipliers H.frame H.smooth_frame).2.2.1 t) z)).2 =
      matForm ((H.frame t).transition e) (A t) := by
    rw [show z = frameFields e (H.frame t) (formField (H.frame t) (A t) hA) from
      (frameFields_formField (H.frame t) hA).symm, toPair_intoGradient _ H.smooth_frame,
      toPair_formField, inv_transition]
  -- the field is affine in the sequence
  set w := mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.2.2 t)
    (formField e (P.gradient (coefficientPath P dq t) (matForm ((H.frame t).transition e) (A t)))
      (P.isConnection_gradient _ hA₁))
  have haff : ∀ s : ℝ, m.field (t, (a + s • dq, (trivialScale e).embed 2 z)) =
      m.field (t, (a, (trivialScale e).embed 2 z)) + s • (trivialScale e).embed 2 w := fun s => by
    rw [m.field_embed, m.field_embed, ← map_smul, ← map_add]
    refine congrArg _ ?_
    have hsum : formField e ((withPath H (a + s • dq)).baseGradient t (toPair (mulField _
        (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.2.1 t) z)).2)
          (hG _ t _ (isSmoothPair_toPair (e := e) _).2.2) =
        formField e ((withPath H a).baseGradient t (toPair (mulField _
          (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.2.1 t) z)).2)
            (hG _ t _ (isSmoothPair_toPair (e := e) _).2.2) +
          s • formField e (P.gradient (coefficientPath P dq t)
            (matForm ((H.frame t).transition e) (A t))) (P.isConnection_gradient _ hA₁) := by
      refine toPair_injective ?_
      simp only [map_add, map_smul, toPair_formField, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
        add_zero, hinto]
      refine congrArg (Prod.mk 0) ?_
      rw [withPath, withPath, baseGradient_addPath H _ _ _ t hA₁,
        baseGradient_addPath H _ _ _ t hA₁, coefficientPath_add_smul,
        gradient_add_element P _ _ hA₁, gradient_smul_element P _ _ hA₁, add_assoc]
    simp only [movingTerm, w]
    rw [hsum, map_add, map_smul]
    abel
  have hd : HasDerivAt (fun s : ℝ => (t, (a + s • dq, (trivialScale e).embed 2 z)))
      ((0 : ℝ), (dq, (0 : Completion (PairFields e)))) 0 :=
    (hasDerivAt_const _ _).prodMk
      ((((hasDerivAt_id (0 : ℝ)).smul_const dq).const_add a).congr_deriv (one_smul _ _) |>.prodMk
        (hasDerivAt_const _ _))
  have h1 := ((m.isTimeMap_field.contDiff.differentiable (by simp))
    (t, (a + (0 : ℝ) • dq, (trivialScale e).embed 2 z))).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [show m.field ∘ (fun s : ℝ => (t, (a + s • dq, (trivialScale e).embed 2 z))) =
    fun s => m.field (t, (a, (trivialScale e).embed 2 z)) + s • (trivialScale e).embed 2 w from
    funext haff] at h1
  rw [zero_smul, add_zero] at h1
  rw [h1.unique ((((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul _ _)),
    orderForms_embed, ← map_neg formPart]
  refine congrArg _ (congrArg _ (toPair_injective ?_))
  rw [map_neg, show pathPairFields e H.frame s t =
      frameFields e (H.frame t) (smoothField (H.frame t) s t) from rfl, toPair_frameFields,
    toPair_smoothField, hs]
  refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_)
  · show (w x).1 0 = _
    simp [w, fromGradient, coe_pairMultiplier]
  · show (w x).1 i.succ = _
    have hg : ∀ c, (formField e (P.gradient (coefficientPath P dq t)
        (matForm ((H.frame t).transition e) (A t))) (P.isConnection_gradient _ hA₁) x).1 c.succ =
          P.gradient (coefficientPath P dq t) (matForm ((H.frame t).transition e) (A t)) c x :=
      fun c => congrFun (congrFun (congrArg Prod.snd
        (toPair_formField (e := e) (P.isConnection_gradient _ hA₁))) c) x
    simp only [w, mulField_apply, fromGradient, coe_pairMultiplier, Fin.cons_succ, hg, mul_smul,
      ← Finset.smul_sum]
    simp [matForm]

/-- **The directions separate**: at a solution irreducible at a time in `(0, 1)` a path of forms
orthogonal to the range and to the directions of the sequences with one entry is zero. -/
theorem eq_zero_of_orthogonal_solutionDirections {P : PerturbationSpace e} {π : P.Element}
    (H : Homotopy P.toPerturbationFamily π P' π')
    {a : lp (fun _ : ℕ => P.toPerturbationFamily.Element) 1} {α β : Form M} {A : ℝ → Form M}
    (hA : (withPath H a).IsFlowLine α β A) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hirr : IsIrreducible (H.frame t₀) (A t₀))
    {σ : lp (fun _ : ℕ => P.toPerturbationFamily.Element) 1 →ₗ[ℝ] smoothPaths M}
    (hσ : ∀ q t, (σ q : PairPath M) t = (0, -matForm (cofactorField e (H.frame t))
      (P.gradient (coefficientPath P.toPerturbationFamily q t)
        (matForm ((H.frame t).transition e) (A t)))))
    {v : PairPath M} (hv : v ∈ sections e) (hv1 : ∀ t x, (v t).1 x = 0)
    (horth : ∀ u ∈ sections e, ∫ t, ∫ z, pairInner
      (pathLinearization e H.frame (withPath H a).baseGradient A u t) (v t) z
        ∂Manifold.frameVolume e.toFun = 0)
    (hdir : ∀ k ρ, ∫ t, ∫ z, pairInner ((σ (lp.single 1 k ρ) : PairPath M) t) (v t) z
      ∂Manifold.frameVolume e.toFun = 0) : v = 0 := by
  refine homotopy_eq_zero_of_orthogonal_gradients (withPath H a) hA hv horth
    (fun i χ _ _ hsupp => ?_) ht₀ hirr
  obtain ⟨-, hb, -⟩ := id hv
  set f := fun t => l2Inner e (matForm (fun x => (e.transition (H.frame t) x).det •
    (e.transition (H.frame t) x).transpose⁻¹)
      (P.grad i (matForm (fun x => (e.transition (H.frame t) x)⁻¹) (A t)))) (v t).2
  have hf : Continuous f :=
    continuous_coefficientPairing H.smooth_frame hA.2.1 hA.1 hb i
  classical
  set ρ : P.toPerturbationFamily.Element := ⟨Pi.single i 1,
    summable_of_ne_finset_zero (s := {i}) fun j hj => by
      simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj)]⟩
  have hz : EqOn f 0 (Ioo 0 1) := eqOn_zero_of_integral_timeBump hf.continuousOn fun p => by
    obtain ⟨k, hk⟩ := exists_bumpWeight.choose_spec.choose_spec.1 p
    have hw := exists_bumpWeight.choose_spec.choose_spec.2.1 k
    have h := hdir k ρ
    have hval : ∀ t, ∫ z, pairInner ((σ (lp.single 1 k ρ) : PairPath M) t) (v t) z
        ∂Manifold.frameVolume e.toFun = -(bumpWeight k * (timeBump p t * f t)) := fun t => by
      rw [integral_pairInner_zero_fst (funext (hv1 t)), hσ, coefficientPath_single,
        gradient_smul_element _ _ _ (isConnection_matForm _ _ (hA.1 t)), matForm_smul]
      rw [show bumpInterval k = p from hk, ← mul_assoc]
      simp only [f, l2Inner, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hg : ∀ B : Form M, P.gradient ρ B = P.grad i B := fun B =>
          funext fun b => funext fun y => by
        show ∑' j, (Pi.single i 1 : ℕ → ℝ) j • P.grad j B b y = _
        rw [tsum_eq_single i fun j hj => by simp [Pi.single_eq_of_ne hj]]
        simp
      simp only [hg, Pi.neg_apply, Pi.smul_apply, inner_neg_left, real_inner_smul_left,
        Finset.sum_neg_distrib, Finset.mul_sum, inv_transition]
      rfl
    simp only [hval, integral_neg, integral_const_mul, neg_eq_zero, mul_eq_zero] at h
    exact h.resolve_left hw.ne'
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  by_cases ht : χ t = 0
  · simp [ht]
  · have : f t = 0 := hz (hsupp (subset_tsupport χ ht))
    exact mul_eq_zero_of_right _ this

variable {β : Form M} {a : lp (fun _ : ℕ => P.Element) 1} {A : ℝ → Form M}

/-- **The damped equation at a solution** between non-degenerate points: a damping with its rate,
the term with its limits and gaps, and the adjoint term in reversed time. -/
theorem exists_solutionDampedData (hA : (withPath H a).IsFlowLine α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β) :
    ∃ (d d' : ℝ → ℝ) (Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (K' : ℝ → End ℝ (PairFields e)) (κ C μp μm : ℝ),
      0 < κ ∧ IsEndGap toCompletion (Cylinder.movingHessian e H.frame 1) Bp μp ∧
      IsEndGap toCompletion (Cylinder.movingHessian e H.frame (-1)) Bm μm ∧
      IsZeroOrderPath isConnection_trivial
        (fun t => dampedTerm (withPath H a) d t (hA.1 t)) B ∧
      (∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t)) ∧
      (∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, HasDerivAt d (d' t) t) ∧ Continuous d' ∧
      (∀ t x, d' t ≤ d t * (pathVelocity e H.frame t x).trace) ∧ (∃ Q, ∀ t, |d t| ≤ Q) ∧
      IsMovingOperator e H.frame (fun t => dampedTerm (withPath H a) d t (hA.1 t))
        (fun u t => pathLinearization e H.frame (withPath H a).baseGradient A u t -
          (d t • (u t).1, 0)) ∧
      IsZeroOrderPath isConnection_trivial K' B' ∧ (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) ∧
      (∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫) ∧ ∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫ := by
  obtain ⟨s, hs, hαi, hβi, B, C, κ, hκ, hB, hm, hp⟩ :=
    exists_windowDamping_path (withPath H a) hA hαn hβn hα hβ
  obtain ⟨μp, μm, hgp, hgm⟩ := exists_isEndGap_dampedEnds (withPath H a) hαn hβn hαi hβi
  obtain ⟨_, _, _, _, _, htm, htp⟩ := exists_exp_rates_of_outside B (R := 0) hκ
    (fun t ht => hm t (by linarith)) hp
  have hBm := adjoint_eq_self_of_coe (L := shiftedEndTerm P π hα (2 * s))
    (S := extendedHessianEnd isConnection_trivial - shiftedHessianEnd P π hα (2 * s) 0)
    (fun u => (shiftedEndTerm_coe hα (2 * s) u).trans (by rw [LinearMap.sub_apply]))
      ((isSymmetric_extendedHessianEnd isConnection_trivial).sub
      (solvableOperator_shiftedHessianEnd hα (2 * s) 0).isSymmetric)
  have hBp := adjoint_movedTerm_trivial e e'
    (adjoint_eq_self_of_coe (L := shiftedEndTerm P' π' hβ (-2 * s))
      (S := extendedHessianEnd isConnection_trivial - shiftedHessianEnd P' π' hβ (-2 * s) 0)
      (fun u => (shiftedEndTerm_coe hβ (-2 * s) u).trans (by rw [LinearMap.sub_apply]))
      ((isSymmetric_extendedHessianEnd isConnection_trivial).sub
        (solvableOperator_shiftedHessianEnd hβ (-2 * s) 0).isSymmetric))
  obtain ⟨B', hadj, -, -⟩ := exists_adjointPath_ends B htm htp hBm hBp
  obtain ⟨K', -, -, -, hK', -, -⟩ := exists_damped_reversedPath (withPath H a) hA hB hκ hm hp
    (isBddSmooth_windowDamping s) hadj
  obtain ⟨d', hd'c, hd'⟩ := exists_deriv_windowDamping hs
  refine ⟨windowDamping s, d', _, _, B, B', K', κ, C, μp, μm, hκ, hgp, hgm, hB, hp, hm,
    fun t => (hd' t).1, hd'c, fun t x => ?_, ⟨2 * |s|, abs_windowDamping_le s⟩,
    isMovingOperator_damped (withPath H a) hA.1 _, hK', hadj,
    fun p q => ?_, fun p q => ?_⟩
  · rw [← (hd' t).1.deriv]
    exact deriv_windowDamping_le (withPath H a) hs t x
  · conv_lhs => rw [← hBp]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  · conv_lhs => rw [← hBm]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _

end FarTopology.InstantonClosed

end
