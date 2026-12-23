/-
The moving equation on the two rays of constant data, where trajectories are glued.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameOrders
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyOperator
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSliceFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedPaths
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionComposite

/-!
# The moving equation on the rays of constant data

Before the time `0` and from the time `1` interpolating data are constant, and there trajectories
of their ends are glued.  So maps with the values of the field and of the brackets on smooth fields
are constant there, a trajectory solves the equation of the end in every order, the term beside the
moving Hessian is minus the Hessian of the end less that of the trivial connection, and the gauge
fixing rows of the pieces splice to that of the spliced form.

## Main results

* `FarTopology.InstantonClosed.eq_of_movingTerm_values`,
  `FarTopology.InstantonClosed.eq_of_bracket_values`: maps with those values on the rays.
* `FarTopology.InstantonClosed.isWeakPath_lateTrajectory`,
  `FarTopology.InstantonClosed.isWeakPath_earlyTrajectory`: the trajectories.
* `FarTopology.InstantonClosed.homotopyTerm_late`, `FarTopology.InstantonClosed.homotopyTerm_early`:
  the term.
* `FarTopology.InstantonClosed.preglue_gaugeRow_right`,
  `FarTopology.InstantonClosed.preglue_gaugeRow_left`: the gauge fixing rows.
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
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

section Paths

variable {F F' : ℝ → OrientedFrame o} {G G' : ℝ → Form M → Form M}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hF' : ∀ a b, IsSmoothFamily fun t x => e.transition (F' t) x a b)
  (hG : ∀ t b, IsConnection b → IsConnection (G t b))
  (hG' : ∀ t b, IsConnection b → IsConnection (G' t b))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The field at a time is given by the frame, the drift and the gradient there. -/
theorem movingTerm_congr {s t : ℝ} (hd : driftTerm e F s = driftTerm e F' t) (hf : F s = F' t)
    (hg : G s = G' t) (u : PairFields e) :
    movingTerm e F hF hG s u = movingTerm e F' hF' hG' t u := by
  have hm : inverseRoot e F s = inverseRoot e F' t ∧ intoGradient e F s = intoGradient e F' t ∧
      fromGradient e F s = fromGradient e F' t := by
    refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩ <;>
      simp only [inverseRoot, intoGradient, fromGradient, hf]
  simp only [movingTerm, hd, hm.1, hm.2.1, hm.2.2, hg]

variable {f : OrientedFrame o} {c : ℝ} {A : ℝ → Form M}

include hF in
/-- **A solution of constant data in an order**: a solution of the equation of a time without drift
solves weakly that of the Hessian of the frame there. -/
theorem isWeakPath_constantPiece [T2Space M] (hdr : driftTerm e F c = 0) (hc : F c = f)
    (hA : ∀ t, IsConnection (A t)) (hs : IsSmoothPath A)
    (hd : ∀ t a x, deriv (fun s => A s a x) t =
      (starCurvature f (A t) + pathGradient e F G c (A t)) a x)
    (n : ℕ) {Φ : Completion (PairFields e) → Completion (PairFields e)}
    (hΦ : ∀ u, Φ ((trivialScale e).embed n u) =
      (trivialScale e).embed n (movingTerm e F hF hG c u)) :
    IsWeakPath toCompletion (fun _ : ℝ => orderOperator (trivialScale e) n (-frameHessian e f)) 0
      (fun t => (trivialScale e).embed n
          (formPart (frameHessian e f (frameFields e f (formField f (A t) (hA t)))) -
            frameHessian e f (frameFields e f (formField f (A t) (hA t)))) -
        -Φ ((trivialScale e).embed n (frameFields e f (formField f (A t) (hA t)))))
      fun t => (trivialScale e).embed n (frameFields e f (formField f (A t) (hA t))) := by
  subst hc
  have hF' : ∀ a b, IsSmoothFamily fun (_ : ℝ) x => e.transition (F c) x a b := fun a b =>
    (contMDiff_transition e (F c) a b).comp contMDiff_snd
  have hdr' : ∀ t, driftTerm e (fun _ : ℝ => F c) t = 0 := fun t =>
    driftTerm_eq_zero _ (.of_forall fun _ => rfl)
  refine isWeakPath_movingPiece (F := fun _ => F c) (G := fun _ => G c) hF'
    (fun _ b hb => hG c b hb) hA hs (fun t a x => ?_) n (Φ := fun _ => Φ) fun t u => ?_
  · have hV : pathVelocity e (fun _ : ℝ => F c) t = fun _ => 0 := funext fun y => by
      have : (Matrix.of fun a b : Fin 3 =>
          deriv (fun _ : ℝ => e.transition (F c) y a b) t) = 0 := by
        ext a b
        simp
      rw [pathVelocity, this, zero_mul]
    rw [hd, pathField, hV, matForm_zero, zero_add]
    rfl
  · rw [hΦ, movingTerm_congr hF hF' hG (fun _ b hb => hG c b hb) (hdr.trans (hdr' t).symm) rfl rfl]

end Paths

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [CompactSpace M] in
/-- The gradients in the first frame are constant on both rays. -/
theorem baseGradient_eq_of_rays :
    (∀ t, 1 ≤ t → H.baseGradient t = H.baseGradient 1) ∧
      ∀ t, t ≤ 0 → H.baseGradient t = H.baseGradient 0 := by
  have hc : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 → H.coeff t = 0 := fun t ht =>
    coeff_eq_zero_of_notMem_Ioo H ht
  constructor <;> intro t ht <;> funext A
  · simp only [Homotopy.baseGradient, Real.smoothTransition.one_of_one_le ht,
      Real.smoothTransition.one_of_one_le le_rfl, hc t (fun h => ht.not_gt h.2),
      hc 1 (fun h => lt_irrefl _ h.2)]
  · simp only [Homotopy.baseGradient, Real.smoothTransition.zero_of_nonpos ht,
      Real.smoothTransition.zero_of_nonpos le_rfl, hc t (fun h => ht.not_gt h.1),
      hc 0 (fun h => lt_irrefl _ h.1)]

omit [CompactSpace M] in
/-- The drift of interpolating data vanishes on both rays. -/
theorem driftTerm_frame_eq_zero {t : ℝ}
    (ht : t ≤ 0 ∨ 1 ≤ t) : driftTerm e H.frame t = 0 := by
  rcases ht with ht | ht
  · exact (driftTerm_eq_zero_of_ray H.frame H.smooth_frame).2
      (fun u hu => (H.frame_left u hu).trans (H.frame_left 0 le_rfl).symm) t ht
  · exact (driftTerm_eq_zero_of_ray H.frame H.smooth_frame).1
      (fun u hu => (H.frame_right u hu).trans (H.frame_right 1 le_rfl).symm) t ht

variable [T2Space M] {n : ℕ}

/-- **A map with the values of the field on smooth fields is constant on both rays.** -/
theorem eq_of_movingTerm_values
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    (hΦc : Continuous (Function.uncurry Φ))
    (hΦ : ∀ t u, Φ t ((trivialScale e).embed n u) = (trivialScale e).embed n
      (movingTerm e H.frame H.smooth_frame
      (fun s _ hb => isConnection_baseGradient H s hb) t u)) :
    (∀ t, 1 ≤ t → Φ t = Φ 1) ∧ ∀ t, t ≤ 0 → Φ t = Φ 0 := by
  have key : ∀ s t, driftTerm e H.frame s = driftTerm e H.frame t → H.frame s = H.frame t →
      H.baseGradient s = H.baseGradient t → Φ s = Φ t := fun s t h1 h2 h3 =>
    DenseRange.equalizer ((trivialScale e).denseRange_embed n)
      (hΦc.comp (Continuous.prodMk_right s))
      (hΦc.comp (Continuous.prodMk_right t)) <| funext fun u => by
        simp only [Function.comp_apply, hΦ]
        rw [movingTerm_congr _ _ _ _ h1 h2 h3]
  constructor <;> intro t ht
  · exact key t 1 ((driftTerm_frame_eq_zero H (.inr ht)).trans
      (driftTerm_frame_eq_zero H (.inr le_rfl)).symm)
      ((H.frame_right t ht).trans (H.frame_right 1 le_rfl).symm)
      ((baseGradient_eq_of_rays H).1 t ht)
  · exact key t 0 ((driftTerm_frame_eq_zero H (.inl ht)).trans
      (driftTerm_frame_eq_zero H (.inl le_rfl)).symm)
      ((H.frame_left t ht).trans (H.frame_left 0 le_rfl).symm)
      ((baseGradient_eq_of_rays H).2 t ht)

/-- **Maps with the values of the brackets of the moving gauge fixing are constant on both
rays.** -/
theorem eq_of_bracket_values
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΛ : ∀ t u v, Λ t ((trivialScale e).embed n u) ((trivialScale e).embed n v) =
      (trivialScale e).embed n
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
        (bracketMap u v - formPart (bracketMap u v)))) :
    (∀ t, 1 ≤ t → Λ t = Λ 1) ∧ ∀ t, t ≤ 0 → Λ t = Λ 0 := by
  have key : ∀ s t, H.frame s = H.frame t → Λ s = Λ t := fun s t h =>
    SolvableOperator.ext_embed (hT := (trivialScale e)) (m := n) fun u =>
      SolvableOperator.ext_embed (hT := (trivialScale e)) (m := n) fun v => by
        rw [hΛ, hΛ]
        simp only [(frameMultipliers_congr H.frame h).1]
  constructor <;> intro t ht
  · exact key t 1 ((H.frame_right t ht).trans (H.frame_right 1 le_rfl).symm)
  · exact key t 0 ((H.frame_left t ht).trans (H.frame_left 0 le_rfl).symm)

section Trajectories

variable {α β : Form M} {L : ℝ → Form M}
  {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
  (hΦ : ∀ t u, Φ t ((trivialScale e).embed n u) = (trivialScale e).embed n
      (movingTerm e H.frame H.smooth_frame
    (fun s _ hb => isConnection_baseGradient H s hb) t u))

include hΦ

/-- **A trajectory of the second data solves the late equation** in every order. -/
theorem isWeakPath_lateTrajectory (hL : IsFlowLine P' π' α β L) :
    IsWeakPath toCompletion (fun _ : ℝ => orderOperator (trivialScale e) n (-frameHessian e e')) 0
      (fun t => (trivialScale e).embed n
          (formPart (frameHessian e e' (frameFields e e' (formField e' (L t) (hL.1 t)))) -
            frameHessian e e' (frameFields e e' (formField e' (L t) (hL.1 t)))) -
        -Φ 1 ((trivialScale e).embed n (frameFields e e' (formField e' (L t) (hL.1 t)))))
      fun t => (trivialScale e).embed n (frameFields e e' (formField e' (L t) (hL.1 t))) :=
  isWeakPath_constantPiece H.smooth_frame _ (driftTerm_frame_eq_zero H (.inr le_rfl))
    (H.frame_right 1 le_rfl) hL.1 hL.2.1 (fun t a x => by
      rw [hL.2.2.1 t a x, vectorField,
        show pathGradient e H.frame H.baseGradient 1 (L t) = H.gradient 1 (L t) from rfl,
        gradient_of_one_le H le_rfl])
    n (hΦ 1)

/-- **A trajectory of the first data solves the early equation** in every order. -/
theorem isWeakPath_earlyTrajectory (hL : IsFlowLine P π α β L) :
    IsWeakPath toCompletion (fun _ : ℝ => orderOperator (trivialScale e) n (-frameHessian e e)) 0
      (fun t => (trivialScale e).embed n
          (formPart (frameHessian e e (frameFields e e (formField e (L t) (hL.1 t)))) -
            frameHessian e e (frameFields e e (formField e (L t) (hL.1 t)))) -
        -Φ 0 ((trivialScale e).embed n (frameFields e e (formField e (L t) (hL.1 t)))))
      fun t => (trivialScale e).embed n (frameFields e e (formField e (L t) (hL.1 t))) :=
  isWeakPath_constantPiece H.smooth_frame _ (driftTerm_frame_eq_zero H (.inl le_rfl))
    (H.frame_left 0 le_rfl) hL.1 hL.2.1 (fun t a x => by
      rw [hL.2.2.1 t a x, vectorField,
        show pathGradient e H.frame H.baseGradient 0 (L t) = H.gradient 0 (L t) from rfl,
        gradient_of_nonpos H le_rfl])
    n (hΦ 0)

end Trajectories

omit [T2Space M] in
/-- The term at a time without velocity on the fields of a frame which is that of the time. -/
theorem homotopyTerm_of_operatorAt {t : ℝ} (hv : H.frameVelocity t = fun _ => 0) {b : Form M}
    (hb : IsConnection b) {f : OrientedFrame o} (hf : H.frame t = f) {v K : PairFields f}
    (hK : toPair K = H.operatorAt t b (toPair v)) :
    homotopyTerm H t hb (frameFields e f v) =
      -frameFields e f (K - extendedHessianEnd isConnection_trivial v) := by
  subst hf
  obtain rfl : K = operatorEnd H t hb v := toPair_injective (hK.trans
    (toPair_operatorEnd H t hb v).symm)
  simp only [homotopyTerm, LinearMap.sub_apply, LinearEquiv.conj_apply_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.toLinearEquiv_symm,
    LinearIsometryEquiv.symm_apply_apply]
  refine (sub_eq_neg_self.2 (FrameFields.ext' <| funext fun x => ?_)).trans rfl
  simp [mulField_apply, hv]

omit [T2Space M] in
/-- **The term on the late ray** is minus the Hessian of the second data less that of the trivial
connection. -/
theorem homotopyTerm_late {t : ℝ} (ht : 1 ≤ t) {b : Form M} (hb : IsConnection b)
    (v : PairFields e') :
    homotopyTerm H t hb (frameFields e e' v) =
      -frameFields e e' (hessianEnd P' π' hb v - extendedHessianEnd isConnection_trivial v) :=
  homotopyTerm_of_operatorAt H (frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.2) hb
    (H.frame_right t ht) (by rw [toPair_hessianEnd, operatorAt_of_one_le H ht])

omit [T2Space M] in
/-- **The term on the early ray** is minus the Hessian of the first data less that of the trivial
connection. -/
theorem homotopyTerm_early {t : ℝ} (ht : t ≤ 0) {b : Form M} (hb : IsConnection b)
    (v : PairFields e) :
    homotopyTerm H t hb (frameFields e e v) =
      -frameFields e e (hessianEnd P π hb v - extendedHessianEnd isConnection_trivial v) :=
  homotopyTerm_of_operatorAt H (frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.1) hb
    (H.frame_left t ht) (by rw [toPair_hessianEnd, operatorAt_of_nonpos H ht])

section Rows

variable {η : Form M} (hη : IsConnection η) {L L' : ℝ → Form M} (hL : ∀ t, IsConnection (L t))
  (hL' : ∀ t, IsConnection (L' t))

/-- **The gauge fixing rows of a solution and a trajectory splice** to that of the spliced form. -/
theorem preglue_gaugeRow_right {T : ℝ} (hT : 2 ≤ T) (s : ℝ) :
    preglue (0 : Completion (PairFields e))
        (fun u => (trivialScale e).embed n
          (formPart (frameHessian e (H.frame u)
              (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL u)))) -
            frameHessian e (H.frame u)
              (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL u)))))
        (fun u => (trivialScale e).embed n
          (formPart (frameHessian e e' (frameFields e e' (formField e' (L' u) (hL' u)))) -
            frameHessian e e' (frameFields e e' (formField e' (L' u) (hL' u))))) T (s - T) =
      (trivialScale e).embed n
        (formPart (frameHessian e (H.frame s) (frameFields e (H.frame s) (formField (H.frame s)
            (preglue η L L' T (s - T)) (isConnection_preglue hη hL hL' T _)))) -
          frameHessian e (H.frame s) (frameFields e (H.frame s) (formField (H.frame s)
            (preglue η L L' T (s - T)) (isConnection_preglue hη hL hL' T _)))) := by
  have h := map_fields_rightPreglue (((trivialScale e).embed n).comp
    (formPart.comp (frameHessian e (H.frame s)) - frameHessian e (H.frame s))) H hη hL hL' 0 hT s
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h
  rw [h, preglue, preglue, sub_add_cancel]
  rcases le_or_gt (s - T) (-1) with hs | hs
  · simp [spliceCutOff_of_le hs]
  · simp only [H.frame_right s (by linarith)]

/-- **The gauge fixing rows of a trajectory and a solution splice** to that of the spliced form. -/
theorem preglue_gaugeRow_left {T : ℝ} (hT : 1 ≤ T) (s : ℝ) :
    preglue (0 : Completion (PairFields e))
        (fun u => (trivialScale e).embed n
          (formPart (frameHessian e e (frameFields e e (formField e (L u) (hL u)))) -
            frameHessian e e (frameFields e e (formField e (L u) (hL u)))))
        (fun u => (trivialScale e).embed n
          (formPart (frameHessian e (H.frame u)
              (frameFields e (H.frame u) (formField (H.frame u) (L' u) (hL' u)))) -
            frameHessian e (H.frame u)
              (frameFields e (H.frame u) (formField (H.frame u) (L' u) (hL' u))))) T (s + T) =
      (trivialScale e).embed n
        (formPart (frameHessian e (H.frame s) (frameFields e (H.frame s) (formField (H.frame s)
            (preglue η L L' T (s + T)) (isConnection_preglue hη hL hL' T _)))) -
          frameHessian e (H.frame s) (frameFields e (H.frame s) (formField (H.frame s)
            (preglue η L L' T (s + T)) (isConnection_preglue hη hL hL' T _)))) := by
  have h := map_fields_leftPreglue (((trivialScale e).embed n).comp
    (formPart.comp (frameHessian e (H.frame s)) - frameHessian e (H.frame s))) H hη hL hL' 0 hT s
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h
  rw [h, preglue, preglue, add_sub_cancel_right]
  rcases le_or_gt 1 (s + T) with hs | hs
  · simp [spliceCutOff_of_ge hs]
  · simp only [frameFields_self, H.frame_left s (by linarith)]

end Rows

end FarTopology.InstantonClosed

end
