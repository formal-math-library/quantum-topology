/-
The right hand side of the equation of the velocity along a path of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermParts
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingRounds
import Canon.InstantonFloer.Closed.Proofs.Trajectory.MovingCrossingFlow

/-!
# The forcing of a moving crossing

In the model of a frame `f` the velocity `u` of a moving crossing solves `u' = H u + g`, with `H`
the Hessian of the moving frame.  The forcing `g` consists of the brackets, the derivatives of
the gradient and the velocity of the matrices, so it is bounded in square mean, grows like the
root of the second orders in the first order and polynomially from the second order on.

* `FarTopology.InstantonClosed.IsMovingCrossing.crossingPath_smooth`: the model is smooth.
* `FarTopology.InstantonClosed.IsMovingCrossing.exists_powerSum_difference_le`: its orders.
* `FarTopology.InstantonClosed.IsMovingCrossing.exists_force_bounded`: the square mean.
* `FarTopology.InstantonClosed.IsMovingCrossing.exists_force_one_le`: the first order.
* `FarTopology.InstantonClosed.IsMovingCrossing.exists_force_le`: the orders from two on.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The cofactors of the moving frame times the root of the ratio of the volumes. -/
def crossingCofactor (e f : OrientedFrame o) (F : ℝ → OrientedFrame o) (t : ℝ) (x : M) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Cylinder.rootDensity f (F t) x • cofactorField e (F t) x

/-- The inverse of `crossingMatrix`. -/
def crossingInverse (e f : OrientedFrame o) (F : ℝ → OrientedFrame o) (t : ℝ) (x : M) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (Cylinder.rootDensity f (F t) x)⁻¹ • (F t).transition e x

/-- The forcing without the derivative of the gradient along the velocity. -/
def crossingRest (e f : OrientedFrame o) (F : ℝ → OrientedFrame o) (G' : ℝ → Form M → Form M)
    (B : ℝ → Form M) (t : ℝ) : Pair M :=
  (fun x => -(Cylinder.rootDensity f (F t) x * (e.transition (F t) x).det) •
      ∑ i, ⁅B t i x, unmovedVelocity e F B t i x⁆,
    matForm (matrixVelocity (crossingCofactor e f F) t) (unmovedVelocity e F B t) +
      matForm (crossingCofactor e f F t) fun i x =>
        ⁅B t (i + 1) x, formVelocity B t (i + 2) x⁆ -
          ⁅B t (i + 2) x, formVelocity B t (i + 1) x⁆ + G' t (B t) i x)

variable {e : OrientedFrame o} (f : OrientedFrame o) {F : ℝ → OrientedFrame o}

/-- The model is the cofactors moving the path `W`. -/
theorem crossingPath_eq (B : ℝ → Form M) (t : ℝ) : crossingPath e f F B t =
    matForm (crossingCofactor e f F t) (unmovedVelocity e F B t) := by
  rw [crossingPath, unmovedVelocity, matForm_matForm]
  refine congrArg (fun T => matForm T (formVelocity B t)) (funext fun x => ?_)
  rw [crossingCofactor, crossingMatrix, frameStarInv, smul_mul_assoc, ← Matrix.mul_assoc,
    cofactorField_mul, Matrix.one_mul]

/-- The inverse matrices give back the velocity. -/
theorem matForm_crossingInverse (B : ℝ → Form M) (t : ℝ) :
    matForm (crossingInverse e f F t) (crossingPath e f F B t) = formVelocity B t := by
  have h : ∀ x, crossingInverse e f F t x * crossingMatrix e f F t x = 1 := fun x => by
    rw [crossingInverse, crossingMatrix, smul_mul_smul_comm,
      inv_mul_cancel₀ (Cylinder.rootDensity_pos f (F t) x).ne', one_smul,
      transition_mul_transition_eq_one e (F t) x]
  simp only [crossingPath, matForm_matForm, h, matForm_one]

variable (hF : IsSmoothFramePath e F)

include hF

/-- The roots of the ratio of the volumes along the path are smooth. -/
theorem isSmoothFamily_crossingRoot :
    IsSmoothFamily fun t => Cylinder.rootDensity f (F t) :=
  Cylinder.isSmoothFamily_rootDensity F fun a b => ContMDiff.congr
    (contMDiff_finsetSum (t := Finset.univ) fun c _ =>
      (hF.smooth a c).mul ((contMDiff_transition f e c b).comp contMDiff_snd))
    fun p => transition_apply_eq_sum e f (F p.1) p.2 a b

/-- The matrices of the model, their inverses and the cofactors are smooth. -/
theorem isSmoothFamily_crossing (a b : Fin 3) :
    IsSmoothFamily (fun t x => crossingMatrix e f F t x a b) ∧
      IsSmoothFamily (fun t x => crossingInverse e f F t x a b) ∧
      IsSmoothFamily (fun t x => crossingCofactor e f F t x a b) := by
  have h := isSmoothFamily_crossingRoot f hF
  refine ⟨?_, ?_, ?_⟩
  · exact h.mul (hF.smooth a b)
  · exact (h.inv₀ fun p => (Cylinder.rootDensity_pos f (F p.1) p.2).ne').mul (hF.smooth_symm a b)
  · exact h.mul (hF.smooth_cofactor a b)

/-- The multiplier of the coderivative is smooth. -/
theorem isSmoothFamily_crossingRoot_det :
    IsSmoothFamily fun t x => -(Cylinder.rootDensity f (F t) x * (e.transition (F t) x).det) := by
  have hd : IsSmoothFamily fun t x => (e.transition (F t) x).det := by
    simp only [Matrix.det_fin_three]
    exact ((((((hF.smooth 0 0).mul (hF.smooth 1 1)).mul (hF.smooth 2 2)).sub
      (((hF.smooth 0 0).mul (hF.smooth 1 2)).mul (hF.smooth 2 1))).sub
      (((hF.smooth 0 1).mul (hF.smooth 1 0)).mul (hF.smooth 2 2))).add
      (((hF.smooth 0 1).mul (hF.smooth 1 2)).mul (hF.smooth 2 0))).add
      (((hF.smooth 0 2).mul (hF.smooth 1 0)).mul (hF.smooth 2 1)) |>.sub
      (((hF.smooth 0 2).mul (hF.smooth 1 1)).mul (hF.smooth 2 0))
  exact ((isSmoothFamily_crossingRoot f hF).mul hd).neg

variable [MeasurableSpace M] [BorelSpace M] {G G' : ℝ → Form M → Form M}
  {D : ℝ → Form M → Form M → Form M} {K : ℕ → ℝ} (hG : IsGaugeGradientPath e G G' D K)

include hG

/-- The derivative of the gradient along a field of the model keeps connections. -/
theorem isConnection_crossingDeriv (t : ℝ) {A : Form M} (hA : IsConnection A) (y : PairFields f) :
    IsConnection (matForm (crossingInverse e f F t) (toPair y).2) ∧
      IsConnection (matForm (crossingCofactor e f F t)
        (D t A (matForm (crossingInverse e f F t) (toPair y).2))) := by
  have h := isConnection_matForm_of_smooth
    (fun a b => contMDiff_slice (isSmoothFamily_crossing f hF a b).2.1 t)
    (isSmoothPair_toPair y).2.2
  exact ⟨h, isConnection_matForm_of_smooth
    (fun a b => contMDiff_slice (isSmoothFamily_crossing f hF a b).2.2 t)
    (hG.isConnection_deriv t A _ hA h)⟩

/-- The derivative of the gradient along the velocity, in the model. -/
def crossingDerivMap (t : ℝ) {A : Form M} (hA : IsConnection A) : End ℝ (PairFields f) :=
  have key : ∀ (r : ℝ) (y y' : PairFields f), matForm (crossingCofactor e f F t)
      (D t A (matForm (crossingInverse e f F t) (toPair (r • y + y')).2)) =
        r • matForm (crossingCofactor e f F t)
          (D t A (matForm (crossingInverse e f F t) (toPair y).2)) +
        matForm (crossingCofactor e f F t)
          (D t A (matForm (crossingInverse e f F t) (toPair y').2)) := fun r y y' => by
    have hl := hG.deriv_linear t A _ _ r hA (isConnection_crossingDeriv f hF hG t hA y).1
      (isConnection_crossingDeriv f hF hG t hA y').1
    rw [show matForm (crossingInverse e f F t) (toPair (r • y + y')).2 =
        r • matForm (crossingInverse e f F t) (toPair y).2 +
          matForm (crossingInverse e f F t) (toPair y').2 from funext fun a => funext fun x => by
      simp [matForm, Fin.sum_univ_three]; module, hl]
    funext a x
    simp [matForm, Fin.sum_univ_three]
    module
  have h0 : matForm (crossingCofactor e f F t)
      (D t A (matForm (crossingInverse e f F t) (toPair (0 : PairFields f)).2)) = 0 := by
    simpa using key 1 0 0
  have hT : ∀ (b : Form M) (hb : IsConnection b), toPair (formField f b hb) = (0, b) :=
    fun b hb => toPair_ofPair _ _
  { toFun := fun y => formField f _ (isConnection_crossingDeriv f hF hG t hA y).2
    map_add' := fun y y' => toPair_injective <| by
      simp only [map_add, hT]
      refine Prod.ext (add_zero _).symm ?_
      simpa using key 1 y y'
    map_smul' := fun r y => toPair_injective <| by
      simp only [map_smul, hT, RingHom.id_apply]
      refine Prod.ext (smul_zero _).symm ?_
      simpa [h0, show matForm (crossingInverse e f F t) (0 : Form M) = matForm
        (crossingInverse e f F t) (toPair (0 : PairFields f)).2 by simp] using key r y 0 }

/-- The pair of the derivative of the gradient in the model. -/
theorem toPair_crossingDerivMap (t : ℝ) {A : Form M} (hA : IsConnection A) (y : PairFields f) :
    toPair (crossingDerivMap f hF hG t hA y) = (0, matForm (crossingCofactor e f F t)
      (D t A (matForm (crossingInverse e f F t) (toPair y).2))) :=
  show toPair (formField f _ (isConnection_crossingDeriv f hF hG t hA y).2) = _ from
    toPair_ofPair _ _

omit hF hG

variable [CompactSpace M] [T2Space M]

variable (e) in
/-- The powers of the Hessian of one frame are the jets in another one. -/
theorem exists_powerSum_pair_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PairFields f,
    powerSum (zeroHessian f) n v ≤
        C * (jetNorm e.toFun n (toPair v).1 + formJet e n (toPair v).2) ∧
      formJet e n (toPair v).2 ≤ C * powerSum (zeroHessian f) n v := by
  obtain ⟨A, hA, hA'⟩ := exists_powerSum_le_jetNorm (e := f) isConnection_trivial n
  obtain ⟨A₁, hA₁, hA₁'⟩ := exists_jetNorm_le_powerSum (e := f) isConnection_trivial n
  obtain ⟨Pv, hPv, hPv'⟩ := exists_jetNorm_pairVec_le (e := f) n
  obtain ⟨Pf, hPf, hPf'⟩ := exists_formJet_le_pairVec (e := f) n
  obtain ⟨E, hE, hE'⟩ := exists_jetNorm_frame_le (V := ℍ[ℝ]) e f n
  obtain ⟨E₁, hE₁, hE₁'⟩ := exists_jetNorm_frame_le (V := ℍ[ℝ]) f e n
  set pr : PairValue →L[ℝ] imaginaryValues := imaginaryValues.orthogonalProjectionOnto
  set inc : imaginaryValues →L[ℝ] PairValue := imaginaryValues.subtypeL
  refine ⟨A * (‖pr‖ * (Pv * E)) + E₁ * (Pf * (‖inc‖ * A₁)), by positivity, fun v => ?_⟩
  obtain ⟨hv1, -, hv2⟩ := isSmoothPair_toPair v
  have hp : pairVec (toPair v) = fun x => inc (v x) := funext fun x => pairVec_toPair v x
  constructor
  · refine ((hA' v).trans (mul_le_mul_of_nonneg_left (b := jetNorm f.toFun n ⇑v)
      (c := ‖pr‖ * (Pv * E) * (jetNorm e.toFun n (toPair v).1 + formJet e n (toPair v).2))
      ?_ hA)).trans ?_
    · rw [show ⇑v = fun x => pr (pairVec (toPair v) x) from funext fun x =>
        ((congrArg pr (pairVec_toPair v x)).trans
          (imaginaryValues.orthogonalProjectionOnto_mem_subspace_eq_self (v x))).symm]
      refine (jetNorm_clm_le f.isFrame pr n (contMDiff_pairVec hv1 fun a => (hv2 a).1)).trans ?_
      rw [mul_assoc ‖pr‖, mul_assoc Pv]
      refine mul_le_mul_of_nonneg_left ((hPv' _ _ hv1 fun a => (hv2 a).1).trans
        (mul_le_mul_of_nonneg_left ?_ hPv)) (norm_nonneg _)
      rw [mul_add, formJet, formJet, Finset.mul_sum]
      exact add_le_add (hE' _ hv1) (Finset.sum_le_sum fun a _ => hE' _ (hv2 a).1)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (add_nonneg (jetNorm_nonneg _ _) (formJet_nonneg _ _))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (powerSum_nonneg _ _ _))
    rw [mul_assoc E₁, mul_assoc Pf, mul_assoc ‖inc‖]
    refine le_trans (b := E₁ * formJet f n (toPair v).2) ?_ (mul_le_mul_of_nonneg_left ?_ hE₁)
    · rw [formJet, formJet, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hE₁' _ (hv2 a).1
    refine (hPf' _ _ hv1 fun a => (hv2 a).1).trans (mul_le_mul_of_nonneg_left ?_ hPf)
    rw [hp]
    exact (jetNorm_clm_le f.isFrame inc n v.contMDiff).trans
      (mul_le_mul_of_nonneg_left (hA₁' v) (norm_nonneg _))

namespace IsMovingCrossing

variable {B : ℝ → Form M} {a b t₀ : ℝ} (hc : IsMovingCrossing e F G B a b t₀)

include hF hc

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- **The model is smooth off the time**, with connections as values. -/
theorem crossingPath_smooth :
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × M => crossingPath e f F B p.1 i p.2) ((Ioo a b \ {t₀}) ×ˢ univ)) ∧
      ∀ t ∈ Ioo a b \ {t₀}, IsConnection (crossingPath e f F B t) := by
  refine ⟨fun i p hp => ?_, fun t ht => ?_⟩
  · obtain ⟨B', δ, hδ, hB', -, -, heq⟩ := hc.exists_model hp.1
    refine (((isSmoothPath_matForm (fun a b => (isSmoothFamily_crossing f hF a b).1)
      (isSmoothPath_formVelocity hB')) i).contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [continuousAt_fst.eventually
      (Icc_mem_nhds (sub_lt_self p.1 hδ) (lt_add_of_pos_right p.1 hδ))] with q hq
    rw [crossingPath, ← (heq q.1 hq).2.1]
  · obtain ⟨B', δ, hδ, hB', hB'c, -, heq⟩ := hc.exists_model ht
    refine isConnection_matForm_of_smooth
      (fun a b => contMDiff_slice (isSmoothFamily_crossing f hF a b).1 t) ?_
    rw [← (heq t ⟨by linarith, by linarith⟩).2.1]
    exact isConnection_formVelocity hB' hB'c t

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The field of the model off the time. -/
theorem toPair_differenceField {t : ℝ} (ht : t ∈ Ioo a b \ {t₀}) :
    toPair (differenceField f 0 (crossingPath e f F B) t) = (0, crossingPath e f F B t) := by
  have h : IsConnection (crossingPath e f F B t - 0) := by
    rw [sub_zero]; exact (crossingPath_smooth f hF hc).2 t ht
  rw [differenceField, dif_pos h,
    show toPair (formField f _ h) = (0, _) from toPair_ofPair _ _, sub_zero]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The velocity, `W` and the two brackets are smooth. -/
theorem contMDiff_parts {t : ℝ} (ht : t ∈ Ioo a b \ {t₀}) :
    IsConnection (formVelocity B t) ∧ IsConnection (unmovedVelocity e F B t) ∧
      (∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅B t i x, formVelocity B t j x⁆) ∧
      ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅B t i x, unmovedVelocity e F B t j x⁆ := by
  obtain ⟨B', δ, hδ, hB', hB'c, -, heq⟩ := hc.exists_model ht
  have hv : IsConnection (formVelocity B t) := by
    rw [← (heq t ⟨by linarith, by linarith⟩).2.1]
    exact isConnection_formVelocity hB' hB'c t
  have hw : IsConnection (unmovedVelocity e F B t) := isConnection_matForm_of_smooth
    (fun a b => contMDiff_slice (isSmoothFamily_frameStarInv hF a b) t) hv
  refine ⟨hv, hw, fun i j => ?_, fun i j => ?_⟩ <;> simp only [← bracketMul_apply]
  · exact Manifold.contMDiff_bilin bracketMul (hc.isConnection t ht i).1 (hv j).1
  · exact Manifold.contMDiff_bilin bracketMul (hc.isConnection t ht i).1 (hw j).1

include hG

/-- **The forcing.** -/
theorem toPair_force {t : ℝ} (ht : t ∈ Ioo a b \ {t₀}) :
    toPair (velocityField f (crossingPath e f F B) t -
        Cylinder.frameHessian f (F t) (differenceField f 0 (crossingPath e f F B) t)) =
      crossingRest e f F G' B t + (0, matForm (crossingCofactor e f F t)
        (D t (B t) (formVelocity B t))) := by
  obtain ⟨B', δ, hδ, hB', hB'c, -, heq⟩ := hc.exists_model ht
  have hflow := fun s hs => (heq s hs).2.2
  have hlt : t - δ < t + δ := by linarith
  have htI : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨hW, hW'⟩ := isSmoothPath_unmovedVelocity hF hB' hB'c
  have hW0 : unmovedVelocity e F B' t = unmovedVelocity e F B t := by
    rw [unmovedVelocity, unmovedVelocity, (heq t htI).2.1]
  obtain ⟨hv, hvf⟩ := velocityField_eq (e := f) (isOpen_Ioo.sdiff isClosed_singleton)
    (crossingPath_smooth f hF hc).1 (crossingPath_smooth f hF hc).2 ht
  have hderiv : ∀ i x, formVelocity (crossingPath e f F B) t i x =
      matForm (matrixVelocity (crossingCofactor e f F) t) (unmovedVelocity e F B t) i x +
        matForm (crossingCofactor e f F t) (formVelocity (unmovedVelocity e F B') t) i x := by
    intro i x
    rw [← hW0]
    refine ((hasDerivAt_matForm (fun a b => (isSmoothFamily_crossing f hF a b).2.2) hW t i x
      ).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Icc_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ)] with s hs
    rw [crossingPath_eq, unmovedVelocity, unmovedVelocity, (heq s hs).2.1]
  have hcurl := starCovCurl_matForm_cofactor e (F t) (hW' t)
  rw [matForm_unmovedVelocity, (heq t htI).2.1, hW0] at hcurl
  have hadj : ∀ x, covAdjoint (F t) 0 (matForm (cofactorField e (F t))
      (unmovedVelocity e F B t)) x = (e.transition (F t) x).det •
        ∑ i, ⁅B t i x, unmovedVelocity e F B t i x⁆ := fun x => by
    rw [← hW0, covAdjoint_matForm_cofactor e (F t) (hW' t)]
    simp only [covAdjoint_zero_unmoved hG hB'c hflow htI x, (heq t htI).1]
  have hsymm : toPair ((Cylinder.frameFields f (F t)).symm
      (differenceField f 0 (crossingPath e f F B) t)) =
        ((0 : M → ℍ[ℝ]), matForm (cofactorField e (F t)) (unmovedVelocity e F B t)) := by
    rw [Cylinder.toPair_frameFields_symm, toPair_differenceField f hF hc ht, crossingPath_eq]
    refine Prod.ext (funext fun x => smul_zero _) (funext fun i => funext fun x => ?_)
    show (Cylinder.rootDensity f (F t) x)⁻¹ • _ = _
    simp only [matForm, crossingCofactor, Matrix.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, inv_smul_smul₀ (Cylinder.rootDensity_pos f (F t) x).ne']
  rw [map_sub, hvf, show toPair (formField f _ hv) = (0, _) from toPair_ofPair _ _,
    Cylinder.frameHessian_apply, Cylinder.toPair_frameFields, toPair_extendedHessianEnd, hsymm,
    snd_extendedHessian_zero]
  refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_)
  · show (0 : ℍ[ℝ]) - Cylinder.rootDensity f (F t) x • covAdjoint (F t) 0 _ x =
      -(Cylinder.rootDensity f (F t) x * (e.transition (F t) x).det) • _ + (0 : ℍ[ℝ])
    rw [hadj]
    module
  · show formVelocity (crossingPath e f F B) t i x -
      Cylinder.rootDensity f (F t) x • starCovCurl (F t) 0 _ i x =
      (matForm _ _ i x + matForm _ _ i x) + matForm _ _ i x
    rw [hderiv, hcurl]
    have hrot : formVelocity (unmovedVelocity e F B') t = starCovCurl e 0 (formVelocity B t) +
        ((fun i x => ⁅B t (i + 1) x, formVelocity B t (i + 2) x⁆ -
          ⁅B t (i + 2) x, formVelocity B t (i + 1) x⁆ + G' t (B t) i x) +
          D t (B t) (formVelocity B t)) := funext fun i => funext fun x => by
      have h := formVelocity_unmoved hF hG hB' hB'c hflow hlt htI i x
      rw [(heq t htI).2.1, (heq t htI).1] at h
      simp only [Pi.add_apply]
      rw [eq_add_of_sub_eq' h]
      abel
    rw [hrot]
    simp only [matForm, crossingCofactor, Matrix.smul_apply, smul_eq_mul, Pi.add_apply,
      Fin.sum_univ_three]
    module

omit hG

/-- **The orders of the model** are those of the velocity. -/
theorem exists_powerSum_difference_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo a b \ {t₀},
    powerSum (zeroHessian f) n (differenceField f 0 (crossingPath e f F B) t) ≤
        C * formJet e n (formVelocity B t) ∧
      formJet e n (formVelocity B t) ≤
        C * powerSum (zeroHessian f) n (differenceField f 0 (crossingPath e f F B) t) := by
  obtain ⟨P, hP, hP'⟩ := exists_powerSum_pair_le e f n
  obtain ⟨A, hA, hA'⟩ := exists_formJet_matForm_le e (isCompact_Icc (a := a) (b := b))
    (fun a b => (isSmoothFamily_crossing f hF a b).1) n
  obtain ⟨I, hI, hI'⟩ := exists_formJet_matForm_le e (isCompact_Icc (a := a) (b := b))
    (fun a b => (isSmoothFamily_crossing f hF a b).2.1) n
  refine ⟨P * A + I * P, by positivity, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hP' (differenceField f 0 (crossingPath e f F B) t)
  rw [toPair_differenceField f hF hc ht] at h1 h2
  rw [jetNorm_zero_fun, zero_add] at h1
  have hv := (contMDiff_parts hF hc ht).1
  constructor
  · refine (h1.trans (mul_le_mul_of_nonneg_left
      (hA' t (Ioo_subset_Icc_self ht.1) _ hv) hP)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (formJet_nonneg _ _)
  · rw [← matForm_crossingInverse (e := e) f (F := F) B t]
    refine ((hI' t (Ioo_subset_Icc_self ht.1) _ ((crossingPath_smooth f hF hc).2 t ht)).trans
      (mul_le_mul_of_nonneg_left h2 hI)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (powerSum_nonneg _ _ _)

include hG

omit [T2Space M] in
/-- The orders of the rest of the forcing. -/
theorem exists_crossingRest_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo a b \ {t₀}, ∀ Q : ℝ,
    (∀ i j, jetNorm e.toFun n (fun x => ⁅B t i x, formVelocity B t j x⁆) ≤ Q) →
    (∀ i j, jetNorm e.toFun n (fun x => ⁅B t i x, unmovedVelocity e F B t j x⁆) ≤ Q) →
      (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((crossingRest e f F G' B t).2 i)) ∧
      jetNorm e.toFun n (crossingRest e f F G' B t).1 +
          formJet e n (crossingRest e f F G' B t).2 ≤
        C * (Q + formJet e n (formVelocity B t) + formJet e n (G' t (B t))) := by
  have hK := isCompact_Icc (a := a) (b := b)
  obtain ⟨Φ, hΦ, hΦ'⟩ :=
    exists_jetNorm_family_smul_le (P := ℍ[ℝ]) e hK
      (φ := fun t x => -(Cylinder.rootDensity f (F t) x * (e.transition (F t) x).det))
      (isSmoothFamily_crossingRoot_det f hF) n
  have hQ' := fun a b => (isSmoothFamily_crossing f hF a b).2.2
  obtain ⟨A, hA, hA'⟩ := exists_formJet_matForm_le e hK hQ' n
  obtain ⟨V, hV, hV'⟩ :=
    exists_formJet_matForm_le e hK (isSmoothFamily_matrixVelocity hQ') n
  obtain ⟨W, hW, hW'⟩ := exists_formJet_matForm_le e hK (T := fun t => frameStarInv e (F t))
    (isSmoothFamily_frameStarInv hF) n
  refine ⟨3 * Φ + 6 * A + V * W + A, by positivity, fun t ht Q h1 h2 => ?_⟩
  have htK : t ∈ Icc a b := Ioo_subset_Icc_self ht.1
  obtain ⟨hv, hw, hbv, hbw⟩ := contMDiff_parts hF hc ht
  have hQ0 : 0 ≤ Q := (jetNorm_nonneg _ _).trans (h1 0 0)
  have hg' := (hG.isConnection t _ (hc.isConnection t ht)).2
  set T : Form M := fun i => (fun x => ⁅B t (i + 1) x, formVelocity B t (i + 2) x⁆) -
    fun x => ⁅B t (i + 2) x, formVelocity B t (i + 1) x⁆
  have hT : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (T i) := fun i => (hbv _ _).sub (hbv _ _)
  have hTg : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((T + G' t (B t)) i) := fun i =>
    (hT i).add (hg' i).1
  have hTc : IsConnection (T + G' t (B t)) := fun i => ⟨hTg i, fun x => by
    simp [T, Ring.lie_def, (hc.isConnection t ht _).2 x, (hv _).2 x, (hg' i).2 x]
    ring⟩
  have hs : ∀ {S : M → Matrix (Fin 3) (Fin 3) ℝ}, (∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x =>
      S x a b) → ∀ {w : Form M}, IsConnection w → ∀ i,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (matForm S w i) :=
    fun hS _ hw i => (isConnection_matForm_of_smooth hS hw i).1
  have hrest : (crossingRest e f F G' B t).2 =
      matForm (matrixVelocity (crossingCofactor e f F) t) (unmovedVelocity e F B t) +
        matForm (crossingCofactor e f F t) (T + G' t (B t)) := rfl
  have hm1 := hs (fun a b => contMDiff_slice (isSmoothFamily_matrixVelocity hQ' a b) t) hw
  have hm2 := hs (fun a b => contMDiff_slice (hQ' a b) t) hTc
  refine ⟨fun i => hrest ▸ (hm1 i).add (hm2 i), ?_⟩
  have hfn : jetNorm e.toFun n (crossingRest e f F G' B t).1 ≤ Φ * (3 * Q) := by
    refine (hΦ' t htK _ (contMDiff_finsetSum fun i _ => hbw i i)).trans
      (mul_le_mul_of_nonneg_left ?_ hΦ)
    rw [show (fun x => ∑ i, ⁅B t i x, unmovedVelocity e F B t i x⁆) =
        ∑ i, fun x => ⁅B t i x, unmovedVelocity e F B t i x⁆ from
      funext fun x => by simp only [Finset.sum_apply]]
    exact (jetNorm_sum_le e.isFrame n _ fun i => hbw i i).trans
      ((Finset.sum_le_sum fun i _ => h2 i i).trans_eq (by simp))
  have hTQ : formJet e n T ≤ 6 * Q := by
    refine (Finset.sum_le_sum (g := fun _ => 2 * Q) fun i _ => ?_).trans_eq (by simp; ring)
    exact (jetNorm_sub_le e.isFrame n (hbv _ _) (hbv _ _)).trans
      (by linarith [h1 (i + 1) (i + 2), h1 (i + 2) (i + 1)])
  have hform : formJet e n (crossingRest e f F G' B t).2 ≤
      V * (W * formJet e n (formVelocity B t)) + A * (6 * Q + formJet e n (G' t (B t))) := by
    rw [hrest]
    refine (formJet_add_le n hm1 hm2).trans (add_le_add
      ((hV' t htK _ hw).trans (mul_le_mul_of_nonneg_left (hW' t htK _ hv) hV))
      ((hA' t htK _ hTc).trans (mul_le_mul_of_nonneg_left ?_ hA)))
    exact (formJet_add_le n hT fun i => (hg' i).1).trans (add_le_add hTQ le_rfl)
  have h0 := formJet_nonneg (e := e) n (formVelocity B t)
  have h0' := formJet_nonneg (e := e) n (G' t (B t))
  nlinarith [mul_nonneg hΦ h0, mul_nonneg hΦ h0', mul_nonneg hA h0, mul_nonneg hA hQ0,
    mul_nonneg (mul_nonneg hV hW) hQ0, mul_nonneg (mul_nonneg hV hW) h0', mul_nonneg hA h0']

/-- The orders of the forcing by those of its parts. -/
theorem exists_force_parts_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo a b \ {t₀}, ∀ Q : ℝ,
    (∀ i j, jetNorm e.toFun n (fun x => ⁅B t i x, formVelocity B t j x⁆) ≤ Q) →
    (∀ i j, jetNorm e.toFun n (fun x => ⁅B t i x, unmovedVelocity e F B t j x⁆) ≤ Q) →
      powerSum (zeroHessian f) n (velocityField f (crossingPath e f F B) t -
          Cylinder.frameHessian f (F t) (differenceField f 0 (crossingPath e f F B) t)) ≤
        C * (Q + formJet e n (formVelocity B t) + formJet e n (G' t (B t)) +
          formJet e n (D t (B t) (formVelocity B t))) := by
  obtain ⟨P, hP, hP'⟩ := exists_powerSum_pair_le e f n
  obtain ⟨C, hC, hC'⟩ := exists_crossingRest_le f hF hG hc n
  obtain ⟨A, hA, hA'⟩ := exists_formJet_matForm_le e (isCompact_Icc (a := a) (b := b))
    (fun a b => (isSmoothFamily_crossing f hF a b).2.2) n
  refine ⟨P * (C + A), by positivity, fun t ht Q h1 h2 => ?_⟩
  obtain ⟨hs, hle⟩ := hC' t ht Q h1 h2
  have hD := hG.isConnection_deriv t _ _ (hc.isConnection t ht) (contMDiff_parts hF hc ht).1
  refine ((hP' _).1.trans (mul_le_mul_of_nonneg_left ?_ hP)).trans_eq (mul_assoc _ _ _).symm
  rw [toPair_force f hF hG hc ht, Prod.fst_add, Prod.snd_add, add_zero]
  refine (add_le_add le_rfl ((formJet_add_le n hs fun i =>
    (isConnection_matForm_of_smooth (fun a b => contMDiff_slice
      (isSmoothFamily_crossing f hF a b).2.2 t) hD i).1).trans
    (add_le_add le_rfl (hA' t (Ioo_subset_Icc_self ht.1) _ hD)))).trans ?_
  have hQ0 : 0 ≤ Q := (jetNorm_nonneg _ _).trans (h1 0 0)
  nlinarith [mul_nonneg hC (formJet_nonneg (e := e) n (D t (B t) (formVelocity B t))),
    mul_nonneg hA hQ0, mul_nonneg hA (formJet_nonneg (e := e) n (formVelocity B t)),
    mul_nonneg hA (formJet_nonneg (e := e) n (G' t (B t)))]

omit hG

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The solution, its velocity, `W` and the model are bounded in the supremum. -/
theorem exists_sup_bounds : ∃ S : ℝ, 0 ≤ S ∧ ∀ t ∈ Ioo a b \ {t₀}, ∀ i x,
    ‖B t i x‖ ≤ S ∧ ‖formVelocity B t i x‖ ≤ S ∧ ‖unmovedVelocity e F B t i x‖ ≤ S ∧
      ‖crossingPath e f F B t i x‖ ≤ S := by
  obtain ⟨V, R, hV, hR, hb⟩ := hc.exists_bounds
  have hK := (isCompact_Icc (a := a) (b := b)).prod (isCompact_univ (X := M))
  choose w hw using fun i j => hK.exists_bound_of_continuousOn
    (f := fun p : ℝ × M => frameStarInv e (F p.1) p.2 i j)
    (isSmoothFamily_frameStarInv hF i j).continuous.continuousOn
  choose m hm using fun i j => hK.exists_bound_of_continuousOn
    (f := fun p : ℝ × M => crossingMatrix e f F p.1 p.2 i j)
    (isSmoothFamily_crossing f hF i j).1.continuous.continuousOn
  set W := ∑ p : Fin 3 × Fin 3, (|w p.1 p.2| + |m p.1 p.2|)
  have hW : ∀ i j, |w i j| ≤ W ∧ |m i j| ≤ W := fun i j =>
    have h := Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 => |w p.1 p.2| + |m p.1 p.2|)
      (fun p _ => by positivity) (Finset.mem_univ (i, j))
    ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,
      (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0 0).1
  refine ⟨R + V + W * (3 * V), by positivity, fun t ht i x => ?_⟩
  have hp : (t, x) ∈ Icc a b ×ˢ (univ : Set M) := ⟨Ioo_subset_Icc_self ht.1, trivial⟩
  have h3 : ∑ j, ‖formVelocity B t j x‖ ≤ 3 * V :=
    (Finset.sum_le_sum fun j _ => (hb t ht j x).1).trans_eq (by simp)
  have hWV : 0 ≤ W * (3 * V) := by positivity
  refine ⟨by linarith [(hb t ht i x).2], by linarith [(hb t ht i x).1], ?_, ?_⟩
  · refine ((norm_matForm_le (fun a' b' => ((Real.norm_eq_abs _).symm.trans_le
      ((hw a' b' _ hp).trans (le_abs_self _))).trans (hW a' b').1) _ i).trans
      (mul_le_mul_of_nonneg_left h3 hW0)).trans (le_add_of_nonneg_left (by positivity))
  · refine ((norm_matForm_le (fun a' b' => ((Real.norm_eq_abs _).symm.trans_le
      ((hm a' b' _ hp).trans (le_abs_self _))).trans (hW a' b').2) _ i).trans
      (mul_le_mul_of_nonneg_left h3 hW0)).trans (le_add_of_nonneg_left (by positivity))

include hG

/-- **The model and the forcing are bounded** in square mean, the model also in the supremum. -/
theorem exists_force_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo a b \ {t₀},
    ‖differenceField f 0 (crossingPath e f F B) t‖ ≤ C ∧
    ‖velocityField f (crossingPath e f F B) t -
      Cylinder.frameHessian f (F t) (differenceField f 0 (crossingPath e f F B) t)‖ ≤ C ∧
    ∀ x, ‖differenceField f 0 (crossingPath e f F B) t x‖ ≤ C := by
  obtain ⟨S, hS, hS'⟩ := exists_sup_bounds f hF hc
  obtain ⟨U, hU, hU'⟩ := exists_powerSum_difference_le f hF hc 0
  obtain ⟨P, hP, hP'⟩ := exists_force_parts_le f hF hG hc 0
  obtain ⟨c, hc0, hc'⟩ := exists_formJet_zero_le_of_norm_le (e := e)
  obtain ⟨Cf, hCf, hCf'⟩ := exists_norm_formField_apply_le (e := f)
  set N := meanNorm e.toFun fun _ : M => (1 : ℝ)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  set Q := ‖bracketMul‖ * S * S * N
  refine ⟨U * (c * S) + P * (Q + c * S + c * |K 0| + |K 0| * (c * S)) + Cf * S, by positivity,
    fun t ht => ?_⟩
  have hv := fun i x => (hS' t ht i x).2.1
  have hv0 : formJet e 0 (formVelocity B t) ≤ c * S := hc' _ S hS hv
  have h0 : ∀ u : PairFields f, ‖u‖ = powerSum (zeroHessian f) 0 u := fun u => by
    simp [powerSum]
  have hbr : ∀ {u : Form M}, (∀ i x, ‖u i x‖ ≤ S) → ∀ i j,
      jetNorm e.toFun 0 (fun x => ⁅B t i x, u j x⁆) ≤ Q := fun {u} hu i j => by
    refine (meanNorm_le_mul e.isFrame (g := fun _ : M => (1 : ℝ)) continuous_const
      (C := ‖bracketMul‖ * S * S) (by positivity) fun x => ?_)
    rw [norm_one, mul_one, ← bracketMul_apply]
    exact (bracketMul.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (hS' t ht i x).1 (norm_nonneg _)) (hu j x) (norm_nonneg _) (by positivity))
  have hA := hc.isConnection t ht
  have hforce := hP' t ht Q (hbr hv) (hbr fun i x => (hS' t ht i x).2.2.1)
  have hg0 : formJet e 0 (G' t (B t)) ≤ c * |K 0| := hc' _ _ (abs_nonneg _) fun i x =>
    (hG.bound t _ hA i x).2.trans (le_abs_self _)
  have hd0 : formJet e 0 (D t (B t) (formVelocity B t)) ≤ |K 0| * (c * S) :=
    (hG.deriv_zero t _ _ hA (contMDiff_parts hF hc ht).1).trans
      (mul_le_mul (le_abs_self _) hv0 (formJet_nonneg _ _) (abs_nonneg _))
  have hn1 : 0 ≤ U * (c * S) := by positivity
  have hn2 : 0 ≤ P * (Q + c * S + c * |K 0| + |K 0| * (c * S)) := by positivity
  have hn3 : 0 ≤ Cf * S := by positivity
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [h0]
    exact ((hU' t ht).1.trans (mul_le_mul_of_nonneg_left hv0 hU)).trans (by linarith)
  · rw [h0]
    exact (hforce.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add le_rfl hv0) hg0) hd0) hP)).trans (by linarith)
  · have h : IsConnection (crossingPath e f F B t - 0) := by
      rw [sub_zero]; exact (crossingPath_smooth f hF hc).2 t ht
    rw [differenceField, dif_pos h]
    exact (hCf' _ h S (fun i x => by rw [sub_zero]; exact (hS' t ht i x).2.2.2) x).trans
      (by linarith)

/-- **The forcing in the first order**: a part that grows like the root of the second orders and
the derivative of the gradient along the model, linear in it. -/
theorem exists_force_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo a b \ {t₀},
    ∃ (L : End ℝ (PairFields f)) (z : PairFields f),
      velocityField f (crossingPath e f F B) t -
          Cylinder.frameHessian f (F t) (differenceField f 0 (crossingPath e f F B) t) =
        z + L (differenceField f 0 (crossingPath e f F B) t) ∧
      powerSum (zeroHessian f) 1 z ≤ C * (1 + formJet e 1 (B t) +
        formJet e 1 (formVelocity B t) + √(formJet e 1 (B t) * formJet e 2 (B t))) ∧
      (∀ y, ‖L y‖ ≤ C * ‖y‖) ∧
      ∀ y, powerSum (zeroHessian f) 1 (L y) ≤
        C * (1 + √(formJet e 1 (B t) * formJet e 2 (B t))) *
          √(powerSum (zeroHessian f) 1 y * powerSum (zeroHessian f) 2 y) := by
  have hK := isCompact_Icc (a := a) (b := b)
  have hQ := fun a b => (isSmoothFamily_crossing f hF a b).2.2
  have hI := fun a b => (isSmoothFamily_crossing f hF a b).2.1
  obtain ⟨S, hS, hS'⟩ := exists_sup_bounds f hF hc
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_crossingRest_le f hF hG hc 1
  obtain ⟨W, hW, hW'⟩ := exists_formJet_matForm_le e hK (T := fun t => frameStarInv e (F t))
    (isSmoothFamily_frameStarInv hF) 1
  obtain ⟨P₀, hP₀, hP₀'⟩ := exists_powerSum_pair_le e f 0
  obtain ⟨P₁, hP₁, hP₁'⟩ := exists_powerSum_pair_le e f 1
  obtain ⟨P₂, hP₂, hP₂'⟩ := exists_powerSum_pair_le e f 2
  obtain ⟨A₀, hA₀, hA₀'⟩ := exists_formJet_matForm_le e hK hQ 0
  obtain ⟨A₁, hA₁, hA₁'⟩ := exists_formJet_matForm_le e hK hQ 1
  obtain ⟨I₀, hI₀, hI₀'⟩ := exists_formJet_matForm_le e hK hI 0
  obtain ⟨I₁, hI₁, hI₁'⟩ := exists_formJet_matForm_le e hK hI 1
  obtain ⟨I₂, hI₂, hI₂'⟩ := exists_formJet_matForm_le e hK hI 2
  set E := I₁ * P₁ + I₂ * P₂
  have hE : 0 ≤ E := by positivity
  set C₁ := P₁ * (R₁ * (‖bracketMul‖ * S * (W + 2) + 1 + |K 1|))
  set C₂ := P₀ * (A₀ * (|K 0| * (I₀ * P₀)))
  set C₃ := P₁ * (A₁ * (|K 1| * E))
  refine ⟨C₁ + C₂ + C₃, by positivity, fun t ht => ?_⟩
  have htK : t ∈ Icc a b := Ioo_subset_Icc_self ht.1
  have hA := hc.isConnection t ht
  obtain ⟨hv, hw, -, -⟩ := contMDiff_parts hF hc ht
  set L := crossingDerivMap f hF hG t hA
  set u := differenceField f 0 (crossingPath e f F B) t
  refine ⟨L, velocityField f (crossingPath e f F B) t - Cylinder.frameHessian f (F t) u - L u,
    (sub_add_cancel _ _).symm, ?_, fun y => ?_, fun y => ?_⟩
  · set β := formJet e 1 (B t)
    set ν := formJet e 1 (formVelocity B t)
    set σ := √(β * formJet e 2 (B t))
    have hβ : 0 ≤ β := formJet_nonneg _ _
    have hν : 0 ≤ ν := formJet_nonneg _ _
    have hσ : 0 ≤ σ := Real.sqrt_nonneg _
    have hbr : ∀ {v : Form M}, IsConnection v → (∀ i x, ‖v i x‖ ≤ S) →
        formJet e 1 v ≤ (W + 1) * ν → ∀ i j,
        jetNorm e.toFun 1 (fun x => ⁅B t i x, v j x⁆) ≤
          ‖bracketMul‖ * S * (W + 2) * (β + ν) := fun {v} hv hvS hv1 i j => by
      simp only [← bracketMul_apply]
      refine (jetNorm_one_bilin_le_sup bracketMul (hA i).1 (hv j).1 (fun x => (hS' t ht i x).1)
        (hvS j) hS hS).trans ?_
      rw [← mul_add, ← mul_assoc, mul_assoc (‖bracketMul‖ * S)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [(jetNorm_le_formJet (e := e) 1 v j).trans hv1,
        jetNorm_le_formJet (e := e) 1 (B t) i, mul_nonneg hW hβ]
    obtain ⟨-, hle⟩ := hR₁' t ht _
      (hbr hv (fun i x => (hS' t ht i x).2.1) (le_mul_of_one_le_left hν (by linarith)))
      (hbr hw (fun i x => (hS' t ht i x).2.2.1)
        ((hW' t htK _ hv).trans (mul_le_mul_of_nonneg_right (by linarith) hν)))
    have hz : toPair (velocityField f (crossingPath e f F B) t -
        Cylinder.frameHessian f (F t) u - L u) = crossingRest e f F G' B t := by
      rw [map_sub, toPair_force f hF hG hc ht, toPair_crossingDerivMap,
        toPair_differenceField f hF hc ht, matForm_crossingInverse, add_sub_cancel_right]
    have h1 := (hP₁' (velocityField f (crossingPath e f F B) t -
      Cylinder.frameHessian f (F t) u - L u)).1
    rw [hz] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left
      (c := (‖bracketMul‖ * S * (W + 2) + 1 + |K 1|) * (1 + β + ν + σ)) ?_ hR₁)) hP₁).trans ?_)
    · have hg' := (hG.jet_one t _ hA).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self (K 1)) (by positivity))
      have hm : 0 ≤ ‖bracketMul‖ * S * (W + 2) := by positivity
      nlinarith [mul_nonneg hm hσ, mul_nonneg (abs_nonneg (K 1)) (add_nonneg hβ hν)]
    · rw [← mul_assoc, ← mul_assoc, mul_assoc P₁ R₁]
      exact mul_le_mul_of_nonneg_right (by linarith [(by positivity : (0 : ℝ) ≤ C₂),
        (by positivity : (0 : ℝ) ≤ C₃)]) (by positivity)
  · obtain ⟨hw', -⟩ := isConnection_crossingDeriv f hF hG t hA y
    have h1 := (hP₀' (L y)).1
    rw [toPair_crossingDerivMap, jetNorm_zero_fun, zero_add] at h1
    have h0 : ∀ v : PairFields f, ‖v‖ = powerSum (zeroHessian f) 0 v := fun v => by simp [powerSum]
    rw [h0, h0]
    refine (h1.trans (mul_le_mul_of_nonneg_left ((hA₀' t htK _
      (hG.isConnection_deriv t _ _ hA hw')).trans (mul_le_mul_of_nonneg_left
        (c := |K 0| * (I₀ * P₀) * powerSum (zeroHessian f) 0 y) ?_ hA₀)) hP₀)).trans ?_
    · rw [mul_assoc, mul_assoc]
      exact (hG.deriv_zero t _ _ hA hw').trans (mul_le_mul (le_abs_self _)
        ((hI₀' t htK _ (isSmoothPair_toPair y).2.2).trans
          (mul_le_mul_of_nonneg_left (hP₀' y).2 hI₀)) (formJet_nonneg _ _) (abs_nonneg _))
    · rw [← mul_assoc, ← mul_assoc, mul_assoc P₀ A₀]
      exact mul_le_mul_of_nonneg_right (by linarith [(by positivity : (0 : ℝ) ≤ C₁),
        (by positivity : (0 : ℝ) ≤ C₃)]) (powerSum_nonneg _ _ _)
  · obtain ⟨hw', -⟩ := isConnection_crossingDeriv f hF hG t hA y
    have hy := (isSmoothPair_toPair y).2.2
    have h1 := (hP₁' (L y)).1
    rw [toPair_crossingDerivMap, jetNorm_zero_fun, zero_add] at h1
    set σ := √(formJet e 1 (B t) * formJet e 2 (B t))
    set p := √(powerSum (zeroHessian f) 1 y * powerSum (zeroHessian f) 2 y)
    refine (h1.trans (mul_le_mul_of_nonneg_left ((hA₁' t htK _
      (hG.isConnection_deriv t _ _ hA hw')).trans (mul_le_mul_of_nonneg_left
        (c := |K 1| * E * ((1 + σ) * p)) ?_ hA₁)) hP₁)).trans ?_
    · refine (hG.deriv_one t _ _ hA hw').trans ((mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self _) (by positivity)) (sqrt_mul_le_mul_sqrt hE (powerSum_nonneg _ _ _)
          (formJet_nonneg _ _) ?_ ?_) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))
      · exact ((hI₁' t htK _ hy).trans (mul_le_mul_of_nonneg_left (hP₁' y).2 hI₁)).trans
          ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by positivity)) (powerSum_nonneg _ _ _)))
      · exact ((hI₂' t htK _ hy).trans (mul_le_mul_of_nonneg_left (hP₂' y).2 hI₂)).trans
          ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (powerSum_nonneg _ _ _)))
    · rw [← mul_assoc, ← mul_assoc, mul_assoc P₁ A₁, mul_assoc (C₁ + C₂ + C₃)]
      exact mul_le_mul_of_nonneg_right (by linarith [(by positivity : (0 : ℝ) ≤ C₁),
        (by positivity : (0 : ℝ) ≤ C₂)]) (by positivity)

/-- **The forcing in the orders from two on.** -/
theorem exists_force_le [ConnectedSpace M] {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Ioo a b \ {t₀},
      powerSum (zeroHessian f) n (velocityField f (crossingPath e f F B) t -
          Cylinder.frameHessian f (F t) (differenceField f 0 (crossingPath e f F B) t)) ≤
        C * (1 + formJet e n (B t)) ^ (n + 1) * (1 + formJet e n (formVelocity B t)) := by
  obtain ⟨Cb, hCb, hb⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin
    bracketMul n hn
  obtain ⟨P, hP, hP'⟩ := exists_force_parts_le f hF hG hc n
  obtain ⟨W, hW, hW'⟩ := exists_formJet_matForm_le e (isCompact_Icc (a := a) (b := b))
    (T := fun t => frameStarInv e (F t)) (isSmoothFamily_frameStarInv hF) n
  refine ⟨P * (Cb * (W + 1) + 1 + |K n| + |K n|), by positivity, fun t ht => ?_⟩
  set β := formJet e n (B t)
  set ν := formJet e n (formVelocity B t)
  have hβ : 0 ≤ β := formJet_nonneg _ _
  have hν : 0 ≤ ν := formJet_nonneg _ _
  have hA := hc.isConnection t ht
  obtain ⟨hv, hw, -, -⟩ := contMDiff_parts hF hc ht
  have hbr : ∀ {v : Form M}, IsConnection v → formJet e n v ≤ (W + 1) * ν → ∀ i j,
      jetNorm e.toFun n (fun x => ⁅B t i x, v j x⁆) ≤ Cb * (W + 1) * (β * ν) :=
    fun {v} hv hvn i j => by
      simp only [← bracketMul_apply]
      refine (hb _ (hA i).1 _ (hv j).1).trans ((mul_le_mul_of_nonneg_left (mul_le_mul
        (jetNorm_le_formJet n _ i) ((jetNorm_le_formJet n v j).trans hvn) (jetNorm_nonneg _ _)
        (formJet_nonneg _ _)) hCb).trans_eq ?_)
      ring
  refine (hP' t ht _ (hbr hv (le_mul_of_one_le_left hν (by linarith)))
    (hbr hw ((hW' t (Ioo_subset_Icc_self ht.1) _ hv).trans
      (mul_le_mul_of_nonneg_right (by linarith) hν)))).trans ?_
  rw [mul_assoc P, mul_assoc P]
  refine mul_le_mul_of_nonneg_left ?_ hP
  set q := (1 + β) ^ (n + 1) * (1 + ν)
  have h1 : 1 ≤ 1 + β := le_add_of_nonneg_right hβ
  have hn0 : 1 ≤ (1 + β) ^ (n + 1) := one_le_pow₀ h1
  have hν1 : 1 ≤ 1 + ν := le_add_of_nonneg_right hν
  have hnn : (1 + β) ^ n ≤ (1 + β) ^ (n + 1) := pow_le_pow_right₀ h1 n.le_succ
  have h2 : β * ν ≤ q := mul_le_mul ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ h1 n.succ_ne_zero)) (le_add_of_nonneg_left zero_le_one) hν (by positivity)
  have h3 : ν ≤ q := (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by linarith) hn0)
  have h4 : formJet e n (G' t (B t)) ≤ |K n| * q :=
    ((hG.jet n hn t _ hA).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity))).trans (mul_le_mul_of_nonneg_left
        (hnn.trans (le_mul_of_one_le_right (by positivity) hν1)) (abs_nonneg _))
  have h5 : formJet e n (D t (B t) (formVelocity B t)) ≤ |K n| * q := by
    refine (hG.deriv_jet n hn t _ _ hA hv).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hν).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hnn (le_add_of_nonneg_left zero_le_one) hν
      (by positivity)) (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ Cb * (W + 1) by positivity)]

end IsMovingCrossing

end FarTopology.InstantonClosed
