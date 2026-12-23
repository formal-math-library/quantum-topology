/-
The reversed data seen from the first frame, and the gradients of the composite in every order.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingGradient
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingRays
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionComposite
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedComposite

/-!
# The data of the composite in the fields of the first frame

Reversed data act in the components of the first frame by gradients moved from the second, and
with them the field and the linearised operator of their frames are theirs.  So on every order the
gradients are smooth maps with derivatives bounded on balls, as for interpolating data.  The
composite is one of the two translated on either side of the middle, where both are the second
perturbation, so its equation and its gradient maps are theirs.

* `FarTopology.InstantonClosed.reversedGradient`: the gradients of reversed data.
* `FarTopology.InstantonClosed.movingTerm_comp_add`: the translated field.
* `FarTopology.InstantonClosed.exists_reversedGradientMaps`: their maps on an order.
* `FarTopology.InstantonClosed.exists_compositeGradientMaps`: those of the composite.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Calculus

variable {Y Z Y' Z' : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z']
  [NormedSpace ℝ Z']

/-- A family with derivatives bounded on balls uniformly in the time, between linear maps. -/
theorem exists_bound_conj_uncurry {Ψ : ℝ → Y' → Z'} (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ))
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ t x, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (Function.uncurry Ψ) (t, x)‖ ≤ C)
    (U : Y →L[ℝ] Y') (V : Z' →L[ℝ] Z) :
    ContDiff ℝ ∞ (Function.uncurry fun t x => V (Ψ t (U x))) ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ t x, ‖x‖ ≤ R →
        ‖iteratedFDeriv ℝ k (Function.uncurry fun t x => V (Ψ t (U x))) (t, x)‖ ≤ C) ∧
      ∀ t x v, fderiv ℝ (fun y => V (Ψ t (U y))) x v = V (fderiv ℝ (Ψ t) (U x) (U v)) := by
  set I := (ContinuousLinearMap.fst ℝ ℝ Y).prod (U.comp (ContinuousLinearMap.snd ℝ ℝ Y))
  set f := Function.uncurry Ψ
  have hfI : ContDiff ℝ ∞ (f ∘ I) := hΨ.comp I.contDiff
  refine ⟨V.contDiff.comp hfI, fun k R => ?_, fun t x v => ?_⟩
  · obtain ⟨C, hC⟩ := hb k (‖U‖ * R)
    refine ⟨‖V‖ * (|C| * ‖I‖ ^ k), fun t x hx => ?_⟩
    show ‖iteratedFDeriv ℝ k (V ∘ (f ∘ I)) (t, x)‖ ≤ _
    refine (V.norm_iteratedFDeriv_comp_left hfI.contDiffAt
      (WithTop.coe_le_coe.2 le_top)).trans (mul_le_mul_of_nonneg_left ?_ V.opNorm_nonneg)
    rw [I.iteratedFDeriv_comp_right hΨ (t, x) (i := k) (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right ((hC t (U x) ((U.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx U.opNorm_nonneg))).trans (le_abs_self C)) (by positivity)
  · exact DFunLike.congr_fun (HasFDerivAt.fderiv (f := fun y => V (Ψ t (U y)))
      (V.hasFDerivAt.comp x (((differentiable_of_uncurry hΨ).1 t (U x)).hasFDerivAt.comp x
        U.hasFDerivAt))) v

/-- Two families which agree where they meet glue to one with derivatives bounded on balls. -/
theorem exists_bound_gluedField {Ψ Ψ' : ℝ → Y → Z} (hm : ∀ s, 1 ≤ s → Ψ s = Ψ 1)
    (hm' : ∀ s, s ≤ -1 → Ψ' s = Ψ 1)
    (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ))
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ t x, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (Function.uncurry Ψ) (t, x)‖ ≤ C)
    (hΨ' : ContDiff ℝ ∞ (Function.uncurry Ψ'))
    (hb' : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ t x, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (Function.uncurry Ψ') (t, x)‖ ≤ C) {T : ℝ} (hT : 2 ≤ T) :
    ContDiff ℝ ∞ (fun z : ℝ × Y => gluedField Ψ Ψ' T z.1 z.2) ∧
      ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Y, ‖z.2‖ ≤ r →
        ‖iteratedFDeriv ℝ l (fun z : ℝ × Y => gluedField Ψ Ψ' T z.1 z.2) z‖ ≤ C := by
  set G := fun z : ℝ × Y => gluedField Ψ Ψ' T z.1 z.2
  have hl : ∀ z : ℝ × Y, z.1 < 1 →
      G =ᶠ[𝓝 z] fun y => Function.uncurry Ψ (y + (T, 0)) := fun z hz =>
    ((continuous_fst.tendsto z).eventually (eventually_lt_nhds hz)).mono fun y hy => by
      show gluedField Ψ Ψ' T y.1 y.2 = _
      rw [gluedField_eq_left hm hm' (by linarith)]
      simp [Function.uncurry]
  have hr : ∀ z : ℝ × Y, -1 < z.1 →
      G =ᶠ[𝓝 z] fun y => Function.uncurry Ψ' (y + (-T, 0)) := fun z hz =>
    ((continuous_fst.tendsto z).eventually (eventually_gt_nhds hz)).mono fun y hy => by
      show gluedField Ψ Ψ' T y.1 y.2 = _
      rw [gluedField_eq_right hm hm' (by linarith)]
      simp [Function.uncurry, sub_eq_add_neg]
  have hs : ∀ c : ℝ × Y, ContDiff ℝ ∞ fun y : ℝ × Y => y + c := fun c =>
    contDiff_id.add contDiff_const
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun l r => ?_⟩
  · rcases lt_or_ge z.1 1 with h | h
    · exact ((hΨ.comp (hs _)).contDiffAt (x := z)).congr_of_eventuallyEq (hl z h)
    · exact ((hΨ'.comp (hs _)).contDiffAt (x := z)).congr_of_eventuallyEq (hr z (by linarith))
  · obtain ⟨C, hC⟩ := hb l r
    obtain ⟨C', hC'⟩ := hb' l r
    refine ⟨max C C', fun z hz => ?_⟩
    rcases lt_or_ge z.1 1 with h | h
    · rw [((hl z h).iteratedFDeriv ℝ l).self_of_nhds, iteratedFDeriv_comp_add_right]
      exact (hC _ _ (by simpa using hz)).trans (le_max_left _ _)
    · rw [((hr z (by linarith)).iteratedFDeriv ℝ l).self_of_nhds, iteratedFDeriv_comp_add_right]
      exact (hC' _ _ (by simpa using hz)).trans (le_max_right _ _)

end Calculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

section Translate

variable {F F' : ℝ → OrientedFrame o} {G G' : ℝ → Form M → Form M} {t c : ℝ}
  (hFF : ∀ᶠ s in 𝓝 t, F s = F' (s + c))

include hFF

/-- The velocity of translated frames. -/
theorem pathVelocity_comp_add : pathVelocity e F t = pathVelocity e F' (t + c) := by
  rw [pathVelocity_congr (F' := fun s => F' (s + c)) hFF]
  funext x
  simp only [pathVelocity]
  congr 2
  funext a b
  exact deriv_comp_add_const (fun s => e.transition (F' s) x a b) c t

/-- The field of translated data. -/
theorem pathField_comp_add (hGG : G t = G' (t + c)) (A : Form M) :
    pathField e F G t A = pathField e F' G' (t + c) A := by
  rw [pathField, pathField, pathVelocity_comp_add hFF, pathGradient, pathGradient,
    hFF.self_of_nhds, hGG]

/-- The linearised operator of translated data. -/
theorem pathOperatorAt_comp_add (hGG : G t = G' (t + c)) (A : Form M) (u : Pair M) :
    pathOperatorAt e F G t A u = pathOperatorAt e F' G' (t + c) A u := by
  simp only [pathOperatorAt, pathVelocity_comp_add hFF, pathGradient, hFF.self_of_nhds, hGG]

/-- The drift of translated frames. -/
theorem driftTerm_comp_add : driftTerm e F t = driftTerm e F' (t + c) := by
  funext x
  have hd : deriv (fun s => rootDensity e (F s) x) t =
      deriv (fun s => rootDensity e (F' s) x) (t + c) := by
    rw [← deriv_comp_add_const (fun s => rootDensity e (F' s) x) c t]
    exact EventuallyEq.deriv_eq (hFF.mono fun s hs => by simp [hs])
  simp only [driftTerm, hd, pathVelocity_comp_add hFF, hFF.self_of_nhds]

variable [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field on the fields of translated data. -/
theorem movingTerm_comp_add (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hF' : ∀ a b, IsSmoothFamily fun t x => e.transition (F' t) x a b)
    (hG : ∀ t b, IsConnection b → IsConnection (G t b))
    (hG' : ∀ t b, IsConnection b → IsConnection (G' t b)) (hGG : G t = G' (t + c))
    (u : PairFields e) :
    movingTerm e F hF hG t u = movingTerm e F' hF' hG' (t + c) u :=
  movingTerm_congr hF hF' hG hG' (driftTerm_comp_add hFF) hFF.self_of_nhds hGG u

end Translate

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π)

/-- The gradients of reversed data in the components of the first frame. -/
def reversedGradient (t : ℝ) (A : Form M) : Form M :=
  matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x).transpose)
    (K.baseGradient t (matForm (e.transition e') A))

/-- The gradient of the composite is that of either piece translated. -/
theorem concatGradient_eq_gluedField (T : ℝ) :
    concatGradient H K T = gluedField H.baseGradient (reversedGradient K) T := by
  funext t A
  simp only [concatGradient, gluedField]
  split <;> rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The cofactors back to the first frame. -/
theorem cofactorField_eq_inv_det_smul :
    cofactorField e' e = fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x).transpose := by
  funext x
  have hu : IsUnit (e.transition e' x).det := (det_transition_pos e e' x).ne'.isUnit
  rw [cofactorField, ← congrFun (inv_transition e e') x, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _
      (by rwa [Matrix.det_transpose])]

/-- The gradients of reversed data keep connections. -/
theorem isConnection_reversedGradient (t : ℝ) {A : Form M} (hA : IsConnection A) :
    IsConnection (reversedGradient K t A) := by
  rw [reversedGradient, ← cofactorField_eq_inv_det_smul]
  exact isConnection_matForm_cofactor e' e
    (isConnection_baseGradient K t (isConnection_matForm e e' hA))

/-- The gradients of the composite keep connections. -/
theorem isConnection_concatGradient (T t : ℝ) {A : Form M} (hA : IsConnection A) :
    IsConnection (concatGradient H K T t A) := by
  rw [concatGradient_eq_gluedField, gluedField]
  split
  · exact isConnection_baseGradient H _ hA
  · exact isConnection_reversedGradient K _ hA

/-- Near the middle both gradients are that of the second perturbation. -/
theorem reversedGradient_eq_baseGradient {r s : ℝ} (hr : r ≤ 0) (hs : 1 ≤ s) :
    reversedGradient K r = H.baseGradient s := by
  have h1 : K.coeff r = 0 := coeff_eq_zero_of_notMem_Ioo K fun h => hr.not_gt h.1
  have h2 : H.coeff s = 0 := coeff_eq_zero_of_notMem_Ioo H fun h => hs.not_gt h.2
  funext A
  simp only [reversedGradient, Homotopy.baseGradient, h1, h2,
    Real.smoothTransition.zero_of_nonpos hr, Real.smoothTransition.one_of_one_le hs]
  simp
  simp only [show (fun (_ : Fin 3) (_ : M) => (0 : ℍ[ℝ])) = 0 from rfl, add_zero]

omit H in
/-- Seen from the first frame the velocity of reversed data is theirs. -/
theorem pathVelocity_reversed (t : ℝ) : pathVelocity e K.frame t = K.frameVelocity t := by
  simpa using pathVelocity_translate_reversed (e := e) K (T := 0) (t := t) (F := K.frame)
    (.of_forall fun s => by rw [sub_zero])

/-- Seen from the first frame the gradient of reversed data is theirs. -/
theorem pathGradient_reversed (t : ℝ) :
    pathGradient e K.frame (reversedGradient K) t = K.gradient t := by
  have hS : ∀ x, IsUnit (e.transition e' x).det := fun x => (det_transition_pos e e' x).ne'.isUnit
  have hmul : ∀ x, e.transition (K.frame t) x =
      e'.transition (K.frame t) x * e.transition e' x := fun x =>
    (transition_mul_transition e e' (K.frame t) x).symm
  funext A
  simp only [pathGradient, reversedGradient, matForm_matForm, Homotopy.gradient, Homotopy.matrix]
  congr 1
  · funext x
    rw [hmul, Matrix.det_mul, Matrix.transpose_mul, Matrix.mul_inv_rev, smul_mul_smul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact hS x),
      Matrix.mul_one, mul_assoc, mul_inv_cancel₀ (det_transition_pos e e' x).ne', mul_one]
  · congr 2
    funext x
    rw [hmul, Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ (hS x)]

/-- Seen from the first frame the field of reversed data is theirs. -/
theorem pathField_reversed (t : ℝ) (A : Form M) :
    pathField e K.frame (reversedGradient K) t A =
      matForm (K.frameVelocity t) A + starCurvature (K.frame t) A + K.gradient t A := by
  rw [pathField, pathVelocity_reversed, pathGradient_reversed]

/-- Seen from the first frame the linearised operator of reversed data is theirs. -/
theorem pathOperatorAt_reversed (t : ℝ) (A : Form M) (u : Pair M) :
    pathOperatorAt e K.frame (reversedGradient K) t A u = K.operatorAt t A u := by
  simp only [pathOperatorAt, pathVelocity_reversed, pathGradient_reversed]
  rfl

/-- A flow line of reversed data solves the equation seen from the first frame. -/
theorem deriv_eq_pathField_reversed {α β : Form M} {L : ℝ → Form M} (hL : K.IsFlowLine α β L)
    (t : ℝ) (a : Fin 3) (x : M) :
    deriv (fun s => L s a x) t = pathField e K.frame (reversedGradient K) t (L t) a x := by
  rw [pathField_reversed]
  exact hL.2.2.1 t a x

variable [CompactSpace M] [T2Space M]

/-- **The gradients of reversed data as smooth maps of the time and an order** of the first
frame. -/
theorem exists_reversedGradientMaps {n : ℕ} (hn : 2 ≤ n) :
    ∃ Ψ : ℝ → Completion (PairFields e) → Completion (PairFields e),
      ContDiff ℝ ∞ (Function.uncurry Ψ) ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ t x, ‖x‖ ≤ R →
        ‖iteratedFDeriv ℝ k (Function.uncurry Ψ) (t, x)‖ ≤ C) ∧
      (∀ t (u : PairFields e) (h : IsConnection (reversedGradient K t (toPair u).2)),
        Ψ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (formField e (reversedGradient K t (toPair u).2) h)) ∧
      (∀ t (u v : PairFields e), ∃ (W : Form M) (hW : IsConnection W),
        (∀ a x, HasDerivAt
          (fun s : ℝ => reversedGradient K t ((toPair u).2 + s • (toPair v).2) a x) (W a x) 0) ∧
        fderiv ℝ (Ψ t) ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formField e W hW)) ∧
      (∀ t, 1 ≤ t → Ψ t = Ψ 1) ∧ ∀ t, t ≤ 0 → Ψ t = Ψ 0 := by
  refine (exists_gradientMaps K hn).elim fun Φ hΦ => ?_
  obtain ⟨U, hU⟩ := exists_matFormMap e e' hn (contMDiff_transition e e')
  obtain ⟨V, hV⟩ := exists_matFormMap e' e hn (T := cofactorField e' e) fun a b => by
    simp only [cofactorField_apply]
    exact ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _)).sub
      ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _))
  obtain ⟨hc, hb, hd⟩ := exists_bound_conj_uncurry hΦ.1 hΦ.2.1 U V
  refine ⟨fun t x => V (Φ t (U x)), hc, hb, fun t u h => ?_, fun t u v => ?_,
    fun t ht => funext fun x => by simp only [hΦ.2.2.2.2.1 t ht],
    fun t ht => funext fun x => by simp only [hΦ.2.2.2.2.2 t ht]⟩
  · have hu := (isSmoothPair_toPair u).2.2
    have hTu := isConnection_matForm e e' hu
    have hB : IsConnection (K.baseGradient t (toPair (formField e'
        (matForm (e.transition e') (toPair u).2) hTu)).2) := by
      rw [toPair_formField]
      exact isConnection_baseGradient K t hTu
    show V (Φ t (U _)) = _
    rw [hU u hTu, hΦ.2.2.1 t _ hB, hV _ (isConnection_matForm_cofactor e' e
      (isSmoothPair_toPair (e := e') (formField e' _ hB)).2.2)]
    refine congrArg _ (toPair_injective ?_)
    simp only [toPair_formField, reversedGradient, cofactorField_eq_inv_det_smul]
  · have hu := (isSmoothPair_toPair u).2.2
    have hv := (isSmoothPair_toPair v).2.2
    have hTu := isConnection_matForm e e' hu
    have hTv := isConnection_matForm e e' hv
    obtain ⟨W, hW, hWd, hWv⟩ := hΦ.2.2.2.1 t (formField e' _ hTu) (formField e' _ hTv)
    simp only [toPair_formField] at hWd
    refine ⟨matForm (cofactorField e' e) W, isConnection_matForm_cofactor e' e hW,
      fun a x => ?_, ?_⟩
    · refine ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun c _ =>
        (hWd c x).const_smul (cofactorField e' e x a c))).congr_of_eventuallyEq
          (.of_forall fun s => ?_)
      show reversedGradient K t _ a x = _
      rw [reversedGradient, ← cofactorField_eq_inv_det_smul, matForm_add, matForm_smul]
      rfl
    · rw [hd, hU u hTu, hU v hTv, hWv, hV _ (isConnection_matForm_cofactor e' e
        (isSmoothPair_toPair (e := e') (formField e' W hW)).2.2)]
      refine congrArg _ (toPair_injective ?_)
      simp only [toPair_formField]

/-- **The gradients of the composite in every order**, for lengths at least two. -/
theorem exists_compositeGradientMaps {T : ℝ} (hT : 2 ≤ T) :
    ∃ Ψ : ℕ → ℝ × Completion (PairFields e) → Completion (PairFields e),
      ∀ k, 2 ≤ k → ContDiff ℝ ∞ (Ψ k) ∧
        (∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
          ‖iteratedFDeriv ℝ l (Ψ k) z‖ ≤ C) ∧
        ∀ t (u : PairFields e),
          Ψ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
              (formField e (concatGradient H K T t (toPair u).2)
                (isConnection_concatGradient H K T t (isSmoothPair_toPair u).2.2)) := by
  have key : ∀ k, ∃ Ψ : ℝ × Completion (PairFields e) → Completion (PairFields e), 2 ≤ k →
      ContDiff ℝ ∞ Ψ ∧
        (∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
          ‖iteratedFDeriv ℝ l Ψ z‖ ≤ C) ∧
        ∀ t (u : PairFields e),
          Ψ (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
              (formField e (concatGradient H K T t (toPair u).2)
                (isConnection_concatGradient H K T t (isSmoothPair_toPair u).2.2)) := fun k => by
    by_cases hk : 2 ≤ k
    swap
    · exact ⟨0, fun h => absurd h hk⟩
    refine (exists_gradientMaps H hk).elim fun Φ hΦ => ?_
    refine (exists_reversedGradientMaps K hk).elim fun Φ' hΦ' => ?_
    have hmid : ∀ s, s ≤ -1 → Φ' s = Φ 1 := fun s hs =>
      DenseRange.equalizer ((solvableOperator_extendedHessianEnd (e := e)
          (isConnection_trivial (M := M))).denseRange_embed k)
        ((differentiable_of_uncurry hΦ'.1).1 s).continuous
        ((differentiable_of_uncurry hΦ.1).1 1).continuous <| funext fun u => by
          have hu := (isSmoothPair_toPair u).2.2
          have h0 := reversedGradient_eq_baseGradient H K (show s ≤ 0 by linarith) le_rfl
          simp only [Function.comp_apply, hΦ'.2.2.1 s u (isConnection_reversedGradient K s hu),
            hΦ.2.2.1 1 u (isConnection_baseGradient H 1 hu), h0]
    obtain ⟨hc, hb⟩ := exists_bound_gluedField hΦ.2.2.2.2.1 hmid hΦ.1 hΦ.2.1 hΦ'.1 hΦ'.2.1 hT
    refine ⟨_, fun _ => ⟨hc, hb, fun t u => ?_⟩⟩
    have hu := (isSmoothPair_toPair u).2.2
    have key : ∀ (g : Form M → Form M) (hg : IsConnection (g (toPair u).2)),
        concatGradient H K T t = g →
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (formField e (g (toPair u).2) hg) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (formField e (concatGradient H K T t (toPair u).2)
              (isConnection_concatGradient H K T t hu)) := by
      rintro g hg rfl
      rfl
    show gluedField Φ Φ' T t _ = _
    rcases le_or_gt t 0 with ht | ht
    · rw [gluedField, if_pos ht, hΦ.2.2.1 _ u (isConnection_baseGradient H _ hu)]
      exact key _ _ (by rw [concatGradient_eq_gluedField, gluedField, if_pos ht])
    · rw [gluedField, if_neg ht.not_ge, hΦ'.2.2.1 _ u (isConnection_reversedGradient K _ hu)]
      exact key _ _ (by rw [concatGradient_eq_gluedField, gluedField, if_neg ht.not_ge])
  choose Ψ hΨ using key
  exact ⟨Ψ, hΨ⟩

end FarTopology.InstantonClosed

end
