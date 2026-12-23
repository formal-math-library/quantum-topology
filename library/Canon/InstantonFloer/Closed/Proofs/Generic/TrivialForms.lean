/-
The forms of a kernel section at the trivial solution of scheduled data are pure gauge.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.TrivialHessian
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationForcing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TimePrimitive
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedJets
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TrajectoryQuantum

/-!
# The forms at the trivial solution

Let `b` be the form of a decaying kernel section at the trivial solution of scheduled data, in the
components of the first frame.  The second variation `Q = ⟨b, L b⟩` of the switched functional
grows at least at the rate `|L b|²`: exact forms do not enter and the schedule is slower than the
gap.  As `Q` tends to zero at both ends, `L b` vanishes; so `b` is exact and moves by an exact
form only.

## Main results

* `FarTopology.InstantonClosed.IsExactBlind`: the operators entering the second variation.
* `FarTopology.InstantonClosed.exists_family_of_exact_velocity`: primitives of a moving exact form.
* `FarTopology.InstantonClosed.exists_pureGauge_of_scheduled`: kernel sections are pure gauge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- An operator on forms which is additive, symmetric and bounded by `X` in square mean and kills
exact forms at the trivial connection. -/
structure IsExactBlind (e : OrientedFrame o) (O : Form M → Form M) (X : ℝ) : Prop where
  /-- The values are connections. -/
  conn : ∀ y, IsConnection y → IsConnection (O y)
  /-- The operator is additive. -/
  add : ∀ y z, IsConnection y → IsConnection z → O (y + z) = O y + O z
  /-- It is symmetric. -/
  symm : ∀ y z, IsConnection y → IsConnection z → l2Inner e (O y) z = l2Inner e y (O z)
  /-- It is bounded in square mean. -/
  bound : ∀ y, IsConnection y → l2Inner e (O y) (O y) ≤ X * l2Inner e y y
  /-- It kills exact forms. -/
  exact_eq_zero : ∀ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) →
    O (covDeriv e 0 ξ) = 0

omit [T2Space M] in
/-- Square means are linear in the first form. -/
theorem l2Inner_add_left {u v w : Form M} (hu : ∀ a, Continuous (u a))
    (hv : ∀ a, Continuous (v a)) (hw : ∀ a, Continuous (w a)) :
    l2Inner e (u + v) w = l2Inner e u w + l2Inner e v w := by
  have h := l2Inner_add_smul_left e hu hv hw 1 1
  rwa [one_smul, one_smul, one_mul, one_mul] at h

omit [T2Space M] in
/-- A pairing is bounded by the square means. -/
theorem two_mul_abs_l2Inner_le {y z : Form M} (hy : ∀ a, Continuous (y a))
    (hz : ∀ a, Continuous (z a)) {c : ℝ} (hc : 0 < c) :
    2 * |l2Inner e y z| ≤ c * l2Inner e y y + c⁻¹ * l2Inner e z z := by
  have h1 := l2Inner_add_smul_self e hy hz c 1
  have h2 := l2Inner_add_smul_self e hy hz c (-1)
  have p1 := l2Inner_self_nonneg (e := e) (c • y + (1 : ℝ) • z)
  have p2 := l2Inner_self_nonneg (e := e) (c • y + (-1 : ℝ) • z)
  refine le_of_mul_le_mul_left ?_ hc
  rw [mul_add, ← mul_assoc c c⁻¹, mul_inv_cancel₀ hc.ne', one_mul]
  rcases abs_choice (l2Inner e y z) with h | h <;> rw [h] <;> linarith

omit [T2Space M] in
/-- The pairing of a form with its image sees the form modulo exact forms only. -/
theorem IsExactBlind.abs_le {O : Form M → Form M} {X : ℝ} (hO : IsExactBlind e O X) {b : Form M}
    (hb : IsConnection b) {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (hre : ∀ x, (ξ x).re = 0) :
    2 * |l2Inner e b (O b)| ≤
      (1 + X) * l2Inner e (b - covDeriv e 0 ξ) (b - covDeriv e 0 ξ) := by
  set b' := b - covDeriv e 0 ξ
  have hd : IsConnection (covDeriv e 0 ξ) := isConnection_exact hξ hre
  have hb' : IsConnection b' := hb.sub hd
  have hOb : O b = O b' := by
    conv_lhs => rw [show b = b' + covDeriv e 0 ξ from (sub_add_cancel _ _).symm]
    rw [hO.add _ _ hb' hd, hO.exact_eq_zero ξ hξ hre, add_zero]
  rw [hOb, ← hO.symm b b' hb hb', hOb, hO.symm b' b' hb' hb']
  refine (two_mul_abs_l2Inner_le (fun a => (hb' a).1.continuous)
    (fun a => (hO.conn _ hb' a).1.continuous) one_pos).trans ?_
  rw [inv_one, one_mul, one_mul, add_mul, one_mul]
  exact add_le_add le_rfl (hO.bound b' hb')

/-- **The pairing of a moving form with its image** moves by twice the pairing of the velocity. -/
theorem IsExactBlind.hasDerivAt {O : Form M → Form M} {X : ℝ} (hO : IsExactBlind e O X)
    {b : ℝ → Form M} (hb : IsSmoothPath b) (hb' : ∀ t, IsConnection (b t)) (t : ℝ) :
    HasDerivAt (fun s => l2Inner e (b s) (O (b s)))
      (2 * l2Inner e (formVelocity b t) (O (b t))) t := by
  have hc : ∀ {y : Form M}, IsConnection y → ∀ a, Continuous (y a) := fun hy a =>
    (hy a).1.continuous
  have hy : ∀ s, IsConnection (b s - b t) := fun s => (hb' s).sub (hb' t)
  have hys : IsSmoothPath fun s => b s - b t := fun a =>
    (hb a).sub ((hb' t a).1.comp contMDiff_snd)
  have hv : formVelocity (fun s => b s - b t) t = formVelocity b t :=
    funext fun a => funext fun x => deriv_sub_const (b t a x)
  have hconst : ∀ C : Form M, formVelocity (fun _ : ℝ => C) t = 0 := fun C =>
    funext fun a => funext fun x => deriv_const t (C a x)
  have hz0 : l2Inner e (0 : Form M) (0 : Form M) = 0 := by simp [l2Inner]
  have hlin : HasDerivAt (fun s => l2Inner e (b s - b t) (O (b t)))
      (l2Inner e (formVelocity b t) (O (b t))) t := by
    have h := hasDerivAt_l2Inner e hys (w := fun _ => O (b t))
      (fun a => (hO.conn _ (hb' t) a).1.comp contMDiff_snd) t
    rw [hv, hconst] at h
    simpa [l2Inner] using h
  have hr : HasDerivAt (fun s => l2Inner e (b s - b t) (b s - b t)) 0 t := by
    have h := hasDerivAt_l2Inner e hys hys t
    simpa [hv, l2Inner] using h
  have hrem : HasDerivAt (fun s => l2Inner e (b s - b t) (O (b s - b t))) 0 t := by
    have h0 : l2Inner e (0 : Form M) (O 0) = 0 := by simp [l2Inner]
    rw [hasDerivAt_iff_isLittleO] at hr ⊢
    simp only [sub_self, h0, smul_zero, sub_zero, hz0] at hr ⊢
    refine (Asymptotics.IsBigO.of_bound ((1 + |X|) / 2) (.of_forall fun s => ?_)).trans_isLittleO hr
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (l2Inner_self_nonneg _)]
    have h := two_mul_abs_l2Inner_le (e := e) (hc (hy s)) (hc (hO.conn _ (hy s))) one_pos
    rw [inv_one, one_mul, one_mul] at h
    nlinarith [hO.bound _ (hy s), le_abs_self X, l2Inner_self_nonneg (e := e) (b s - b t)]
  refine ((((hlin.const_mul 2).fun_add hrem).const_add (l2Inner e (b t) (O (b t)))).congr_deriv
    (add_zero _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  have hd : b s = (b s - b t) + b t := (sub_add_cancel _ _).symm
  beta_reduce
  conv_lhs => rw [hd, hO.add _ _ (hy s) (hb' t)]
  rw [l2Inner_add_left (hc (hy s)) (hc (hb' t))
      (hc ((hO.conn _ (hy s)).add (hO.conn _ (hb' t)))),
    l2Inner_comm e (b s - b t), l2Inner_comm e (b t),
    l2Inner_add_left (hc (hO.conn _ (hy s))) (hc (hO.conn _ (hb' t))) (hc (hy s)),
    l2Inner_add_left (hc (hO.conn _ (hy s))) (hc (hO.conn _ (hb' t))) (hc (hb' t)),
    hO.symm _ _ (hy s) (hb' t), l2Inner_comm e (O (b s - b t)),
    l2Inner_comm e (O (b t)) (b s - b t),
    l2Inner_comm e (O (b t)) (b t)]
  ring

omit [T2Space M] in
/-- The derivatives of the gradients at the trivial connection are blind to exact forms. -/
theorem exists_isExactBlind_gradientDeriv (P : PerturbationFamily e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ, IsExactBlind e (P.gradientDeriv ρ 0) ((K * P.norm ρ) ^ 2) := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  obtain ⟨K, hK0, hK⟩ := exists_l2_gradientDeriv_le P
  refine ⟨K, hK0, fun ρ => ⟨fun y hy => isConnection_gradientDeriv P ρ h0 hy,
    fun y z hy hz => gradientDeriv_add P ρ h0 hy hz, fun y z hy hz => ?_, fun y hy => ?_,
    fun ξ hξ hre => gradientDeriv_covDeriv_trivial P ρ hξ hre⟩⟩
  · rw [l2Inner_gradientDeriv_comm P ρ h0 hy hz, l2Inner_comm e]
  · simpa [l2Inner] using hK ρ 0 y h0 hy

omit [T2Space M] in
/-- The derivative of the gradient of the second perturbation, moved to the first frame. -/
theorem exists_isExactBlind_moved (e : OrientedFrame o) (π' : P'.Element) : ∃ X : ℝ, 0 ≤ X ∧
    IsExactBlind e (fun b =>
      matForm (cofactorField e' e) (P'.gradientDeriv π' 0 (matForm (e.transition e') b))) X := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  obtain ⟨K, -, hK⟩ := exists_isExactBlind_gradientDeriv P'
  obtain ⟨X, hX0, hX⟩ := exists_l2Inner_matForm_cofactorField_le e' e
  obtain ⟨Y, -, hY⟩ := exists_l2Inner_matForm_le e e' (C := e.transition e')
    fun a b => (contMDiff_transition e e' a b).continuous
  have hT : ∀ {y}, IsConnection y → IsConnection (matForm (e.transition e') y) :=
    fun hy => isConnection_matForm e e' hy
  have hg : ∀ {y}, IsConnection y →
      IsConnection (P'.gradientDeriv π' 0 (matForm (e.transition e') y)) :=
    fun hy => (hK π').conn _ (hT hy)
  have hcof : cofactorField e' e =
      fun x => (e.transition e' x).det⁻¹ • (e.transition e' x)ᵀ :=
    funext fun x => cofactorField_symm_eq e e' x
  refine ⟨X * ((K * P'.norm π') ^ 2 * |Y|), by positivity,
    fun y hy => isConnection_matForm_cofactor e' e (hg hy), fun y z hy hz => ?_,
    fun y z hy hz => ?_, fun y hy => ?_, fun ξ hξ hre => ?_⟩
  · rw [matForm_add, (hK π').add _ _ (hT hy) (hT hz), matForm_add]
  · rw [l2Inner_comm e y, hcof, l2Inner_matForm_inv_det_transpose,
      l2Inner_matForm_inv_det_transpose, (hK π').symm _ _ (hT hy) (hT hz), l2Inner_comm e']
  · refine (hX _ fun a => (hg hy a).1.continuous).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((hK π').bound _ (hT hy)).trans ?_) hX0
    refine mul_le_mul_of_nonneg_left ((hY y fun a => (hy a).1.continuous).trans ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_abs_self Y) (l2Inner_self_nonneg _)
  · have hd : covDeriv e' 0 ξ = matForm (e.transition e') (covDeriv e 0 ξ) := by
      rw [← covDeriv_matForm e e' 0 ξ, matForm_zero_right]
    rw [← hd, (hK π').exact_eq_zero ξ hξ hre, matForm_zero_right]

omit [T2Space M] in
/-- **The velocity of the forms of a kernel section** at the trivial solution of scheduled data,
in the components of the first frame. -/
theorem formVelocity_fixedComponents_of_kernel {H K : Homotopy P π P' π'} {η : ℝ} {χ μ : ℝ → ℝ}
    (hK : IsScheduled H η χ μ K) (a : lp (fun _ : ℕ => P.Element) 1) {u : PairPath M}
    (hu : u ∈ sections e)
    (hrow : ∀ t, ((withPath K a).linearizedOperator (fun _ => 0) u t).2 = 0) (t : ℝ) :
    formVelocity (fixedComponents e K.frame fun s => (u s).2) t =
      covDeriv e 0 (u t).1 + μ t • matForm (symmMatrix e H.frame t)
        (matForm (cofactorField e (H.frame t))
          (switchedHessian P π π' (1 - χ t) (Real.smoothTransition t)
              (fixedComponents e K.frame (fun s => (u s).2) t) +
            P.gradientDeriv (coefficientPath P a t) 0
              (fixedComponents e K.frame (fun s => (u s).2) t))) := by
  set L := withPath K a
  set A : ℝ → Form M := fun s => (u s).2
  have hA : IsSmoothPath A := hu.2.1
  have hAc : ∀ s, IsConnection (A s) := fun s i =>
    ⟨contMDiff_slice (hA i) s, fun x => (hu.2.2.1 s x).2 i⟩
  set b := fixedComponents e K.frame A t
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have hb : IsConnection b := isConnection_matForm _ _ (hAc t)
  have hTb : matForm (e.transition (K.frame t)) b = A t := matForm_transition_symm _ _ _
  have hv := formVelocity_eq_of_components L hA t
  have hr := sub_eq_zero.1 (hrow t)
  simp only [timeDeriv, Homotopy.operatorAt, Prod.snd_add, extendedHessian, zero_add] at hr
  change formVelocity A t = _ at hr
  rw [hv] at hr
  have hcoeff : coeffElement L t = (Real.smoothTransition t - χ t) • π + coefficientPath P a t :=
    Subtype.ext (funext fun i => by
      show K.coeff t i + (coefficientPath P a t).1 i = _
      rw [hK.coeff_eq]
      rfl)
  have hF : matForm (e.transition (K.frame t)) (covDeriv e 0 (u t).1) =
      covDeriv (K.frame t) 0 (u t).1 := by
    rw [← covDeriv_matForm e (K.frame t) 0 (u t).1, matForm_zero_right]
  have hH : trivialHessian L t b =
      switchedHessian P π π' (1 - χ t) (Real.smoothTransition t) b +
        P.gradientDeriv (coefficientPath P a t) 0 b := by
    rw [trivialHessian, hcoeff, gradientDeriv_add_element P _ _ h0 hb,
      gradientDeriv_smul_element P _ π h0 hb, switchedHessian, switchedHessian]
    module
  have hsum : matForm (pathMatrix e K.frame t) (formVelocity (fixedComponents e K.frame A) t) =
      matForm (e.transition (K.frame t)) (covDeriv e 0 (u t).1) +
        matForm (cofactorField e (K.frame t))
          (switchedHessian P π π' (1 - χ t) (Real.smoothTransition t) b +
            P.gradientDeriv (coefficientPath P a t) 0 b) := by
    rw [hF, ← hH, show matForm (cofactorField e (K.frame t)) (trivialHessian L t b) =
      _ from (starCovCurl_add_deriv_gradient_trivial L t (hAc t)).symm]
    refine add_left_cancel (a := matForm (L.frameVelocity t) (A t)) (hr.trans ?_)
    funext i x
    simp only [Pi.add_apply]
    rw [show L.frame = K.frame from rfl]
    abel
  have h := congrArg (matForm (symmMatrix e K.frame t)) hsum
  rw [matForm_transition_symm, matForm_add, matForm_transition_symm,
    matForm_symm_cofactor_of_scaled (fun s => lt_of_lt_of_le one_pos (hK.one_le_factor s))
      hK.transition_eq] at h
  exact h

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- **A moving exact form whose velocity is the differential of a family has a primitive moving
with that family.** -/
theorem exists_family_of_exact_velocity {ξ : ℝ → M → ℍ[ℝ]} (hξ : IsSmoothFamily ξ)
    (hre : ∀ t x, (ξ t x).re = 0) {b : ℝ → Form M} (hb : IsSmoothPath b)
    (hv : ∀ t, formVelocity b t = covDeriv e 0 (ξ t)) {ξ₀ : M → ℍ[ℝ]}
    (hξ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ₀) (hre₀ : ∀ x, (ξ₀ x).re = 0)
    (h0 : b 0 = covDeriv e 0 ξ₀) :
    ∃ Ψ : ℝ → M → ℍ[ℝ], IsSmoothFamily Ψ ∧ (∀ t x, (Ψ t x).re = 0) ∧
      (∀ t x, HasDerivAt (fun s => Ψ s x) (ξ t x) t) ∧ ∀ t, b t = covDeriv e 0 (Ψ t) := by
  obtain ⟨Ψ, hΨ, hΨ₀, hd⟩ := exists_timePrimitive hξ hξ₀
  have hΨ0 : Ψ 0 = ξ₀ := funext hΨ₀
  refine ⟨Ψ, hΨ, fun t x => ?_, hd, fun t => ?_⟩
  · have hc : ∀ s, HasDerivAt (fun r => ⟪(1 : ℍ[ℝ]), Ψ r x⟫) 0 s := fun s =>
      ((hasDerivAt_const s (1 : ℍ[ℝ])).inner ℝ (hd s x)).congr_deriv
        (by simp [Quaternion.inner_def, hre s x])
    have h := is_const_of_deriv_eq_zero (fun r => (hc r).differentiableAt) (fun r => (hc r).deriv)
      t 0
    simpa [Quaternion.inner_def, hΨ0, hre₀ x] using h
  · funext a x
    have hde : ∀ s, HasDerivAt (fun r => covDeriv e 0 (Ψ r) a x) (covDeriv e 0 (ξ s) a x) s := by
      intro s
      have h := hasDerivAt_deriv_family e hΨ a s x
      simp only [covDeriv, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero]
      refine h.congr_deriv ?_
      rw [show (fun y => deriv (fun r => Ψ r y) s) = ξ s from funext fun y => (hd s y).deriv]
      rfl
    have hdb : ∀ s, HasDerivAt (fun r => b r a x) (covDeriv e 0 (ξ s) a x) s := fun s =>
      (hasDerivAt_formVelocity hb s a x).congr_deriv (congrFun (congrFun (hv s) a) x)
    have h := is_const_of_deriv_eq_zero
      (fun r => ((hdb r).sub (hde r)).differentiableAt)
      (fun r => by simpa using ((hdb r).sub (hde r)).deriv) t 0
    simpa [hΨ0, h0, sub_eq_zero] using h

omit [T2Space M] in
/-- A path of forms exponentially small at infinity has square mean tending to zero. -/
theorem tendsto_l2Inner_self_of_le {f : ℝ → Form M} {C δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ t a x, ‖f t a x‖ ≤ C * Real.exp (-δ * |t|))
    {l : Filter ℝ} (hl : Tendsto (fun t => |t|) l atTop) :
    Tendsto (fun t => l2Inner e (f t) (f t)) l (𝓝 0) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have : IsFiniteMeasure ν := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hlim : Tendsto (fun t => 3 * (C * Real.exp (-δ * |t|)) ^ 2 * ν.real univ) l (𝓝 0) := by
    simpa using ((((Real.tendsto_exp_atBot.comp
      (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C).pow 2).const_mul 3).mul_const
        (ν.real univ)
  refine squeeze_zero_norm (fun t => norm_integral_le_of_norm_le_const
    (C := 3 * (C * Real.exp (-δ * |t|)) ^ 2) (ae_of_all _ fun x => ?_)) hlim
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (C * Real.exp (-δ * |t|)) ^ 2) fun a _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num))
  rw [real_inner_self_eq_norm_sq, norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (hle t a x) 2

omit [T2Space M] in
/-- The forms of an exponentially small path and their curls tend to zero in square mean. -/
theorem tendsto_l2Inner_of_isExpSmall {v : PairPath M} (h : IsExpSmall e univ v) {l : Filter ℝ}
    (hl : Tendsto (fun t => |t|) l atTop) :
    Tendsto (fun t => l2Inner e (v t).2 (v t).2) l (𝓝 0) ∧
      Tendsto (fun t => l2Inner e (starCovCurl e 0 (v t).2) (starCovCurl e 0 (v t).2)) l
        (𝓝 0) := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨C₀, hC₀⟩ := h 0 []
  choose C₁ hC₁ using fun i : Fin 3 => h 0 [i]
  choose S hS using fun (a b k : Fin 3) => isCompact_univ.exists_bound_of_continuousOn
    (Manifold.contMDiff_structureFunction e.isFrame a b k).continuous.continuousOn
  refine ⟨tendsto_l2Inner_self_of_le hδ (fun t a x => (hC₀ t trivial x).2 a) hl,
    tendsto_l2Inner_self_of_le hδ (C := 2 * (∑ i, |C₁ i|) +
      (∑ a, ∑ b, ∑ k, |S a b k|) * |C₀|) (fun t a x => ?_) hl⟩
  set E := Real.exp (-δ * |t|)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hd : ∀ i j, ‖e.deriv i ((v t).2 j) x‖ ≤ (∑ l, |C₁ l|) * E := fun i j =>
    ((hC₁ i t trivial x).2 j).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |C₁ l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) hE)
  have hsum : ∑ k, ‖Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • (v t).2 k x‖ ≤
      (∑ a, ∑ b, ∑ k, |S a b k|) * |C₀| * E := by
    refine (Finset.sum_le_sum fun k _ => (norm_smul_le _ _).trans (mul_le_mul
      ((hS (a + 1) (a + 2) k x trivial).trans (le_abs_self _))
      (((hC₀ t trivial x).2 k).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE))
      (norm_nonneg _) (abs_nonneg _))).trans ?_
    rw [← Finset.sum_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ((Finset.single_le_sum
      (f := fun b => ∑ k, |S (a + 1) b k|) (fun _ _ => by positivity)
      (Finset.mem_univ (a + 2))).trans (Finset.single_le_sum
        (f := fun a => ∑ b, ∑ k, |S a b k|) (fun _ _ => by positivity)
        (Finset.mem_univ (a + 1)))) (by positivity)
  rw [starCovCurl_zero_left]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul, two_mul, add_mul]
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add (hd _ _) (hd _ _)))
    ((norm_sum_le _ _).trans hsum)

omit [T2Space M] in
/-- The pairing with the switched Hessian is the sum of the three pairings. -/
theorem l2Inner_switchedHessian_right {w b : Form M} (hw : IsConnection w) (hb : IsConnection b)
    (s σ : ℝ) :
    l2Inner e w (switchedHessian P π π' s σ b) =
      l2Inner e w (starCovCurl e 0 b) + s * l2Inner e w (P.gradientDeriv π 0 b) +
        σ * l2Inner e w (matForm (cofactorField e' e)
          (P'.gradientDeriv π' 0 (matForm (e.transition e') b))) := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have hc : ∀ {y : Form M}, IsConnection y → ∀ a, Continuous (y a) := fun hy a =>
    (hy a).1.continuous
  have h1 := isConnection_starCovCurl_zero (e := e) hb
  have h2 := isConnection_gradientDeriv P π h0 hb
  have h3 := isConnection_matForm_cofactor e' e
    (isConnection_gradientDeriv P' π' h0 (isConnection_matForm e e' hb))
  have e1 := l2Inner_add_smul_left e (hc h1) (hc h2) (hc hw) 1 s
  have e2 := l2Inner_add_smul_left e (hc (h1.add (h2.smul s))) (hc h3) (hc hw) 1 σ
  simp only [one_smul, one_mul] at e1 e2
  rw [switchedHessian, l2Inner_comm e, e2, e1]
  simp only [l2Inner_comm e w]

/-- **Kernel sections at the trivial solution of slowly scheduled data are pure gauge.** -/
theorem exists_pureGauge_of_scheduled (hπ : IsSmall P π) (hπ' : IsSmall P' π')
    (H : Homotopy P π P' π') :
    ∃ η > 0, ∃ δ > 0, ∀ (K : Homotopy P π P' π') (χ μ : ℝ → ℝ), IsScheduled H η χ μ K →
      ∀ a : lp (fun _ : ℕ => P.Element) 1, ‖a‖ < δ → ∀ u ∈ sections e,
        (∀ t, ((withPath K a).linearizedOperator (fun _ => 0) u t).2 = 0) →
        ∃ Ψ : ℝ → M → ℍ[ℝ], IsSmoothFamily Ψ ∧ (∀ t x, (Ψ t x).re = 0) ∧
          (∀ t x, HasDerivAt (fun s => Ψ s x) ((u t).1 x) t) ∧
          ∀ t, (u t).2 = covDeriv (K.frame t) 0 (Ψ t) := by
  have := P.completeSpace_element
  obtain ⟨C, η₀, hC, hη₀, hgap⟩ := exists_sub_exact_le_switched hπ hπ'
  obtain ⟨κ, hκ, hlow⟩ := exists_metric_lower H
  obtain ⟨X, hX, hup⟩ := exists_metric_upper H
  obtain ⟨G, hG, hblind⟩ := exists_isExactBlind_gradientDeriv P
  obtain ⟨Y, hY, hblind'⟩ := exists_isExactBlind_moved e π'
  obtain ⟨-, hpath⟩ := contDiff_coefficientPath P
  obtain ⟨L₀, hL₀, hpath₀⟩ := hpath 0
  set D := (1 + (G * P.norm π) ^ 2) / 2 + (1 + Y) / 2 with hDdef
  have hD : 0 ≤ D := by positivity
  set η₁ := κ / (4 * (D * C + 1)) with hη₁def
  have hη₁ : 0 < η₁ := by positivity
  set r := min 1 (κ ^ 2 / (8 * (X * G ^ 2 * C + 1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, r / (L₀ + 1), by positivity,
    fun K χ μ hK a ha u hu hrow => ?_⟩
  set σ := Real.smoothTransition
  set b := fixedComponents e K.frame (fun s => (u s).2)
  have hsm : IsSmoothFramePath e K.frame := isSmoothFramePath_homotopy K
  have hb : IsSmoothPath b := isSmoothPath_fixedComponents hsm hu.2.1
  have hbc : ∀ t, IsConnection (b t) := fun t => isConnection_matForm _ _
    fun i => ⟨contMDiff_slice (F := fun s => (u s).2 i) (hu.2.1 i) t, fun x => (hu.2.2.1 t x).2 i⟩
  have hξs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u t).1 := fun t =>
    contMDiff_slice (F := fun s => (u s).1) hu.1 t
  have hξre : ∀ t x, ((u t).1 x).re = 0 := fun t x => (hu.2.2.1 t x).1
  have hc : ∀ {y : Form M}, IsConnection y → ∀ i, Continuous (y i) := fun hy i =>
    (hy i).1.continuous
  have hv := formVelocity_fixedComponents_of_kernel hK a hu hrow
  have hvc : ∀ t, IsConnection (formVelocity b t) := isConnection_formVelocity hb hbc
  have hs : ∀ t, 1 - χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (hK.switch_mem t).2, sub_le_self _ (hK.switch_mem t).1⟩
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  choose ζ hζ hζre hζle using fun t => hgap (1 - χ t) (σ t) (hs t) (hσ t)
    ((hK.switched t).imp (fun h => by rw [h, sub_self]) fun h => h.trans (min_le_left _ _)) (b t)
    (hbc t)
  set L := fun t => switchedHessian P π π' (1 - χ t) (σ t) (b t)
  set R := fun t => P.gradientDeriv (coefficientPath P a t) 0 (b t)
  set E := fun t => l2Inner e (L t) (L t)
  set qc := fun t => l2Inner e (b t) (starCovCurl e 0 (b t))
  set A := fun y : Form M => P.gradientDeriv π 0 y
  set A' := fun y : Form M =>
    matForm (cofactorField e' e) (P'.gradientDeriv π' 0 (matForm (e.transition e') y))
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have hLc : ∀ t, IsConnection (L t) := fun t =>
    ((isConnection_starCovCurl_zero (e := e) (hbc t)).add (((hblind π).conn _ (hbc t)).smul _)).add
      ((hblind'.conn _ (hbc t)).smul _)
  have hRc : ∀ t, IsConnection (R t) := fun t => (hblind _).conn _ (hbc t)
  have hρ : ∀ t, P.norm (coefficientPath P a t) ≤ r := fun t => by
    refine ((norm_iteratedFDeriv_zero (f := coefficientPath P a) (x := t)).symm.trans_le
      (hpath₀ a t)).trans ?_
    have h := mul_le_mul_of_nonneg_left ha.le (show 0 ≤ L₀ + 1 by positivity)
    rw [mul_div_cancel₀ _ (by positivity : L₀ + 1 ≠ 0)] at h
    nlinarith [norm_nonneg a]
  have hR : ∀ t, l2Inner e (R t) (R t) ≤ G ^ 2 * r * (C * E t) := fun t => by
    have hb' : IsConnection (b t - covDeriv e 0 (ζ t)) :=
      (hbc t).sub (isConnection_exact (e := e) (hζ t) (hζre t))
    have h := (hblind (coefficientPath P a t)).bound _ hb'
    rw [gradientDeriv_sub_exact P _ (hbc t) (hζ t) (hζre t)] at h
    refine h.trans (mul_le_mul ?_ (hζle t) (l2Inner_self_nonneg _) (by positivity))
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [perturbationNorm_nonneg P (coefficientPath P a t), hρ t, min_le_left (1 : ℝ)
      (κ ^ 2 / (8 * (X * G ^ 2 * C + 1)))]
  have hsmall : X * (G ^ 2 * r * C) ≤ κ ^ 2 / 8 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (κ ^ 2 / (8 * (X * G ^ 2 * C + 1))))
      (show 0 ≤ X * G ^ 2 * C + 1 by positivity)
    rw [show (X * G ^ 2 * C + 1) * (κ ^ 2 / (8 * (X * G ^ 2 * C + 1))) = κ ^ 2 / 8 by
      field_simp] at h
    nlinarith [hr.le]
  set Q := fun t => qc t + (1 - χ t) * l2Inner e (b t) (A (b t)) +
    σ t * l2Inner e (b t) (A' (b t))
  have hQ : ∀ t, ∃ d, HasDerivAt Q d t ∧ μ t * κ * E t ≤ d := fun t => by
    set v := formVelocity b t
    have hqc : HasDerivAt qc (2 * l2Inner e v (starCovCurl e 0 (b t))) t := by
      refine (hasDerivAt_l2Inner e hb (isSmoothPath_starCovCurl_zero (e := e) hb) t).congr_deriv ?_
      rw [formVelocity_starCovCurl_zero (e := e) hb, ← l2Inner_starCovCurl_comm e h0 (hbc t)
        (hvc t), l2Inner_comm e (starCovCurl e 0 (b t))]
      ring
    have hχd : HasDerivAt (fun s => 1 - χ s) (-deriv χ t) t :=
      ((hK.smooth_switch.differentiable (by simp) t).hasDerivAt).const_sub 1
    have hσd : HasDerivAt σ (deriv σ t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
    refine ⟨_, (hqc.fun_add (hχd.fun_mul ((hblind π).hasDerivAt hb hbc t))).fun_add
      (hσd.fun_mul (hblind'.hasDerivAt hb hbc t)), ?_⟩
    have hsplit := l2Inner_switchedHessian_right (P := P) (π := π) (P' := P') (π' := π') (hvc t)
      (hbc t) (1 - χ t) (σ t)
    have hdξ : IsConnection (covDeriv e 0 (u t).1) := isConnection_exact (hξs t) (hξre t)
    have hkill : l2Inner e (covDeriv e 0 (u t).1) (L t) = 0 := by
      rw [l2Inner_switchedHessian_right hdξ (hbc t),
        ← l2Inner_starCovCurl_comm e h0 hdξ (hbc t), starCovCurl_covDeriv_trivial (hξs t) (hξre t),
        ← (hblind π).symm _ _ hdξ (hbc t), (hblind π).exact_eq_zero _ (hξs t) (hξre t),
        ← hblind'.symm _ _ hdξ (hbc t), hblind'.exact_eq_zero _ (hξs t) (hξre t)]
      simp [l2Inner]
    set S := fun y : Form M =>
      matForm (symmMatrix e H.frame t) (matForm (cofactorField e (H.frame t)) y)
    have hSc : ∀ {y : Form M}, IsConnection y → IsConnection (S y) := fun hy =>
      isConnection_matForm _ _ (isConnection_matForm_cofactor _ _ hy)
    have hvv : l2Inner e v (L t) =
        μ t * (l2Inner e (L t) (S (L t)) + l2Inner e (L t) (S (R t))) := by
      have hv' : v = covDeriv e 0 (u t).1 + μ t • (S (L t) + S (R t)) := by
        rw [← matForm_add, ← matForm_add]
        exact hv t
      have h := l2Inner_add_smul_left e (hc hdξ) (hc ((hSc (hLc t)).add (hSc (hRc t))))
        (hc (hLc t)) 1 (μ t)
      rw [one_smul, ← hv', hkill, l2Inner_add_left (hc (hSc (hLc t))) (hc (hSc (hRc t)))
        (hc (hLc t)), l2Inner_comm e (S (L t)), l2Inner_comm e (S (R t))] at h
      linarith
    have hS₂ : l2Inner e (S (R t)) (S (R t)) ≤ κ ^ 2 / 8 * E t :=
      calc _ ≤ X * l2Inner e (R t) (R t) := hup t (R t) (hc (hRc t))
        _ ≤ X * (G ^ 2 * r * (C * E t)) := mul_le_mul_of_nonneg_left (hR t) hX
        _ = X * (G ^ 2 * r * C) * E t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (l2Inner_self_nonneg _)
    have hcross : 2 * |l2Inner e (L t) (S (R t))| ≤ 3 * κ / 4 * E t := by
      refine (two_mul_abs_l2Inner_le (hc (hLc t)) (hc (hSc (hRc t))) (half_pos hκ)).trans ?_
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS₂ (by positivity))).trans_eq ?_
      simp only [E]
      field_simp
      ring
    have hμ := zero_le_one.trans (hK.one_le_factor t)
    have hmain : μ t * (5 * κ / 4) * E t ≤ 2 * l2Inner e v (L t) := by
      rw [hvv]
      have h1 := mul_le_mul_of_nonneg_left (hlow t (L t) (hc (hLc t))) hμ
      have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (l2Inner e (L t) (S (R t)))) hμ
      have h3 := mul_le_mul_of_nonneg_left hcross hμ
      simp only [E] at h3 ⊢
      linarith
    have hqA := ((hblind π).abs_le (hbc t) (hζ t) (hζre t)).trans
      (mul_le_mul_of_nonneg_left (hζle t) (by positivity))
    have hqA' := (hblind'.abs_le (hbc t) (hζ t) (hζre t)).trans
      (mul_le_mul_of_nonneg_left (hζle t) (by positivity))
    have hslow : |deriv σ t| + |deriv χ t| ≤ η₁ * μ t :=
      (hK.slow t).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hμ)
    have hdrift : |deriv χ t| * |l2Inner e (b t) (A (b t))| +
        |deriv σ t| * |l2Inner e (b t) (A' (b t))| ≤ κ / 4 * μ t * E t := by
      have hE : 0 ≤ C * E t := mul_nonneg hC.le (l2Inner_self_nonneg _)
      have p1 : |l2Inner e (b t) (A (b t))| ≤ D * (C * E t) := by
        refine le_trans (by linarith : _ ≤ (1 + (G * P.norm π) ^ 2) / 2 * (C * E t))
          (mul_le_mul_of_nonneg_right ?_ hE)
        simp only [hDdef]
        linarith [hY]
      have p2 : |l2Inner e (b t) (A' (b t))| ≤ D * (C * E t) := by
        refine le_trans (by linarith : _ ≤ (1 + Y) / 2 * (C * E t))
          (mul_le_mul_of_nonneg_right ?_ hE)
        simp only [hDdef]
        linarith [sq_nonneg (G * P.norm π)]
      have hk : η₁ * (D * C + 1) = κ / 4 := by
        rw [hη₁def]
        field_simp
      calc _ ≤ |deriv χ t| * (D * (C * E t)) + |deriv σ t| * (D * (C * E t)) :=
            add_le_add (mul_le_mul_of_nonneg_left p1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left p2 (abs_nonneg _))
        _ = (|deriv σ t| + |deriv χ t|) * (D * C) * E t := by ring
        _ ≤ η₁ * μ t * (D * C + 1) * E t := mul_le_mul_of_nonneg_right
            (mul_le_mul hslow (by linarith) (mul_nonneg hD hC.le) (by positivity))
            (l2Inner_self_nonneg _)
        _ = _ := by rw [mul_right_comm η₁, hk]
    have a1 := neg_abs_le (-deriv χ t * l2Inner e (b t) (A (b t)))
    have a2 := neg_abs_le (deriv σ t * l2Inner e (b t) (A' (b t)))
    rw [abs_mul, abs_neg] at a1
    rw [abs_mul] at a2
    simp only [L] at hmain
    rw [hsplit] at hmain
    linarith
  choose d hd hdE using hQ
  have hd0 : ∀ t, 0 ≤ d t := fun t => le_trans (mul_nonneg
    (mul_nonneg (zero_le_one.trans (hK.one_le_factor t)) hκ.le) (l2Inner_self_nonneg _)) (hdE t)
  have hmono : Monotone Q := monotone_of_hasDerivAt_nonneg hd hd0
  have hlim : ∀ (f : OrientedFrame o) (l : Filter ℝ), Tendsto (fun t => |t|) l atTop →
      (∀ᶠ t in l, K.frame t = f) → Tendsto Q l (𝓝 0) := fun f l hl hf => by
    have hex : IsExpSmall e univ fun t => turnPair (f.transition e) (u t) :=
      isExpSmall_turnPair (fun i j => contMDiff_transition f e i j)
        ⟨hu.1, hu.2.1⟩ hu.2.2.2
    obtain ⟨h1, h2⟩ := tendsto_l2Inner_of_isExpSmall hex hl
    have heq : ∀ᶠ t in l, b t = (turnPair (f.transition e) (u t)).2 :=
      hf.mono fun t ht => by simp only [b, fixedComponents, symmMatrix, turnPair, ht]
    have hlim0 : Tendsto (fun t => (1 + D) * l2Inner e (b t) (b t) +
        l2Inner e (starCovCurl e 0 (b t)) (starCovCurl e 0 (b t))) l (𝓝 0) := by
      have h := (h1.const_mul (1 + D)).add h2
      rw [mul_zero, add_zero] at h
      exact h.congr' (heq.mono fun t ht => by simp only [ht])
    refine squeeze_zero_norm (fun t => ?_) hlim0
    rw [Real.norm_eq_abs]
    refine (abs_add_three _ _ _).trans ?_
    have hb0 := hc (hbc t)
    have q1 := two_mul_abs_l2Inner_le hb0 (hc (isConnection_starCovCurl_zero (e := e) (hbc t)))
      (e := e) one_pos
    have q2 := (two_mul_abs_l2Inner_le (e := e) hb0 (hc ((hblind π).conn _ (hbc t)))
      one_pos).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((hblind π).bound _ (hbc t)) (inv_nonneg.2 zero_le_one)))
    have q3 := (two_mul_abs_l2Inner_le (e := e) hb0 (hc (hblind'.conn _ (hbc t)))
      one_pos).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hblind'.bound _ (hbc t)) (inv_nonneg.2 zero_le_one)))
    rw [inv_one, one_mul, one_mul] at q1 q2 q3
    rw [abs_mul, abs_mul, abs_of_nonneg (hs t).1, abs_of_nonneg (hσ t).1]
    have w2 := mul_le_of_le_one_left (abs_nonneg (l2Inner e (b t) (A (b t)))) (hs t).2
    have w3 := mul_le_of_le_one_left (abs_nonneg (l2Inner e (b t) (A' (b t)))) (hσ t).2
    have hbb : 0 ≤ l2Inner e (b t) (b t) := l2Inner_self_nonneg _
    have hcc : 0 ≤ l2Inner e (starCovCurl e 0 (b t)) (starCovCurl e 0 (b t)) :=
      l2Inner_self_nonneg _
    simp only [hDdef, qc, A, A'] at *
    linarith
  have hQ0 : ∀ t, Q t = 0 := fun t => le_antisymm
    (hmono.ge_of_tendsto (hlim e' atTop tendsto_abs_atTop_atTop
      ((eventually_ge_atTop (1 : ℝ)).mono K.frame_right)) t)
    (hmono.le_of_tendsto (hlim e atBot tendsto_abs_atBot_atTop
      ((eventually_le_atBot (0 : ℝ)).mono K.frame_left)) t)
  have hE0 : ∀ t, E t = 0 := fun t => by
    have h : d t = 0 := (hd t).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall hQ0))
    have h' := hdE t
    rw [h] at h'
    exact le_antisymm (nonpos_of_mul_nonpos_right h'
      (mul_pos (lt_of_lt_of_le one_pos (hK.one_le_factor t)) hκ)) (l2Inner_self_nonneg _)
  have hvel : ∀ t, formVelocity b t = covDeriv e 0 (u t).1 := fun t => by
    have hR0 : R t = 0 := eq_zero_of_l2Inner_self_eq_zero (e := e) (hc (hRc t))
      (le_antisymm ((hR t).trans_eq (by rw [hE0 t, mul_zero, mul_zero])) (l2Inner_self_nonneg _))
    have hL0 : L t = 0 := eq_zero_of_l2Inner_self_eq_zero (e := e) (hc (hLc t)) (hE0 t)
    refine (hv t).trans ?_
    rw [show switchedHessian P π π' (1 - χ t) (σ t) (b t) = 0 from hL0,
      show P.gradientDeriv (coefficientPath P a t) 0 (b t) = 0 from hR0, add_zero,
      matForm_zero_right, matForm_zero_right, smul_zero, add_zero]
  have hexact : b 0 = covDeriv e 0 (ζ 0) := sub_eq_zero.1 (eq_zero_of_l2Inner_self_eq_zero
    (e := e) (hc ((hbc 0).sub (isConnection_exact (e := e) (hζ 0) (hζre 0))))
    (le_antisymm ((hζle 0).trans_eq (by rw [show l2Inner e _ _ = 0 from hE0 0, mul_zero]))
      (l2Inner_self_nonneg _)))
  obtain ⟨Ψ, hΨ, hΨre, hdΨ, hbΨ⟩ := exists_family_of_exact_velocity (e := e) (ξ := fun t => (u t).1)
    hu.1 hξre hb hvel (hζ 0) (hζre 0) hexact
  refine ⟨Ψ, hΨ, hΨre, hdΨ, fun t => ?_⟩
  have h := congrArg (matForm (e.transition (K.frame t))) (hbΨ t)
  rw [← covDeriv_matForm e (K.frame t) 0 (Ψ t), matForm_zero_right] at h
  rw [← h]
  exact (matForm_transition_symm _ _ _).symm

end FarTopology.InstantonClosed

end
