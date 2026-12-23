/-
A solution of time dependent data near a solution with the same start, with the same phases, is
that solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingDynamics
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalUniqueness

/-!
# Uniqueness of solutions near a solution of time dependent data

Where the adjoint linearised equation with gauge fixing along a solution has solutions of bounded
integral up to finitely many test paths orthogonal to the orbits, a second solution with the same
start that is near the first and is orthogonal to the test paths is the first.  The radius depends
only on the bounds.  The inner products are those of the moving volume, read in the first frame
through its density `w`: a solution `(p, u)` of the adjoint equation satisfies
`⟪u, d φ⟫ = -⟪w p', φ⟫` and `u' + w d p + H^* u + ρ f ∈ span (test paths)`, `d` the gauge action
and `H` the linearised field.

* `FarTopology.InstantonClosed.norm_le_exp_mul`: a Grönwall bound in both directions.
* `FarTopology.InstantonClosed.exists_uniform_radius_eq_of_phases_path`,
  `FarTopology.InstantonClosed.exists_radius_eq_of_phases_path`: uniqueness.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A path moving at a relative rate with primitive in `[0, K]` changes by at most `exp (k K)`. -/
theorem norm_le_exp_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u u' : ℝ → E}
    {n ν : ℝ → ℝ} {k K : ℝ} (hk : 0 ≤ k) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, ‖u' t‖ ≤ k * ν t * ‖u t‖) (hn : ∀ t, HasDerivAt n (ν t) t)
    (hnK : ∀ t, n t ∈ Icc 0 K) (s t : ℝ) : ‖u s‖ ≤ Real.exp (k * K) * ‖u t‖ := by
  set v : ℝ → ℝ := fun r => ‖u r‖ ^ 2
  have hv : ∀ r, HasDerivAt v (2 * ⟪u r, u' r⟫) r := fun r => (hu r).norm_sq
  have habs : ∀ r, |2 * ⟪u r, u' r⟫| ≤ 2 * k * ν r * v r := fun r => by
    rw [abs_mul, abs_of_pos two_pos]
    have := (abs_real_inner_le_norm (u r) (u' r)).trans
      (mul_le_mul_of_nonneg_left (hu' r) (norm_nonneg _))
    simp only [v]
    nlinarith
  have hE : ∀ σ r, HasDerivAt (fun r => v r * Real.exp (σ * (2 * k * n r)))
      ((2 * ⟪u r, u' r⟫ + σ * (2 * k * ν r) * v r) * Real.exp (σ * (2 * k * n r))) r := fun σ r =>
    ((hv r).mul (((hn r).const_mul (2 * k)).const_mul σ).exp).congr_deriv (by ring)
  have hanti : Antitone fun r => v r * Real.exp (-1 * (2 * k * n r)) :=
    antitone_of_deriv_nonpos (fun r => (hE (-1) r).differentiableAt) fun r => by
      rw [(hE (-1) r).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.1 (habs r)).2])
        (Real.exp_pos _).le
  have hmono : Monotone fun r => v r * Real.exp (1 * (2 * k * n r)) :=
    monotone_of_deriv_nonneg (fun r => (hE 1 r).differentiableAt) fun r => by
      rw [(hE 1 r).deriv]
      exact mul_nonneg (by linarith [(abs_le.1 (habs r)).1]) (Real.exp_pos _).le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
  show v s ≤ v t * _
  have key : ∀ a b, v s * Real.exp a ≤ v t * Real.exp b → b - a ≤ 2 * (k * K) →
      v s ≤ v t * Real.exp (2 * (k * K)) := fun a b h hab => by
    rw [← le_div_iff₀ (Real.exp_pos a), mul_div_assoc, ← Real.exp_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hab) (sq_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left (hnK t).2 hk
  have h2 := mul_nonneg hk (hnK s).1
  have h3 := mul_le_mul_of_nonneg_left (hnK s).2 hk
  have h4 := mul_nonneg hk (hnK t).1
  push_cast
  rcases le_total t s with h | h
  · exact key _ _ (hanti h) (by linarith)
  · exact key _ _ (hmono h) (by linarith)

/-- The primitive of a rate times a bounded function, with the limit at `-∞`, when the rate has a
primitive in `[0, K]`. -/
theorem exists_primitive_mul {ν n f : ℝ → ℝ} {S K : ℝ} (hνc : Continuous ν) (hν : ∀ t, 0 ≤ ν t)
    (hfc : Continuous f) (hf : ∀ t, f t ∈ Icc 0 S) (hn : ∀ t, HasDerivAt n (ν t) t)
    (hnK : ∀ t, n t ∈ Icc 0 K) : ∃ (Y : ℝ → ℝ) (Y₀ : ℝ), (∀ t, HasDerivAt Y (ν t * f t) t) ∧
      Tendsto Y atBot (𝓝 Y₀) ∧ ∀ t, Y t - Y₀ ∈ Icc 0 (S * K) := by
  have hμc : Continuous fun t => ν t * f t := hνc.mul hfc
  set Y : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ν s * f s
  have hYd : ∀ t, HasDerivAt Y (ν t * f t) t :=
    fun t => (hμc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hYmono : Monotone Y := monotone_of_deriv_nonneg (fun t => (hYd t).differentiableAt)
    fun t => by rw [(hYd t).deriv]; exact mul_nonneg (hν t) (hf t).1
  have hS : 0 ≤ S := (hf 0).1.trans (hf 0).2
  have hYdiff : ∀ s t, s ≤ t → Y t - Y s ≤ S * K := fun s t hst => by
    have hYn : Monotone fun t => S * n t - Y t :=
      monotone_of_deriv_nonneg (fun t => (((hn t).const_mul S).sub (hYd t)).differentiableAt)
        fun t => by
          rw [(((hn t).const_mul S).fun_sub (hYd t)).deriv, sub_nonneg, mul_comm S]
          exact mul_le_mul_of_nonneg_left (hf t).2 (hν t)
    linarith [hYn hst, mul_le_mul_of_nonneg_left (hnK t).2 hS, mul_nonneg hS (hnK s).1]
  have hK : 0 ≤ K := (hnK 0).1.trans (hnK 0).2
  have hYb : BddBelow (range Y) := ⟨Y 0 - S * K, forall_mem_range.2 fun t => by
    rcases le_total t 0 with ht | ht
    · linarith [hYdiff t 0 ht]
    · linarith [hYmono ht, mul_nonneg hS hK]⟩
  refine ⟨Y, ⨅ s, Y s, hYd, tendsto_atBot_ciInf hYmono hYb, fun t => ⟨?_, ?_⟩⟩
  · exact sub_nonneg.2 (ciInf_le hYb t)
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_ciInf fun s => ?_
  rcases le_total s t with hst | hst
  · linarith [hYdiff s t hst]
  · linarith [hYmono hst, mul_nonneg hS hK]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}
  {G : ℝ → Form M → Form M} {K₂ : ℝ} (hD : IsSliceData e F G K₂)

include hD

/-- The derivative of the density in time. -/
def densityRate (t : ℝ) : C^∞⟮𝓡 3, M; ℝ⟯ :=
  -(velocityTrace hD.smooth t * density hD t)

/-- The density moves by its rate. -/
theorem hasDerivAt_density (t : ℝ) (x : M) :
    HasDerivAt (fun s => density hD s x) (densityRate hD t x) t := by
  have h := hasDerivAt_det_transition hD.smooth t x
  refine (h.fun_inv (det_transition_pos e (F t) x).ne').congr_deriv ?_
  have hne := (det_transition_pos e (F t) x).ne'
  show _ = -((pathVelocity e F t x).trace * ((e.transition (F t) x).det)⁻¹)
  field_simp

/-- The density is continuous in time and point. -/
theorem continuous_density : Continuous fun p : ℝ × M => density hD p.1 p.2 :=
  (contMDiff_det_transition hD.smooth).continuous.inv₀ fun p =>
    (det_transition_pos e (F p.1) p.2).ne'

/-- The trace of the velocity of the frames is continuous in time and point. -/
theorem continuous_velocityTrace : Continuous fun p : ℝ × M => velocityTrace hD.smooth p.1 p.2 := by
  simp only [velocityTrace, ContMDiffMap.coeFn_mk, pathVelocity, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.of_apply]
  simp only [fun t : ℝ => congrFun (inv_transition e (F t))]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
    (contMDiff_timeDeriv (hD.smooth i c)).continuous.mul
      (contMDiff_transition_path_inv hD.smooth c i).continuous

/-- The rate of the density is continuous in time and point. -/
theorem continuous_densityRate : Continuous fun p : ℝ × M => densityRate hD p.1 p.2 :=
  ((continuous_velocityTrace hD).mul (continuous_density hD)).neg

variable [T2Space M]

/-- A path of forms times the density. -/
theorem hasDerivAt_scaleForms_density {u u' : ℝ → formFields e} {t : ℝ}
    (hd : ∀ s a x, HasDerivAt (fun r => (toPair (u r).1).2 a x) ((toPair (u' s).1).2 a x) s)
    (hc : ∀ a, Continuous fun p : ℝ × M => (toPair (u p.1).1).2 a p.2)
    (hc' : ∀ a, Continuous fun p : ℝ × M => (toPair (u' p.1).1).2 a p.2) :
    HasDerivAt (fun s => scaleForms e (density hD s) (u s))
      (scaleForms e (densityRate hD t) (u t) + scaleForms e (density hD t) (u' t)) t := by
  refine hasDerivAt_formFields (u' := fun s => scaleForms e (densityRate hD s) (u s) +
    scaleForms e (density hD s) (u' s)) (fun s a x => ?_) fun a => ?_
  · simp only [Submodule.coe_add, map_add, coe_scaleForms, toPair_scaleFields, Prod.snd_add,
      Pi.add_apply]
    exact ((hasDerivAt_density hD s x).smul (hd s a x)).congr_deriv (add_comm _ _)
  · simp only [Submodule.coe_add, map_add, coe_scaleForms, toPair_scaleFields, Prod.snd_add,
      Pi.add_apply]
    exact ((continuous_densityRate hD).smul (hc a)).add ((continuous_density hD).smul (hc' a))

omit hD [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A bounded smooth path of fields is differentiable point by point. -/
theorem hasDerivAt_fieldPath_apply {u : PairPath M} (hu : IsBddPairPath e u) (s : ℝ) (x : M) :
    HasDerivAt (fun r => hu.fieldPath r x) (hu.timeDeriv.fieldPath s x) s := by
  refine hasDerivAt_of_isometry imaginaryValues.subtypeₗᵢ ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℍ[ℝ])).symm.hasFDerivAt
    |>.comp_hasDerivAt s (f := fun r k => (hu.fieldPath r x).1 k)
    (hasDerivAt_pi.2 fun k => ?_) |>.congr_deriv rfl |>.congr_of_eventuallyEq
      (.of_forall fun r => rfl)
  refine Fin.cases ?_ (fun a => ?_) k
  · have h : HasDerivAt (fun r => (u r).1 x) (deriv (fun r => (u r).1 x) s) s :=
      ((contDiff_time hu.smooth_fst x).differentiable (by simp) s).hasDerivAt
    have e1 : ∀ {v : PairPath M} (hv : IsBddPairPath e v) (r : ℝ),
        (hv.fieldPath r x).1 0 = (v r).1 x := fun hv r =>
      congrFun (congrArg Prod.fst (hv.toPair_fieldPath r)) x
    simp only [e1]
    exact h.congr_deriv (congrFun (congrArg Prod.fst (hu.timeDeriv.toPair_fieldPath s)) x).symm
  · have h : HasDerivAt (fun r => (u r).2 a x) (deriv (fun r => (u r).2 a x) s) s :=
      ((contDiff_time (hu.smooth_snd a) x).differentiable (by simp) s).hasDerivAt
    have e1 : ∀ {v : PairPath M} (hv : IsBddPairPath e v) (r : ℝ),
        (hv.fieldPath r x).1 a.succ = (v r).2 a x := fun hv r =>
      congrFun (congrFun (congrArg Prod.snd (hv.toPair_fieldPath r)) a) x
    simp only [e1]
    exact h.congr_deriv
      (congrFun (congrFun (congrArg Prod.snd (hu.timeDeriv.toPair_fieldPath s)) a) x).symm

omit hD [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A bounded smooth path of fields is continuous in time and point. -/
theorem continuous_fieldPath_apply {u : PairPath M} (hu : IsBddPairPath e u) :
    Continuous fun p : ℝ × M => hu.fieldPath p.1 p.2 := by
  refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => ?_) |>.congr fun p => rfl)
  refine Fin.cases ?_ (fun a => ?_) k
  · exact hu.smooth_fst.continuous.congr fun p =>
      (congrFun (congrArg Prod.fst (hu.toPair_fieldPath p.1)) p.2).symm
  · exact (hu.smooth_snd a).continuous.congr fun p =>
      (congrFun (congrFun (congrArg Prod.snd (hu.toPair_fieldPath p.1)) a) p.2).symm

omit hD [T2Space M] in
/-- A bounded smooth path of fields times a continuous family of smooth functions is
continuous. -/
theorem continuous_scaleFields_fieldPath {u : PairPath M} (hu : IsBddPairPath e u)
    {f : ℝ → C^∞⟮𝓡 3, M; ℝ⟯} (hf : Continuous fun p : ℝ × M => f p.1 p.2) :
    Continuous fun s => scaleFields e (f s) (hu.fieldPath s) := by
  refine continuous_fields ?_ fun a => ?_
  · simp only [toPair_scaleFields, IsBddPairPath.toPair_fieldPath]
    exact hf.smul hu.smooth_fst.continuous
  · simp only [toPair_scaleFields, IsBddPairPath.toPair_fieldPath]
    exact hf.smul (hu.smooth_snd a).continuous

/-- A bounded smooth path of fields times the density. -/
theorem hasDerivAt_scaleFields_density {u : PairPath M} (hu : IsBddPairPath e u) (t : ℝ) :
    HasDerivAt (fun s => scaleFields e (density hD s) (hu.fieldPath s))
      (scaleFields e (densityRate hD t) (hu.fieldPath t) +
        scaleFields e (density hD t) (hu.timeDeriv.fieldPath t)) t :=
  hasDerivAt_fields_of_components (u' := fun s => scaleFields e (densityRate hD s)
      (hu.fieldPath s) +
      scaleFields e (density hD s) (hu.timeDeriv.fieldPath s))
    (fun s x => ((hasDerivAt_density hD s x).fun_smul
      (hasDerivAt_fieldPath_apply hu s x)).congr_deriv (add_comm _ _))
    (((continuous_densityRate hD).smul (continuous_fieldPath_apply hu)).add
      ((continuous_density hD).smul (continuous_fieldPath_apply hu.timeDeriv)))

variable {α β γ : Form M} {Z B : ℝ → Form M} {κ C K : ℝ} {ν n : ℝ → ℝ}

/-- The orbit directions along a solution times the density move by both. -/
theorem hasDerivAt_densityGauge (hZ : IsPathSolution e F G α β Z) (ψ : functionFields e) (t : ℝ) :
    HasDerivAt (fun s => scaleForms e (density hD s) (frameGauge (F s) (hZ.1 s) ψ))
      (scaleForms e (densityRate hD t) (frameGauge (F t) (hZ.1 t) ψ) +
        scaleForms e (density hD t)
          (movingHessian hD.smooth hD.slope t (hZ.1 t) (frameGauge (F t) (hZ.1 t) ψ))) t := by
  have hs := isSmoothPath_frameGauge hD hZ ψ
  have hd := formVelocity_frameGauge hD hZ ψ
  refine hasDerivAt_scaleForms_density hD
    (u := fun s => frameGauge (F s) (hZ.1 s) ψ)
    (u' := fun s => movingHessian hD.smooth hD.slope s (hZ.1 s) (frameGauge (F s) (hZ.1 s) ψ))
    (fun s a x => (hasDerivAt_formVelocity hs s a x).congr_deriv (hd s a x))
    (fun a => (hs a).continuous)
    fun a => ((isSmoothPath_formVelocity hs) a).continuous.congr fun p => hd p.1 a p.2

omit [T2Space M] in
/-- The bound of the velocity of the frames on a form field. -/
theorem norm_frameVelocityField_le {t R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x i j, |pathVelocity e F t x i j| ≤ R) (u : formFields e) :
    ‖frameVelocityField hD t u‖ ≤ 3 * R * ‖u‖ := by
  refine (norm_toFormFields_matForm_le _ (isSmoothPair_toPair u.1).2.2 hR h).trans_eq ?_
  congr 2
  exact formFields_ext (by simp)

omit [T2Space M] in
/-- The linearised field of an orbit direction is bounded by it. -/
theorem norm_movingHessian_frameGauge_le {t R : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ) {A : Form M}
    (hA : IsConnection A) (hV : ∀ x i j, |pathVelocity e F t x i j| ≤ R)
    (hS : ∀ a x, ‖moverForm e F G t A a x‖ ≤ R) (ψ : functionFields e)
    (hψ : κ * ‖ψ‖ ≤ ‖frameGauge (F t) hA ψ‖) :
    ‖movingHessian hD.smooth hD.slope t hA (frameGauge (F t) hA ψ)‖ ≤
      (3 + 2 * ‖hessianBracket‖ / κ) * R * ‖frameGauge (F t) hA ψ‖ := by
  rw [movingHessian_frameGauge hD]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, add_mul]
  refine add_le_add (norm_frameVelocityField_le hD hR hV _) ((norm_bracket_function_le hR
    (fun a x => by simpa [moverField] using hS a x) ψ).trans ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hκ, mul_assoc _ ‖ψ‖ κ, mul_comm ‖ψ‖ κ]
  exact mul_le_mul_of_nonneg_left hψ (by positivity)

/-- The gauge action changes by a bounded factor along a solution. -/
theorem norm_frameGauge_le_exp (hZ : IsPathSolution e F G α β Z) (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hV : ∀ t x i j, |pathVelocity e F t x i j| ≤ ν t)
    (hS : ∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t) (hν : ∀ t, 0 ≤ ν t)
    (hn : ∀ t, HasDerivAt n (ν t) t) (hnK : ∀ t, n t ∈ Icc 0 K) (ψ : functionFields e) (s t : ℝ) :
    ‖frameGauge (F s) (hZ.1 s) ψ‖ ≤
      Real.exp ((3 + 2 * ‖hessianBracket‖ / κ) * K) * ‖frameGauge (F t) (hZ.1 t) ψ‖ :=
  norm_le_exp_mul (u := fun r => frameGauge (F r) (hZ.1 r) ψ) (by positivity)
    (fun r => hasDerivAt_frameGauge hD hZ ψ r)
    (fun r => norm_movingHessian_frameGauge_le hD (hν r) hκ (hZ.1 r) (hV r) (hS r) ψ (hκd r ψ))
    hn hnK s t

/-- The pairing of the difference with an orbit direction moves by the velocity of the frames, the
rates along the first solution and the term at the second. -/
theorem hasDerivAt_inner_densityGauge {G' : ℝ → Form M → Form M} {K' : ℝ}
    (hD' : IsSliceData e F G' K') (hZ : IsPathSolution e F G α β Z)
    (hB : IsPathSolution e F G' α γ B) (ψ : functionFields e) (s : ℝ) :
    HasDerivAt (fun r => ⟪diffField e (hZ.1 r) (hB.1 r),
        scaleForms e (density hD r) (frameGauge (F r) (hZ.1 r) ψ)⟫)
      (⟪frameVelocityField hD s (diffField e (hZ.1 s) (hB.1 s)),
          scaleForms e (density hD s) (frameGauge (F s) (hZ.1 s) ψ)⟫ +
        ⟪diffField e (hZ.1 s) (hB.1 s),
          scaleForms e (densityRate hD s) (frameGauge (F s) (hZ.1 s) ψ) +
            scaleForms e (density hD s)
              (movingHessian hD.smooth hD.slope s (hZ.1 s) (frameGauge (F s) (hZ.1 s) ψ))⟫ -
        ⟪moverField hD' s (hB.1 s), scaleForms e (density hD s)
          (formProj (bracketMap (diffField e (hZ.1 s) (hB.1 s)).1 ψ.1))⟫) s := by
  refine ((hasDerivAt_diffField_pair hD hD' hZ hB s).inner ℝ
    (hasDerivAt_densityGauge hD hZ ψ s)).congr_deriv ?_
  have heq : movingHessian hD.smooth hD.slope s (hZ.1 s) (diffField e (hZ.1 s) (hB.1 s)) +
      (remainderField hD s (hZ.1 s) (hB.1 s) +
        (moverField hD' s (hB.1 s) - moverField hD s (hB.1 s))) =
        frameVelocityField hD s (diffField e (hZ.1 s) (hB.1 s)) +
        (moverField hD' s (hB.1 s) - moverField hD s (hZ.1 s)) := formFields_ext <| by
    simp only [Submodule.coe_add, Submodule.coe_sub]
    rw [← add_assoc, map_add, Prod.snd_add, map_sub, Prod.snd_sub,
      movingHessian_add_remainderField hD]
    simp [frameVelocityField, moverField]
    abel
  have hg0 : ⟪moverField hD' s (hB.1 s),
      scaleForms e (density hD s) (frameGauge (F s) (hB.1 s) ψ)⟫ = 0 :=
    inner_moverField_densityGauge hD' s (hB.1 s) ψ
  rw [frameGauge_diffField (F s) (hZ.1 s) (hB.1 s), map_add, inner_add_right] at hg0
  show ⟪diffField e (hZ.1 s) (hB.1 s), _⟫ +
    ⟪movingHessian hD.smooth hD.slope s (hZ.1 s) (diffField e (hZ.1 s) (hB.1 s)) + _, _⟫ = _
  rw [heq, inner_add_left, inner_sub_left,
    inner_moverField_densityGauge hD s (hZ.1 s) ψ]
  linarith

/-- **The constraint**: the pairing of the difference with the orbit directions grows no faster
than the rates times the difference, also when the second solves other data with the same
frames. -/
theorem abs_inner_densityGauge_le {G' : ℝ → Form M → Form M} {K' : ℝ}
    (hD' : IsSliceData e F G' K') (hZ : IsPathSolution e F G α β Z)
    (hB : IsPathSolution e F G' α γ B) (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hw : ∀ t x, density hD t x ∈ Icc 0 C) (hV : ∀ t x i j, |pathVelocity e F t x i j| ≤ ν t)
    (hS : ∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t ∧ ‖moverForm e F G' t (B t) a x‖ ≤ ν t)
    (hν : ∀ t, 0 ≤ ν t) (hn : ∀ t, HasDerivAt n (ν t) t) (hnK : ∀ t, n t ∈ Icc 0 K)
    {Y : ℝ → ℝ} (hYd : ∀ t, HasDerivAt Y (ν t * ‖diffField e (hZ.1 t) (hB.1 t)‖) t) {Y₀ : ℝ}
    (hY : Tendsto Y atBot (𝓝 Y₀)) (hC : 0 ≤ C) (ψ : functionFields e) (t : ℝ) :
    |⟪diffField e (hZ.1 t) (hB.1 t), scaleForms e (density hD t) (frameGauge (F t) (hZ.1 t) ψ)⟫| ≤
      C * (2 * (3 + 2 * ‖hessianBracket‖ / κ) + 3) *
        Real.exp ((3 + 2 * ‖hessianBracket‖ / κ) * K) * (Y t - Y₀) *
          ‖frameGauge (F t) (hZ.1 t) ψ‖ := by
  set k := 3 + 2 * ‖hessianBracket‖ / κ with hk
  have hexp := fun s => norm_frameGauge_le_exp hD hZ hκ hκd hV (fun s a x => (hS s a x).1) hν hn
    hnK ψ s t
  set b : ℝ → formFields e := fun s => diffField e (hZ.1 s) (hB.1 s)
  set d : ℝ → formFields e := fun s => frameGauge (F s) (hZ.1 s) ψ
  set g : ℝ → ℝ := fun s => ⟪b s, scaleForms e (density hD s) (d s)⟫
  have habs : ∀ s x, |density hD s x| ≤ C := fun s x => abs_le.2
    ⟨by linarith [(hw s x).1], (hw s x).2⟩
  have hscale : ∀ {f : C^∞⟮𝓡 3, M; ℝ⟯} {R : ℝ}, 0 ≤ R → (∀ x, |f x| ≤ R) → ∀ u : formFields e,
      ‖scaleForms e f u‖ ≤ R * ‖u‖ := fun hR h u => norm_scaleFields_le _ hR h u.1
  have hgd : ∀ s, HasDerivAt g
      (⟪frameVelocityField hD s (b s), scaleForms e (density hD s) (d s)⟫ +
        ⟪b s, scaleForms e (densityRate hD s) (d s) + scaleForms e (density hD s)
          (movingHessian hD.smooth hD.slope s (hZ.1 s) (d s))⟫ -
        ⟪moverField hD' s (hB.1 s), scaleForms e (density hD s)
          (formProj (bracketMap (b s).1 ψ.1))⟫) s := fun s =>
    hasDerivAt_inner_densityGauge hD hD' hZ hB ψ s
  set Q := C * (2 * k + 3) * Real.exp (k * K)
  have hk0 : 0 ≤ k := by positivity
  have hg' : ∀ s, |deriv g s| ≤ Q * ‖d t‖ * (ν s * ‖b s‖) := fun s => by
    rw [(hgd s).deriv]
    have e1 : |⟪frameVelocityField hD s (b s), scaleForms e (density hD s) (d s)⟫| ≤
        3 * ν s * ‖b s‖ * (C * ‖d s‖) := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_frameVelocityField_le hD (hν s) (hV s) _) (hscale hC (habs s) _)
        (norm_nonneg _) (by have := hν s; positivity))
    have hrate : ∀ x, |densityRate hD s x| ≤ 3 * ν s * C := fun x => by
      show |-(velocityTrace hD.smooth s x * density hD s x)| ≤ _
      rw [abs_neg, abs_mul]
      refine mul_le_mul ?_ (habs s x) (abs_nonneg _) (by have := hν s; positivity)
      simp only [velocityTrace, ContMDiffMap.coeFn_mk, Matrix.trace_fin_three]
      refine (abs_add_three _ _ _).trans ?_
      linarith [hV s x 0 0, hV s x 1 1, hV s x 2 2]
    have e2 : |⟪b s, scaleForms e (densityRate hD s) (d s) + scaleForms e (density hD s)
          (movingHessian hD.smooth hD.slope s (hZ.1 s) (d s))⟫| ≤
        ‖b s‖ * (3 * ν s * C * ‖d s‖ + C * (k * ν s * ‖d s‖)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (hscale (by have := hν s; positivity) hrate _)
          ((hscale hC (habs s) _).trans (mul_le_mul_of_nonneg_left
            (norm_movingHessian_frameGauge_le hD (hν s) hκ (hZ.1 s) (hV s)
              (fun a x => (hS s a x).1) ψ (hκd s ψ)) hC)))) (norm_nonneg _))
    have e3 : |⟪moverField hD' s (hB.1 s), scaleForms e (density hD s)
          (formProj (bracketMap (b s).1 ψ.1))⟫| ≤
        ‖b s‖ * (2 * ‖hessianBracket‖ / κ * (C * ν s) * ‖d s‖) := by
      rw [Submodule.coe_inner, coe_scaleForms, ← inner_scaleFields, ← coe_scaleForms,
        ← Submodule.coe_inner, real_inner_comm, inner_formProj, real_inner_comm,
        inner_bracketMap_comm, abs_neg, real_inner_comm, ← inner_formProj, real_inner_comm]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_bracket_function_le (R := C * ν s) (mul_nonneg hC (hν s)) (fun a x => ?_) ψ).trans
          ?_) (norm_nonneg _))
      · simp only [coe_scaleForms, toPair_scaleFields, moverField, toPair_toFormFields, norm_smul]
        exact mul_le_mul (habs s x) (hS s a x).2 (norm_nonneg _) hC
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hκ, mul_assoc _ ‖ψ‖ κ,
          mul_comm ‖ψ‖ κ]
        exact mul_le_mul_of_nonneg_left (hκd s ψ) (by have := hν s; positivity)
    have h2 : ‖d s‖ ≤ Real.exp (k * K) * ‖d t‖ := hexp s
    have h3 : 0 ≤ C * ν s * ‖b s‖ := by have := hν s; positivity
    calc _ ≤ 3 * ν s * ‖b s‖ * (C * ‖d s‖) +
          ‖b s‖ * (3 * ν s * C * ‖d s‖ + C * (k * ν s * ‖d s‖)) +
          ‖b s‖ * (2 * ‖hessianBracket‖ / κ * (C * ν s) * ‖d s‖) :=
          (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
      _ = (2 * k + 3) * ‖d s‖ * (C * ν s * ‖b s‖) := by rw [hk]; ring
      _ ≤ (2 * k + 3) * (Real.exp (k * K) * ‖d t‖) * (C * ν s * ‖b s‖) := by gcongr
      _ = _ := by simp only [Q]; ring
  have hg0 : Tendsto g atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun s => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((hscale hC (habs s) _).trans (mul_le_mul_of_nonneg_left (hexp s) hC)) (norm_nonneg _))) ?_
    simpa using (tendsto_diffField_atBot_of_isExpSmall hZ.1 hB.1 hZ.2.2.2.1
      hB.2.2.2.1).norm.mul_const (C * (Real.exp (k * K) * ‖d t‖))
  have hkey : ∀ σ : ℝ, |σ| = 1 → σ * g t ≤ Q * ‖d t‖ * (Y t - Y₀) := fun σ hσ => by
    have hmono : Monotone fun s => Q * ‖d t‖ * Y s - σ * g s :=
      monotone_of_deriv_nonneg
        (fun s => (((hYd s).const_mul (Q * ‖d t‖)).sub
          ((hgd s).const_mul σ)).differentiableAt) fun s => by
        rw [(((hYd s).const_mul (Q * ‖d t‖)).fun_sub ((hgd s).const_mul σ)).deriv, sub_nonneg]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ, one_mul, ← (hgd s).deriv]
        exact hg' s
    have h := le_of_tendsto ((hY.const_mul (Q * ‖d t‖)).sub (hg0.const_mul σ))
      ((eventually_le_atBot t).mono fun s hs => hmono hs)
    linarith
  have h1 := hkey 1 abs_one
  have h2 := hkey (-1) (by simp)
  refine (abs_le.2 ⟨by linarith, by linarith⟩ : |g t| ≤ Q * ‖d t‖ * (Y t - Y₀)).trans_eq ?_
  ring

omit hD [T2Space M] in
/-- A multiplier bounded by a multiple of another is so for the inner product with the field. -/
theorem abs_inner_scaleFields_le {f g : C^∞⟮𝓡 3, M; ℝ⟯} {R : ℝ} (h : ∀ x, |f x| ≤ R * g x)
    (u : PairFields e) : |⟪scaleFields e f u, u⟫| ≤ R * ⟪scaleFields e g u, u⟫ := by
  let g' : C^∞⟮𝓡 3, M; ℝ⟯ := ⟨fun x => R * g x, contMDiff_const.mul g.contMDiff⟩
  let f' : C^∞⟮𝓡 3, M; ℝ⟯ := ⟨fun x => -f x, f.contMDiff.neg⟩
  have e1 : scaleFields e g' u = R • scaleFields e g u :=
    FrameFields.ext' (funext fun x => mul_smul R (g x) (u x))
  have e2 : scaleFields e f' u = -scaleFields e f u :=
    FrameFields.ext' (funext fun x => neg_smul (f x) (u x))
  have h1 := inner_scaleFields_le f g' u fun x => (le_abs_self _).trans (h x)
  have h2 := inner_scaleFields_le f' g' u fun x => (neg_le_abs _).trans (h x)
  rw [e1, real_inner_smul_left] at h1 h2
  rw [e2, inner_neg_left] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

omit [T2Space M] in
/-- Almost orthogonal decompositions for the density. -/
theorem exists_density_decomp {a : ℝ} (ha : 0 < a) (hw : ∀ t x, density hD t x ∈ Icc a C)
    {t : ℝ} (L : functionFields e →ₗ[ℝ] formFields e) (u : formFields e) {η : ℝ}
    (hη : 0 < η) :
    ∃ ψ, ‖u - scaleForms e (density hD t) (L ψ)‖ ≤ (3 * (√C * (√a)⁻¹ + a⁻¹)) * ‖u‖ ∧
      ‖L ψ‖ ≤ (3 * (√C * (√a)⁻¹ + a⁻¹)) * ‖u‖ ∧
      ∀ φ, |⟪u - scaleForms e (density hD t) (L ψ), L φ⟫| ≤ η * ‖L φ‖ := by
  have hne : ∀ x, density hD t x ≠ 0 := fun x => (ha.trans_le (hw t x).1).ne'
  let f : C^∞⟮𝓡 3, M; ℝ⟯ := ⟨fun x => √(density hD t x), fun x =>
    (Real.contDiffAt_sqrt (hne x)).contMDiffAt.comp x ((density hD t).contMDiff x)⟩
  have hf0 : ∀ x, 0 < f x := fun x => Real.sqrt_pos.2 (ha.trans_le (hw t x).1)
  let fi : C^∞⟮𝓡 3, M; ℝ⟯ := ⟨fun x => (f x)⁻¹, f.contMDiff.inv₀ fun x => (hf0 x).ne'⟩
  have hscale : ∀ {k : C^∞⟮𝓡 3, M; ℝ⟯} {R : ℝ}, 0 ≤ R → (∀ x, |k x| ≤ R) → ∀ v : formFields e,
      ‖scaleForms e k v‖ ≤ R * ‖v‖ := fun hR h v => norm_scaleFields_le _ hR h v.1
  have hff : ∀ v : formFields e, scaleForms e f (scaleForms e f v) =
      scaleForms e (density hD t) v := fun v => Subtype.ext (FrameFields.ext' (funext fun x => by
    show f x • (f x • v.1 x) = density hD t x • v.1 x
    rw [smul_smul, show f x * f x = density hD t x from
      Real.mul_self_sqrt (ha.le.trans (hw t x).1)]))
  have hfi : ∀ v : formFields e, scaleForms e f (scaleForms e fi v) = v := fun v =>
    Subtype.ext (FrameFields.ext' (funext fun x => by
      show f x • ((f x)⁻¹ • v.1 x) = v.1 x
      rw [smul_smul, mul_inv_cancel₀ (hf0 x).ne', one_smul]))
  have hif : ∀ v : formFields e, scaleForms e fi (scaleForms e f v) = v := fun v =>
    Subtype.ext (FrameFields.ext' (funext fun x => by
      show (f x)⁻¹ • (f x • v.1 x) = v.1 x
      rw [smul_smul, inv_mul_cancel₀ (hf0 x).ne', one_smul]))
  set S := √C
  set s := (√a)⁻¹
  have hfS : ∀ x, |f x| ≤ S := fun x => by
    rw [abs_of_pos (hf0 x)]; exact Real.sqrt_le_sqrt (hw t x).2
  have hfs : ∀ x, |fi x| ≤ s := fun x => by
    show |(f x)⁻¹| ≤ s
    rw [abs_of_pos (inv_pos.2 (hf0 x))]
    exact inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt (hw t x).1)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hs : 0 ≤ s := inv_nonneg.2 (Real.sqrt_nonneg _)
  obtain ⟨ψ, h1, h2, h3⟩ := exists_nearly_orthogonal (scaleForms e f ∘ₗ L) (scaleForms e fi u)
    (show 0 < η / (S + 1) by positivity)
  simp only [LinearMap.comp_apply] at h1 h2 h3
  have hu : ‖scaleForms e fi u‖ ≤ s * ‖u‖ := hscale hs hfs u
  have hsplit : u - scaleForms e (density hD t) (L ψ) =
      scaleForms e f (scaleForms e fi u - scaleForms e f (L ψ)) := by rw [map_sub, hfi, hff]
  have hss : s * s = a⁻¹ := by simp only [s, ← mul_inv, Real.mul_self_sqrt ha.le]
  refine ⟨ψ, ?_, ?_, fun φ => ?_⟩
  · rw [hsplit]
    refine (hscale hS hfS _).trans ((mul_le_mul_of_nonneg_left (h1.trans
      (mul_le_mul_of_nonneg_left hu (by norm_num))) hS).trans ?_)
    calc _ = 3 * (S * s) * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.2 ha.le)) (by norm_num))
        (norm_nonneg _)
  · rw [← hif (L ψ)]
    refine (hscale hs hfs _).trans ((mul_le_mul_of_nonneg_left (h2.trans
      (mul_le_mul_of_nonneg_left hu (by norm_num))) hs).trans ?_)
    calc _ = 3 * a⁻¹ * ‖u‖ := by rw [← hss]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hS hs)) (by norm_num))
        (norm_nonneg _)
  · rw [hsplit, Submodule.coe_inner, coe_scaleForms, inner_scaleFields, ← coe_scaleForms,
      ← Submodule.coe_inner]
    refine (h3 φ).trans ((mul_le_mul_of_nonneg_left (hscale hS hfS (L φ))
      (by positivity)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

omit [T2Space M] in
/-- The lowest value of the gauge action in the weight of the density. -/
theorem div_sqrt_mul_le {A : Form M} {t : ℝ} {hA : IsConnection A} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hw : ∀ x, density hD t x ∈ Icc 0 C) (ψ : functionFields e)
    (hψ : κ * ‖ψ‖ ≤ ‖frameGauge (F t) hA ψ‖) :
    κ / √(C + 1) * √⟪ψ, scaleFunctions e (density hD t) ψ⟫ ≤ ‖frameGauge (F t) hA ψ‖ := by
  refine le_trans ?_ hψ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ.le
  have h1 : ⟪ψ, scaleFunctions e (density hD t) ψ⟫ ≤ (C + 1) * ‖ψ‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_scaleFields_le
      (density hD t) (C := C + 1) (by positivity) (fun x => ?_) ψ.1) (norm_nonneg _)).trans_eq ?_)
    · rw [abs_of_nonneg (hw x).1]
      linarith [(hw x).2]
    · rw [← Submodule.coe_norm]
      ring
  refine (Real.sqrt_le_sqrt h1).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), mul_comm]

omit [T2Space M] in
/-- The density is bounded below on the orbit directions. -/
theorem mul_norm_sq_le_inner_density {a : ℝ} {t : ℝ} (hw : ∀ x, a ≤ density hD t x)
    (u : formFields e) : a * ‖u‖ ^ 2 ≤ ⟪scaleForms e (density hD t) u, u⟫ := by
  let ka : C^∞⟮𝓡 3, M; ℝ⟯ := ⟨fun _ => a, contMDiff_const⟩
  have h1 := inner_scaleFields_le ka (density hD t) u.1 hw
  rw [show scaleFields e ka u.1 = a • u.1 from FrameFields.ext' (funext fun x => rfl),
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
  exact h1

/-- The gauge action is Lipschitz near each time relative to itself. -/
theorem exists_lipschitz_frameGauge (hZ : IsPathSolution e F G α β Z) (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hV : ∀ t x i j, |pathVelocity e F t x i j| ≤ ν t)
    (hS : ∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t) (hνc : Continuous ν) (hν : ∀ t, 0 ≤ ν t)
    (hn : ∀ t, HasDerivAt n (ν t) t) (hnK : ∀ t, n t ∈ Icc 0 K) (s₀ : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ s ∈ Icc (s₀ - 1) (s₀ + 1), ∀ ψ,
      ‖frameGauge (F s) (hZ.1 s) ψ - frameGauge (F s₀) (hZ.1 s₀) ψ‖ ≤
        L * |s - s₀| * ‖frameGauge (e := e) (F s) (hZ.1 s) ψ‖ := by
  set k := 3 + 2 * ‖hessianBracket‖ / κ
  have hk0 : 0 ≤ k := by positivity
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).exists_bound_of_continuousOn
    hνc.continuousOn
  refine ⟨k * max R 0 * Real.exp (k * K), by positivity, fun s hs ψ => ?_⟩
  have h1 := (convex_Icc (s₀ - 1) (s₀ + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := k * max R 0 * (Real.exp (k * K) * ‖frameGauge (F s) (hZ.1 s) ψ‖))
    (fun r _ => (hasDerivAt_frameGauge hD hZ ψ r).hasDerivWithinAt) (fun r hr => ?_)
    (⟨by linarith, by linarith⟩ : s₀ ∈ Icc (s₀ - 1) (s₀ + 1)) hs
  · rw [Real.norm_eq_abs] at h1
    exact h1.trans_eq (by ring)
  · refine (norm_movingHessian_frameGauge_le hD (hν r) hκ (hZ.1 r) (hV r) (hS r) ψ
      (hκd r ψ)).trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hk0)
        (norm_frameGauge_le_exp hD hZ hκ hκd hV hS hν hn hnK ψ r s) (norm_nonneg _)
          (by positivity))
    exact ((le_abs_self _).trans (hR r hr)).trans (le_max_left _ _)

omit hD [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Scaling commutes with the projection to the functions. -/
theorem scaleFunctions_funProj (f : C^∞⟮𝓡 3, M; ℝ⟯) (w : PairFields e) :
    scaleFunctions e f (funProj w) = funProj (scaleFields e f w) :=
  Subtype.ext (toPair_injective (by
    rw [coe_scaleFunctions, toPair_scaleFields, toPair_funProj, toPair_funProj,
      toPair_scaleFields]
    exact Prod.ext rfl (funext fun a => funext fun x => by simp)))

omit hD in
/-- The functions of a bounded smooth path move with it. -/
theorem hasDerivAt_funProj_fieldPath {v : PairPath M} (hv : IsBddPairPath e v) (s : ℝ) :
    HasDerivAt (fun r => funProj (hv.fieldPath r)) (funProj (hv.timeDeriv.fieldPath s)) s :=
  ((funProj (e := e)).mkContinuous 2 norm_funProj_le).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_fields hv s)

omit hD in
/-- The forms of a bounded smooth path move with it. -/
theorem hasDerivAt_formProj_fieldPath {v : PairPath M} (hv : IsBddPairPath e v) (s : ℝ) :
    HasDerivAt (fun r => formProj (hv.fieldPath r)) (formProj (hv.timeDeriv.fieldPath s)) s :=
  ((formProj (e := e)).mkContinuous 1
    fun w => (norm_formProj_le w).trans_eq (one_mul _).symm).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_fields hv s)

/-- The functions of a bounded smooth path times the density. -/
theorem hasDerivAt_scaleFunctions_density {v : PairPath M} (hv : IsBddPairPath e v) (s : ℝ) :
    HasDerivAt (fun r => scaleFunctions e (density hD r) (funProj (hv.fieldPath r)))
      (scaleFunctions e (densityRate hD s) (funProj (hv.fieldPath s)) +
        scaleFunctions e (density hD s) (funProj (hv.timeDeriv.fieldPath s))) s := by
  simp only [scaleFunctions_funProj, ← map_add funProj]
  exact ((funProj (e := e)).mkContinuous 2 norm_funProj_le).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_scaleFields_density hD hv s)

omit hD [T2Space M] in
/-- The functions of a bounded smooth path times a continuous family are continuous. -/
theorem continuous_scaleFunctions_fieldPath {v : PairPath M} (hv : IsBddPairPath e v)
    {f : ℝ → C^∞⟮𝓡 3, M; ℝ⟯} (hf : Continuous fun p : ℝ × M => f p.1 p.2) :
    Continuous fun s => scaleFunctions e (f s) (funProj (hv.fieldPath s)) := by
  simp only [scaleFunctions_funProj]
  exact ((funProj (e := e)).mkContinuous 2 norm_funProj_le).continuous.comp
    (continuous_scaleFields_fieldPath hv hf)

omit [T2Space M] in
/-- The gauge action on the functions of a bounded smooth path, times a continuous family, is
continuous. -/
theorem continuous_scaleForms_frameGauge (hZ : IsPathSolution e F G α β Z) {v : PairPath M}
    (hv : IsBddPairPath e v) {f : ℝ → C^∞⟮𝓡 3, M; ℝ⟯}
    (hf : Continuous fun p : ℝ × M => f p.1 p.2) :
    Continuous fun s =>
      scaleForms e (f s) (frameGauge (F s) (hZ.1 s) (funProj (hv.fieldPath s))) := by
  have hsd : ∀ a, IsSmoothFamily fun s x => covDeriv (F s) (Z s) (v s).1 a x := fun a =>
    (pathPureGauge_mem_smoothPaths hD.smooth hZ.2.1 hZ.1 hv.smooth_fst
      fun s x => (hv.re_eq_zero s x).1).1.2 a
  refine (formFields e).subtypeₗᵢ.isometry.isEmbedding.isInducing.continuous_iff.2
    (continuous_fields ?_ fun a => ?_)
  · exact (continuous_const (y := (0 : ℍ[ℝ]))).congr fun p =>
      (congrFun (mem_formFields.1 (scaleForms e (f p.1) (frameGauge (F p.1) (hZ.1 p.1)
        (funProj (hv.fieldPath p.1)))).2) p.2).symm
  · refine (hf.smul (hsd a).continuous).congr fun p => ?_
    simp [toPair_scaleFields, toPair_frameGauge, toPair_funProj, hv.toPair_fieldPath p.1]

omit [T2Space M] in
/-- The square of the functions in the weight tends to zero with the path. -/
theorem tendsto_inner_scaleFunctions (hC : 0 ≤ C) (hw : ∀ s x, density hD s x ∈ Icc 0 C)
    {v : PairPath M} (hv : IsBddPairPath e v)
    (h0 : Tendsto (fun s => ‖hv.fieldPath s‖) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun s => ⟪funProj (hv.fieldPath s),
      scaleFunctions e (density hD s) (funProj (hv.fieldPath s))⟫) (cocompact ℝ) (𝓝 0) :=
  squeeze_zero_norm (fun s => (norm_inner_le_norm _ _).trans
    (mul_le_mul (norm_funProj_le _) ((norm_scaleFields_le _ hC (fun x => by
      rw [abs_of_nonneg (hw s x).1]; exact (hw s x).2) _).trans
        (mul_le_mul_of_nonneg_left (norm_funProj_le _) hC)) (norm_nonneg _) (by positivity)))
    (by simpa using (h0.const_mul 2).mul ((h0.const_mul 2).const_mul C))

omit [T2Space M] in
/-- The rate of the density is bounded by it times the trace of the velocity of the frames. -/
theorem abs_inner_densityRate_le {t R : ℝ} (hw : ∀ x, 0 ≤ density hD t x)
    (hR : ∀ x, |velocityTrace hD.smooth t x| ≤ R) (ψ : functionFields e) :
    |⟪ψ, scaleFunctions e (densityRate hD t) ψ⟫| ≤
      R * ⟪ψ, scaleFunctions e (density hD t) ψ⟫ := by
  show |⟪(ψ : PairFields e), scaleFields e (densityRate hD t) ψ.1⟫| ≤
    R * ⟪(ψ : PairFields e), scaleFields e (density hD t) ψ.1⟫
  rw [real_inner_comm, real_inner_comm (scaleFields e (density hD t) ψ.1)]
  refine abs_inner_scaleFields_le (fun x => ?_) _
  show |-(velocityTrace hD.smooth t x * density hD t x)| ≤ _
  rw [abs_neg, abs_mul, abs_of_nonneg (hw x)]
  exact mul_le_mul_of_nonneg_right (hR x) (hw x)

omit [T2Space M] in
/-- The weight of the density is not negative. -/
theorem inner_scaleFunctions_density_nonneg {t : ℝ} (hw : ∀ x, 0 ≤ density hD t x)
    (ψ : functionFields e) : 0 ≤ ⟪ψ, scaleFunctions e (density hD t) ψ⟫ := by
  show 0 ≤ ⟪(ψ : PairFields e), scaleFields e (density hD t) ψ.1⟫
  rw [real_inner_comm, FrameFields.inner_def]
  exact integral_nonneg fun x => by
    simp only [scaleFields_apply, real_inner_smul_left]
    exact mul_nonneg (hw x) real_inner_self_nonneg

/-- The square of the functions of a bounded smooth path in the weight moves with both. -/
theorem hasDerivAt_inner_scaleFunctions_density {v : PairPath M} (hv : IsBddPairPath e v)
    (s : ℝ) :
    HasDerivAt (fun r => ⟪funProj (hv.fieldPath r),
        scaleFunctions e (density hD r) (funProj (hv.fieldPath r))⟫)
      (2 * ⟪funProj (hv.fieldPath s),
          scaleFunctions e (density hD s) (funProj (hv.timeDeriv.fieldPath s))⟫ +
        ⟪funProj (hv.fieldPath s),
          scaleFunctions e (densityRate hD s) (funProj (hv.fieldPath s))⟫) s := by
  refine ((hasDerivAt_funProj_fieldPath hv s).inner ℝ
    (hasDerivAt_scaleFunctions_density hD hv s)).congr_deriv ?_
  rw [inner_add_right, real_inner_comm (scaleFunctions e (density hD s)
    (funProj (hv.fieldPath s))), show ⟪scaleFunctions e (density hD s)
    (funProj (hv.fieldPath s)), funProj (hv.timeDeriv.fieldPath s)⟫ =
    ⟪funProj (hv.fieldPath s), scaleFunctions e (density hD s)
      (funProj (hv.timeDeriv.fieldPath s))⟫ from inner_scaleFields _ _ _]
  ring

omit [T2Space M] in
/-- The gauge action on the functions of a bounded smooth path is continuous. -/
theorem continuous_frameGauge_fieldPath (hZ : IsPathSolution e F G α β Z) {v : PairPath M}
    (hv : IsBddPairPath e v) :
    Continuous fun s => frameGauge (F s) (hZ.1 s) (funProj (hv.fieldPath s)) := by
  let k1 : C^∞⟮𝓡 3, M; ℝ⟯ := ⟨fun _ => 1, contMDiff_const⟩
  have hk1 : ∀ u : formFields e, scaleForms e k1 u = u := fun u =>
    Subtype.ext (FrameFields.ext' (funext fun x => one_smul ℝ (u.1 x)))
  simpa only [hk1] using continuous_scaleForms_frameGauge hD hZ hv (f := fun _ => k1)
    continuous_const

omit [T2Space M] in
/-- The rate of the density is bounded by a continuous rate times it, without support outside the
window in which the frames move. -/
theorem exists_densityRate_bound {lo hi : ℝ} (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0)
    (hw : ∀ t x, 0 ≤ density hD t x) : ∃ (σ : ℝ → ℝ) (Ω : ℝ), Continuous σ ∧
      (∀ t, σ t ∈ Icc 0 Ω) ∧ (∀ t, t ∉ Icc lo hi → σ t = 0) ∧
      ∀ t (ψ : functionFields e), |⟪ψ, scaleFunctions e (densityRate hD t) ψ⟫| ≤
        σ t * ⟪ψ, scaleFunctions e (density hD t) ψ⟫ := by
  let g : ℝ → C(M, ℝ) := fun s =>
    ⟨fun x => velocityTrace hD.smooth s x, (velocityTrace hD.smooth s).contMDiff.continuous⟩
  have hgc : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_velocityTrace hD)
  have hg0 : ∀ s, s ∉ Icc lo hi → ‖g s‖ = 0 := fun s hs => by
    rw [norm_eq_zero]
    ext x
    simp [g, velocityTrace, hwin s hs]
  obtain ⟨Ω, hΩ⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    hgc.continuousOn
  refine ⟨fun s => ‖g s‖, max Ω 0, hgc.norm, fun s => ⟨norm_nonneg _, ?_⟩, hg0, fun s ψ =>
    abs_inner_densityRate_le hD (hw s) (fun x => (g s).norm_coe_le_norm x) ψ⟩
  by_cases hs : s ∈ Icc lo hi
  · exact (hΩ s hs).trans (le_max_left _ _)
  · exact (hg0 s hs).trans_le (le_max_right _ _)

/-- A decaying bounded smooth path of pairs has the regularity and decay that uniqueness asks of a
solution of the adjoint equation in the weight of the density. -/
theorem weightedPath_regularity (hZ : IsPathSolution e F G α β Z) (hC : 0 ≤ C)
    (hw : ∀ t x, density hD t x ∈ Icc 0 C) {v : PairPath M} (hv : IsBddPairPath e v)
    (hv0 : Tendsto (fun t => ‖hv.fieldPath t‖) (cocompact ℝ) (𝓝 0))
    (hv0' : Tendsto (fun t => ‖hv.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0)) :
    ∃ p'' : ℝ → functionFields e,
      (∀ t, HasDerivAt (fun s => funProj (hv.fieldPath s))
        (funProj (hv.timeDeriv.fieldPath t)) t) ∧
      (∀ t, HasDerivAt (fun s => scaleFunctions e (density hD s)
        (funProj (hv.timeDeriv.fieldPath s))) (p'' t) t) ∧
      (∀ t, HasDerivAt (fun s => ⟪funProj (hv.fieldPath s),
          scaleFunctions e (density hD s) (funProj (hv.fieldPath s))⟫)
        (2 * ⟪funProj (hv.fieldPath t),
            scaleFunctions e (density hD t) (funProj (hv.timeDeriv.fieldPath t))⟫ +
          ⟪funProj (hv.fieldPath t),
            scaleFunctions e (densityRate hD t) (funProj (hv.fieldPath t))⟫) t) ∧
      (∀ t, HasDerivAt (fun s => formProj (hv.fieldPath s))
        (formProj (hv.timeDeriv.fieldPath t)) t) ∧
      (Continuous fun t => funProj (hv.timeDeriv.fieldPath t)) ∧ Continuous p'' ∧
      (Continuous fun t => ⟪funProj (hv.fieldPath t),
        scaleFunctions e (densityRate hD t) (funProj (hv.fieldPath t))⟫) ∧
      (Continuous fun t => frameGauge (F t) (hZ.1 t) (funProj (hv.fieldPath t))) ∧
      (Continuous fun t => scaleForms e (density hD t)
        (frameGauge (F t) (hZ.1 t) (funProj (hv.fieldPath t)))) ∧
      Tendsto (fun t => ⟪funProj (hv.fieldPath t),
        scaleFunctions e (density hD t) (funProj (hv.fieldPath t))⟫) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ⟪funProj (hv.timeDeriv.fieldPath t),
        scaleFunctions e (density hD t) (funProj (hv.timeDeriv.fieldPath t))⟫)
        (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖formProj (hv.fieldPath t)‖) (cocompact ℝ) (𝓝 0) :=
  ⟨fun t => scaleFunctions e (densityRate hD t) (funProj (hv.timeDeriv.fieldPath t)) +
      scaleFunctions e (density hD t) (funProj (hv.timeDeriv.timeDeriv.fieldPath t)),
    hasDerivAt_funProj_fieldPath hv, hasDerivAt_scaleFunctions_density hD hv.timeDeriv,
    hasDerivAt_inner_scaleFunctions_density hD hv, hasDerivAt_formProj_fieldPath hv,
    continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_funProj_fieldPath hv.timeDeriv t).continuousAt,
    (continuous_scaleFunctions_fieldPath hv.timeDeriv (continuous_densityRate hD)).add
      (continuous_scaleFunctions_fieldPath hv.timeDeriv.timeDeriv (continuous_density hD)),
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_funProj_fieldPath hv t).continuousAt).inner
      (continuous_scaleFunctions_fieldPath hv (continuous_densityRate hD)),
    continuous_frameGauge_fieldPath hD hZ hv,
    continuous_scaleForms_frameGauge hD hZ hv (continuous_density hD),
    tendsto_inner_scaleFunctions hD hC hw hv hv0,
    tendsto_inner_scaleFunctions hD hC hw hv.timeDeriv hv0',
    squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_formProj_le _) hv0⟩

/-- **The bound at one time**: the difference is bounded by the constraint and a small multiple
of its supremum. -/
theorem norm_diffField_path_le {a c ε S Yb lo hi : ℝ} {ι : Type} [Fintype ι]
    (hZ : IsPathSolution e F G α β Z) (hB : IsPathSolution e F G α γ B) (ha : 0 < a) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : ∀ t x, density hD t x ∈ Icc a C) (hlh : lo ≤ hi)
    (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hV : ∀ t x i j, |pathVelocity e F t x i j| ≤ ν t)
    (hS₁ : ∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t) (hνc : Continuous ν) (hν : ∀ t, 0 ≤ ν t)
    (hn : ∀ t, HasDerivAt n (ν t) t) (hnK : ∀ t, n t ∈ Icc 0 K)
    (h : ι → ℝ → formFields e) (hh : ∀ i, Continuous (h i))
    (horth : ∀ i t ψ, ⟪h i t, frameGauge (F t) (hZ.1 t) ψ⟫ = 0)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ι → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + ρ t • f - ∑ i, m i • h i t,
            x⟫ + ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖)
    (hε : 0 ≤ ε)
    (hN : ∀ t, ‖remainderField hD t (hZ.1 t) (hB.1 t)‖ ≤
      ε * ‖diffField e (hZ.1 t) (hB.1 t)‖)
    (hS : ∀ t, ‖diffField e (hZ.1 t) (hB.1 t)‖ ≤ S) {y : ℝ → ℝ}
    (hgauss : ∀ t ψ, |⟪diffField e (hZ.1 t) (hB.1 t),
        scaleForms e (density hD t) (frameGauge (F t) (hZ.1 t) ψ)⟫| ≤
      y t * ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hy : ∀ t, y t ∈ Icc 0 Yb)
    (hphase : ∀ i, ∀ᶠ R in atTop,
      ∫ t in -R..R, ⟪diffField e (hZ.1 t) (hB.1 t), h i t⟫ = 0) (t : ℝ) :
    ‖diffField e (hZ.1 t) (hB.1 t)‖ ≤
      3 * (√C * (√a)⁻¹ + a⁻¹) * y t +
        3 * (√C * (√a)⁻¹ + a⁻¹) * (c * (ε * S)) := by
  have hwt : ∀ s x, density hD s x ∈ Icc 0 C := fun s x => ⟨ha.le.trans (hw s x).1, (hw s x).2⟩
  obtain ⟨σ, Ω, hσc, hσ, hσ0, hΦ'⟩ := exists_densityRate_bound hD hwin fun s x => (hwt s x).1
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS t)
  refine norm_le_of_weightedAdjoint (X := formFields e) (Y := functionFields e)
    (Φ := fun s => scaleFunctions e (density hD s))
    (Φ' := fun s => scaleFunctions e (densityRate hD s)) (σ := σ) (κ := κ / √(C + 1))
    (d := fun s => frameGauge (F s) (hZ.1 s))
    (G := fun s => scaleForms e (density hD s) ∘ₗ frameGauge (F s) (hZ.1 s))
    (H := fun s => movingHessian hD.smooth hD.slope s (hZ.1 s)) (a := a)
    (b := fun s => diffField e (hZ.1 s) (hB.1 s))
    (N := fun s => remainderField hD s (hZ.1 s) (hB.1 s))
    (E := c * (ε * S))
    ha (div_pos hκ (Real.sqrt_pos.2 (by linarith)))
    (fun s φ ψ => inner_scaleFields _ _ _)
    (fun s ψ => inner_scaleFunctions_density_nonneg hD (fun x => (hwt s x).1) ψ) hΦ' hσc hσ hlh
    hσ0 (fun s ψ => div_sqrt_mul_le hD hκ hC (hwt s) ψ (hκd s ψ))
    (fun s ψ => mul_norm_sq_le_inner_density hD (fun x => (hw s x).1) _)
    (fun s ψ => hasDerivAt_frameGauge hD hZ ψ s)
    (exists_lipschitz_frameGauge hD hZ hκ hκd hV hS₁ hνc hν hn hnK)
    (fun s u η hη => exists_density_decomp hD ha hw _ u hη) hh horth ?_
    (hasDerivAt_diffField_path hD hZ hB) (continuous_remainderField hD hZ hB) hS hgauss hy hphase
    (mul_nonneg hc (mul_nonneg hε hS0)) (by positivity) t
  intro ρ f l r' hlr hρ hρs
  obtain ⟨v, hv, m, hv0, hv0', hrow, hrow', hint⟩ := hadj ρ f l r' hlr hρ hρs
  obtain ⟨p'', hp, hq, hr, hu, hp', hp'', he, hd, hG, hp0, hp'0, hu0⟩ :=
    weightedPath_regularity hD hZ hC hwt hv hv0 hv0'
  exact ⟨_, _, p'', _, _, m, hp, hq, hr, hu, hp', hp'', he, hd, hG, hrow, hrow', hp0, hp'0, hu0,
    eventually_integral_inner_le (hasDerivAt_formProj_fieldPath hv)
      (continuous_remainderField hD hZ hB) hN hε hS hint⟩

omit hD in
/-- **A radius of uniqueness for all data with the bounds.**  The radius of uniqueness near a
solution of time dependent data depends only on the bound of the remainder and the bounds of the
density, the gauge action, the adjoint solutions and the rate, not on the data or the window in
which the frames move. -/
theorem exists_uniform_radius_eq_of_phases_path {a κ c K C : ℝ} (hK₂ : 0 ≤ K₂) (ha : 0 < a)
    (hκ : 0 < κ) (hc : 0 ≤ c) (hC : 0 ≤ C) : ∃ r > 0,
    ∀ {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} (hD : IsSliceData e F G K₂) {lo hi : ℝ},
    lo ≤ hi → (∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0) →
    (∀ t x, density hD t x ∈ Icc a C) →
    ∀ {α β γ : Form M} {Z B : ℝ → Form M} (hZ : IsPathSolution e F G α β Z)
      (hB : IsPathSolution e F G α γ B),
    (∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖) →
    ∀ {ι : Type} [Fintype ι] (h : ι → ℝ → formFields e), (∀ i, Continuous (h i)) →
    (∀ i t ψ, ⟪h i t, frameGauge (F t) (hZ.1 t) ψ⟫ = 0) →
    (∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ι → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + ρ t • f - ∑ i, m i • h i t,
            x⟫ + ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖) →
    ∀ (ν n : ℝ → ℝ), Continuous ν → (∀ t, 0 ≤ ν t) → (∀ t, HasDerivAt n (ν t) t) →
    (∀ t, n t ∈ Icc 0 K) → (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) →
    (∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t ∧ ‖moverForm e F G t (B t) a x‖ ≤ ν t) →
    (∀ t a x, ‖B t a x - Z t a x‖ ≤ r) →
    (∀ i, ∀ᶠ R in atTop, ∫ t in -R..R, ⟪diffField e (hZ.1 t) (hB.1 t), h i t⟫ = 0) →
    B = Z := by
  set k := 3 + 2 * ‖hessianBracket‖ / κ
  set Q := C * (2 * k + 3) * Real.exp (k * K) with hQ
  set D₀ := 3 * (√C * (√a)⁻¹ + a⁻¹) with hD₀
  have hQ0 : 0 ≤ Q := by positivity
  have hD₀0 : 0 < D₀ := by positivity
  set r := 1 / (D₀ * c * K₂ * Real.exp (D₀ * (Q * K)) + 1) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨r, hr0, fun {F G} hD {lo hi} hlh hwin hw {α β γ Z B} hZ hB hκd {ι} _ h hh horth hadj ν n
    hν hν0 hn hnK hV hS hsup hphase => ?_⟩
  set b : ℝ → formFields e := fun t => diffField e (hZ.1 t) (hB.1 t)
  have hbd := hasDerivAt_diffField_path hD hZ hB
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun t => (hbd t).continuousAt
  set S₀ := 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * r
  have hbS : ∀ t, ‖b t‖ ≤ S₀ := fun t => by
    rw [Submodule.coe_norm]
    refine norm_fields_le _ hr0.le fun x => ?_
    rw [toPair_diffField]
    exact ⟨by simpa using hr0.le, fun a => hsup t a x⟩
  have hS₀ : 0 ≤ S₀ := (norm_nonneg _).trans (hbS 0)
  -- the primitive of the rate times the difference
  set μ : ℝ → ℝ := fun t => ν t * ‖b t‖
  obtain ⟨Y, Y₀, hYd, hY, hYI⟩ := exists_primitive_mul (f := fun t => ‖b t‖) hν hν0 hbc.norm
    (fun t => ⟨norm_nonneg _, hbS t⟩) hn hnK
  set y : ℝ → ℝ := fun t => Q * (Y t - Y₀)
  have hy : ∀ t, y t ∈ Icc 0 (Q * (S₀ * K)) := fun t =>
    ⟨mul_nonneg hQ0 (hYI t).1, mul_le_mul_of_nonneg_left (hYI t).2 hQ0⟩
  have hgauss : ∀ t ψ, |⟪b t, scaleForms e (density hD t) (frameGauge (F t) (hZ.1 t) ψ)⟫| ≤
      y t * ‖frameGauge (F t) (hZ.1 t) ψ‖ := fun t ψ =>
    abs_inner_densityGauge_le hD hD hZ hB hκ hκd (fun s x => ⟨ha.le.trans (hw s x).1, (hw s x).2⟩)
      hV hS hν0 hn hnK hYd hY hC ψ t
  have hN : ∀ t, ‖remainderField hD t (hZ.1 t) (hB.1 t)‖ ≤ K₂ * r * ‖b t‖ := fun t =>
    hD.remainder t (Z t) (B t - Z t) (hZ.1 t) _ r hr0 (fun a x => hsup t a x) _
  have hbound : ∀ S, (∀ t, ‖b t‖ ≤ S) → ∀ t, ‖b t‖ ≤ D₀ * y t + D₀ * c * (K₂ * r) * S :=
    fun S hS' t => (norm_diffField_path_le hD hZ hB ha hκ hc hC hw hlh hwin hκd hV
      (fun s a x => (hS s a x).1) hν hν0 hn hnK h hh horth hadj (mul_nonneg hK₂ hr0.le) hN hS'
      hgauss hy hphase t).trans_eq (by ring)
  have hzero : ∀ t, b t = 0 := fun t =>
    eq_zero_of_bound (y := y) (y' := fun t => Q * μ t) (μ := fun t => Q * ν t)
      (m := fun t => Q * n t) (K := Q * K) hD₀0 (by positivity) ⟨S₀, hbS⟩ hbound
      (fun t => ((hYd t).sub_const _).const_mul Q) (fun t => by simp [μ, mul_assoc])
      (fun t => mul_nonneg hQ0 (hν0 t)) (fun t => (hn t).const_mul Q)
      (fun t => ⟨mul_nonneg hQ0 (hnK t).1, mul_le_mul_of_nonneg_left (hnK t).2 hQ0⟩)
      (by simpa using (hY.sub_const Y₀).const_mul Q)
      (by
        have hpos : 0 ≤ D₀ * c * K₂ * Real.exp (D₀ * (Q * K)) := by positivity
        calc D₀ * c * (K₂ * r) * Real.exp (D₀ * (Q * K))
            = D₀ * c * K₂ * Real.exp (D₀ * (Q * K)) * r := by ring
          _ < 1 := by
            simp only [r]
            rw [mul_one_div, div_lt_one (by linarith)]
            linarith) t
  funext t
  have h := congrArg (fun x : formFields e => (toPair (x : PairFields e)).2) (hzero t)
  simp only [b, toPair_diffField, ZeroMemClass.coe_zero, map_zero, Prod.snd_zero] at h
  exact sub_eq_zero.1 h

/-- **Uniqueness near a solution of time dependent data.**  There is a radius, depending only on
the bounds, such that a solution within it of another one with the same start, orthogonal to the
test paths, is that one: the bounds are those of the density, the lowest value `κ` of the gauge
action along the first, the constant `c` of the adjoint solutions, and the integral `K` of a bound
of the velocity of the frames and of both curvature and gradient terms. -/
theorem exists_radius_eq_of_phases_path (hK₂ : 0 ≤ K₂) {a κ c K C lo hi : ℝ} (ha : 0 < a)
    (hκ : 0 < κ) (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : ∀ t x, density hD t x ∈ Icc a C) (hlh : lo ≤ hi)
    (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0) : ∃ r > 0,
    ∀ {α β γ : Form M} {Z B : ℝ → Form M} (hZ : IsPathSolution e F G α β Z)
      (hB : IsPathSolution e F G α γ B),
    (∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖) →
    ∀ {ι : Type} [Fintype ι] (h : ι → ℝ → formFields e), (∀ i, Continuous (h i)) →
    (∀ i t ψ, ⟪h i t, frameGauge (F t) (hZ.1 t) ψ⟫ = 0) →
    (∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ι → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + ρ t • f - ∑ i, m i • h i t,
            x⟫ + ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖) →
    ∀ (ν n : ℝ → ℝ), Continuous ν → (∀ t, 0 ≤ ν t) → (∀ t, HasDerivAt n (ν t) t) →
    (∀ t, n t ∈ Icc 0 K) → (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) →
    (∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t ∧ ‖moverForm e F G t (B t) a x‖ ≤ ν t) →
    (∀ t a x, ‖B t a x - Z t a x‖ ≤ r) →
    (∀ i, ∀ᶠ R in atTop, ∫ t in -R..R, ⟪diffField e (hZ.1 t) (hB.1 t), h i t⟫ = 0) →
    B = Z := by
  obtain ⟨r, hr, h⟩ := exists_uniform_radius_eq_of_phases_path (e := e) (K₂ := K₂) (K := K) hK₂ ha
    hκ hc hC
  exact ⟨r, hr, h hD hlh hwin hw⟩

end FarTopology.InstantonClosed

end
