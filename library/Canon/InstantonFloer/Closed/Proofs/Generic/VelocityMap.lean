/-
The equation of trajectories in the weighted velocity and the early end as one smooth map.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.OrderFredholm
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityOperator
import Canon.InstantonFloer.Closed.Proofs.Gluing.FieldMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.VelocityEquation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.WeightedIntegral

/-!
# The model map of trajectories

Let `α` be a connection and `r > 0`.  In the order two of the scale of the extended Hessian `T`
at `α` a path of fields is given by its early end `x` and by `z = ŵ' - (T + σ) ŵ`, where
`ŵ = (cosh t) ^ r ẏ` is its weighted velocity and `σ` avoids the eigenvalues.  The time derivative
of the flow equation, weighted and shifted in the functions, and the equation of the early end in
the slice form one smooth map of the perturbation and `(x, z)`; a trajectory near `α` in the
temporal gauge is a zero.

## Main definitions

* `FarTopology.InstantonClosed.VelocityModel`: the field of the equation and the map.

## Main results

* `FarTopology.InstantonClosed.exists_velocityModel`: it exists.
* `FarTopology.InstantonClosed.VelocityModel.formMap_field`: the field consists of forms.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- The weight of the primitive is integrable. -/
theorem integrable_exp_neg_weightLog {r : ℝ} (hr : 0 < r) :
    Integrable fun t => Real.exp (-weightLog r t) := by
  have hle : ∀ t, Real.exp (-weightLog r t) ≤ Real.exp (r * Real.log 2) * Real.exp (-r * |t|) := by
    intro t
    rw [← Real.exp_add, Real.exp_le_exp, weightLog]
    have h : |t| - Real.log 2 ≤ Real.log (Real.cosh t) := by
      rw [← Real.exp_le_exp, Real.exp_log (Real.cosh_pos t), Real.exp_sub,
        Real.exp_log two_pos, ← Real.cosh_abs t, Real.cosh_eq]
      linarith [Real.exp_pos (-|t|)]
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  have hc : Continuous (weightLog r) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_weightLog r t).continuousAt
  refine ((integrable_exp_neg_abs_time hr).const_mul (Real.exp (r * Real.log 2))).mono'
    hc.neg.rexp.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hle t

/-- The weight of the primitive is at most one. -/
theorem abs_exp_neg_weightLog_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    |Real.exp (-weightLog r t)| ≤ 1 := by
  rw [Real.abs_exp, Real.exp_le_one_iff, neg_nonpos, weightLog]
  exact mul_nonneg hr (Real.log_nonneg (Real.one_le_cosh t))

/-- The weight of the primitive vanishes at the early end. -/
theorem tendsto_exp_neg_weightLog_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => Real.exp (-weightLog r a)) atBot (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  refine (Real.tendsto_log_atTop.comp ?_).const_mul_atTop hr
  refine tendsto_atTop_mono (fun a => ?_)
    ((Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_div_const two_pos)
  rw [Real.cosh_eq]
  simp only [Function.comp_apply]
  linarith [Real.exp_pos a]

/-- A smooth map of a point plus one of a parameter and the point. -/
theorem contDiff_pointSum {A X Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : X → Y} {Γ : A × X → Y} (hΦ : ContDiff ℝ ∞ Φ) (hΓ : ContDiff ℝ ∞ Γ)
    (hΦb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C)
    (hΓb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Γ x‖ ≤ C) :
    ContDiff ℝ ∞ (fun p : A × X => Φ p.2 + Γ p) ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R →
        ‖iteratedFDeriv ℝ k (fun p : A × X => Φ p.2 + Γ p) x‖ ≤ C) ∧
      (∀ a x v, fderiv ℝ (fun p : A × X => Φ p.2 + Γ p) (a, x) v =
        fderiv ℝ Φ x v.2 + fderiv ℝ Γ (a, x) v) ∧
      ∀ a x b, fderiv ℝ (fun p : A × X => Φ p.2 + Γ p) (a, x) (b, 0) =
        fderiv ℝ Γ (a, x) (b, 0) := by
  have hΦ' : ContDiff ℝ ∞ (Φ ∘ ContinuousLinearMap.snd ℝ A X) :=
    hΦ.comp (ContinuousLinearMap.contDiff _)
  have hd : ∀ a x v, fderiv ℝ (fun p : A × X => Φ p.2 + Γ p) (a, x) v =
      fderiv ℝ Φ x v.2 + fderiv ℝ Γ (a, x) v := fun a x v => by
    have h : HasFDerivAt (fun p : A × X => Φ p.2 + Γ p)
        ((fderiv ℝ Φ x).comp (ContinuousLinearMap.snd ℝ A X) + fderiv ℝ Γ (a, x)) (a, x) :=
      (((hΦ.differentiable (by simp) x).hasFDerivAt).comp (a, x) hasFDerivAt_snd).add
        (hΓ.differentiable (by simp) (a, x)).hasFDerivAt
    rw [h.fderiv]
    rfl
  refine ⟨hΦ'.add hΓ, exists_bound_iteratedFDeriv_add hΦ' hΓ (fun k R => ?_) hΓb, hd,
    fun a x b => by rw [hd, map_zero, zero_add]⟩
  obtain ⟨C, hC⟩ := hΦb k R
  refine ⟨C, fun x hx => ?_⟩
  rw [show (fun p : A × X => Φ p.2) = Φ ∘ ContinuousLinearMap.snd ℝ A X from rfl,
      (ContinuousLinearMap.snd ℝ A X).iteratedFDeriv_comp_right hΦ x
      (by exact_mod_cast le_top)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_snd_le _ _ _)).trans (hC _ ((norm_snd_le x).trans hx)))

/-- An identity at zero, read through linear maps. -/
theorem eq_of_linear_zero {A S X : Type*} [AddCommGroup A] [AddCommGroup S] [Module ℝ S]
    [AddCommGroup X] [Module ℝ X] (E : S →ₗ[ℝ] X) (K : S →ₗ[ℝ] S) {f : A × X → X} {b : A} {a : S}
    (h : f (b, E 0) = E (a + K 0)) : f (b, 0) = E a := by
  rwa [map_zero, map_zero, add_zero] at h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The projection to the forms in the order two at `α`. -/
def formMap {α : Form M} (hα : IsConnection α) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  SolvableOperator.scaleMap ((isJetBounded_formPart (e := e)).isScaleBounded hα (le_refl 2))

omit [ConnectedSpace M] in
/-- The projection to the forms on fields. -/
theorem formMap_embed {α : Form M} (hα : IsConnection α) (u : PairFields e) :
    formMap hα ((solvableOperator_extendedHessianEnd hα).embed 2 u) =
      (solvableOperator_extendedHessianEnd hα).embed 2 (formPart u) :=
  SolvableOperator.scaleMap_embed _ u

/-- The projection to the functions less that to the forms in the order two at `α`. -/
def reflectionMap {α : Form M} (hα : IsConnection α) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  ContinuousLinearMap.id ℝ _ - (2 : ℝ) • formMap hα

/-- The terms of order zero of the equation of the weighted velocity beside the field. -/
def velocityShift {α : Form M} (hα : IsConnection α) (r σ : ℝ) :
    ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)) :=
  BoundedContinuousFunction.const ℝ (σ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) +
    scalePath (fun t => r * Real.tanh t) ((isBddSmooth_tanh 0).continuous.const_mul r) (C := |r|)
      (fun t => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_tanh_lt_one t).le)
      (BoundedContinuousFunction.const ℝ (reflectionMap hα))

omit [ConnectedSpace M] in
/-- The value of the shift. -/
theorem velocityShift_apply {α : Form M} (hα : IsConnection α) (r σ t : ℝ)
    (x : Completion (PairFields e)) :
    velocityShift hα r σ t x = σ • x + (r * Real.tanh t) • (x - (2 : ℝ) • formMap hα x) := rfl

/-- The paths of the model in the order two at `α`. -/
abbrev VelocityPaths (e : OrientedFrame o) : Type :=
  ℝ →ᵇ Completion (PairFields e)

/-- **The model of trajectories at `α` with the weight `r`**: the Green operator of the shifted
equation, the primitive, the field of the equation with the brackets of the moving gauge fixing,
and the smooth map with its derivative. -/
structure VelocityModel (P : PerturbationFamily e) {α : Form M} (hα : IsConnection α) (r : ℝ) where
  /-- The shift. -/
  σ : ℝ
  /-- The Green operator: it gives the weighted velocity. -/
  green : VelocityPaths e →L[ℝ] VelocityPaths e
  /-- It solves the shifted equation. -/
  isEndOperator : IsEndOperator toCompletion
    (-(toCompletion ∘ₗ (extendedHessianEnd (e := e) hα + σ • LinearMap.id))) 0 green
  /-- The primitive with the weight. -/
  primitive : VelocityPaths e →L[ℝ] VelocityPaths e
  /-- Its values. -/
  primitive_apply : ∀ f t, primitive f t = ∫ s in Iic t, Real.exp (-weightLog r s) • f s
  /-- Its derivative. -/
  hasDerivAt_primitive : ∀ f t,
    HasDerivAt (primitive f) (Real.exp (-weightLog r t) • f t) t
  /-- It starts at zero. -/
  tendsto_primitive_atBot : ∀ f, Tendsto (primitive f) atBot (𝓝 0)
  /-- Its limit. -/
  tendsto_primitive_atTop : ∀ f,
    Tendsto (primitive f) atTop (𝓝 (∫ s, Real.exp (-weightLog r s) • f s))
  /-- The field of the equation. -/
  field : P.Element × Completion (PairFields e) → Completion (PairFields e)
  /-- It is smooth. -/
  contDiff_field : ContDiff ℝ ∞ field
  /-- Its derivatives are bounded on bounded sets. -/
  bound_field : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k field x‖ ≤ C
  /-- Its values on fields. -/
  field_embed : ∀ q u, field (q, (solvableOperator_extendedHessianEnd hα).embed 2 u) =
    (solvableOperator_extendedHessianEnd hα).embed 2 (fieldTerm P q hα u)
  /-- The brackets of the moving gauge fixing. -/
  gauge : Completion (PairFields e) →L[ℝ] Completion (PairFields e) →L[ℝ]
    Completion (PairFields e)
  /-- Their values on fields. -/
  gauge_embed : ∀ u v, gauge ((solvableOperator_extendedHessianEnd hα).embed 2 u)
      ((solvableOperator_extendedHessianEnd hα).embed 2 v) =
    (solvableOperator_extendedHessianEnd hα).embed 2 (bracketMap u v - formPart (bracketMap u v))
  /-- The derivative in the field at a form is the Hessian there less `T` and the brackets. -/
  fderiv_field_form : ∀ q (b : Form M) (hb : IsConnection b) v,
    fderiv ℝ field (q, (solvableOperator_extendedHessianEnd hα).embed 2 (formField e b hb))
        (0, (solvableOperator_extendedHessianEnd hα).embed 2 v) +
      gauge ((solvableOperator_extendedHessianEnd hα).embed 2 (formField e b hb))
        ((solvableOperator_extendedHessianEnd hα).embed 2 v) =
    (solvableOperator_extendedHessianEnd hα).embed 2
      (hessianEnd P q (hα.add hb) v - extendedHessianEnd hα v)
  /-- The derivative in the perturbation is the gradient. -/
  fderiv_field_param : ∀ q ρ u,
    fderiv ℝ field (q, (solvableOperator_extendedHessianEnd hα).embed 2 u) (ρ, 0) =
      (solvableOperator_extendedHessianEnd hα).embed 2
        (formField e (P.gradient ρ (α + (toPair u).2))
          (P.isConnection_gradient ρ (isConnection_add_snd_toPair hα u)))
  /-- The map. -/
  map : P.Element × (Completion (PairFields e) × VelocityPaths e) →
    VelocityPaths e × Completion (PairFields e)
  /-- It is smooth. -/
  contDiff_map : ContDiff ℝ ∞ map
  /-- Its row of paths. -/
  map_fst : ∀ q x z t, (map (q, (x, z))).1 t =
    z t + velocityShift hα r σ t (green z t) -
      fderiv ℝ field (q, x + primitive (green z) t) (0, green z t) -
      gauge (x + primitive (green z) t) (green z t)
  /-- Its row of the early end, read one order lower. -/
  map_snd : ∀ q x z, (map (q, (x, z))).2 =
    x + (solvableOperator_extendedHessianEnd hα).inclusion
      ((((solvableOperator_extendedHessianEnd (e := e) hα).shiftConst + 2 * r) • x -
        (2 * r) • formMap hα x) + field (q, x))
  /-- The derivative of the row of paths. -/
  fderiv_map_fst : ∀ q x z dq dx dz t,
    (fderiv ℝ map (q, (x, z)) (dq, (dx, dz))).1 t =
      dz t + velocityShift hα r σ t (green dz t) -
        (fderiv ℝ (fderiv ℝ field) (q, x + primitive (green z) t)
            (dq, dx + primitive (green dz) t) (0, green z t) +
          fderiv ℝ field (q, x + primitive (green z) t) (0, green dz t)) -
        (gauge (dx + primitive (green dz) t) (green z t) +
          gauge (x + primitive (green z) t) (green dz t))
  /-- The derivative of the row of the early end. -/
  fderiv_map_snd : ∀ q x z dq dx dz,
    (fderiv ℝ map (q, (x, z)) (dq, (dx, dz))).2 =
      dx + (solvableOperator_extendedHessianEnd hα).inclusion
        ((((solvableOperator_extendedHessianEnd (e := e) hα).shiftConst + 2 * r) • dx -
          (2 * r) • formMap hα dx) + fderiv ℝ field (q, x) (dq, dx))

variable (P : PerturbationFamily e) {α : Form M} (hα : IsConnection α)

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The term of the flow equation is that of the trivial perturbation and the gradient. -/
theorem fieldTerm_add_gradient (q : P.Element) (u : PairFields e) :
    fieldTerm P 0 hα u + formField e (P.gradient q (α + (toPair u).2))
        (P.isConnection_gradient q (isConnection_add_snd_toPair hα u)) = fieldTerm P q hα u := by
  refine toPair_injective ?_
  simp only [fieldTerm, map_add, toPair_formField]
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add]
  rw [show P.gradient 0 (α + (toPair u).2) = 0 from
    funext fun a => funext fun y => (tsum_congr fun i => zero_smul ℝ _).trans tsum_zero]
  abel

omit [T2Space M] [ConnectedSpace M] in
/-- The Hessian is that of the trivial perturbation and the derivative of the gradient. -/
theorem hessianEnd_add_gradient (q : P.Element) {b : Form M} (hb : IsConnection b)
    (v : PairFields e) :
    hessianEnd P 0 (hα.add hb) v - extendedHessianEnd hα v +
      (formField e (P.gradient 0 (α + (toPair (formField e b hb)).2))
          (P.isConnection_gradient 0 (isConnection_add_snd_toPair hα _)) +
        gradientDerivEnd P q (isConnection_add_snd_toPair hα (formField e b hb)) v) =
      hessianEnd P q (hα.add hb) v - extendedHessianEnd hα v := by
  have h2 : α + (toPair (formField e b hb)).2 = α + b := by rw [toPair_formField]
  have h0 : gradientDerivEnd P (0 : P.Element) (hα.add hb) v = 0 := by
    have h1 := hessianEnd_sub_element P 0 0 (hα.add hb) v
    rwa [sub_self, sub_self, eq_comm] at h1
  rw [formField_gradient_zero, zero_add,
    (hessianEnd_apply_congr P q (hα.add hb) (isConnection_add_snd_toPair hα _) h2 v).2,
    hessianEnd, hessianEnd, LinearMap.add_apply, LinearMap.add_apply, h0]
  abel

/-- The field of the equation: smooth, with its values and its derivatives on fields. -/
theorem exists_velocityField :
    ∃ (N : P.Element × Completion (PairFields e) → Completion (PairFields e))
      (Λ : Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ContDiff ℝ ∞ N ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k N x‖ ≤ C) ∧
      (∀ q u, N (q, (solvableOperator_extendedHessianEnd hα).embed 2 u) =
        (solvableOperator_extendedHessianEnd hα).embed 2 (fieldTerm P q hα u)) ∧
      (∀ u v, Λ ((solvableOperator_extendedHessianEnd hα).embed 2 u)
          ((solvableOperator_extendedHessianEnd hα).embed 2 v) =
        (solvableOperator_extendedHessianEnd hα).embed 2
          (bracketMap u v - formPart (bracketMap u v))) ∧
      (∀ q (b : Form M) (hb : IsConnection b) v,
        fderiv ℝ N (q, (solvableOperator_extendedHessianEnd hα).embed 2 (formField e b hb))
            (0, (solvableOperator_extendedHessianEnd hα).embed 2 v) +
          Λ ((solvableOperator_extendedHessianEnd hα).embed 2 (formField e b hb))
            ((solvableOperator_extendedHessianEnd hα).embed 2 v) =
        (solvableOperator_extendedHessianEnd hα).embed 2
          (hessianEnd P q (hα.add hb) v - extendedHessianEnd hα v)) ∧
      ∀ q ρ u, fderiv ℝ N (q, (solvableOperator_extendedHessianEnd hα).embed 2 u) (ρ, 0) =
        (solvableOperator_extendedHessianEnd hα).embed 2
          (formField e (P.gradient ρ (α + (toPair u).2))
            (P.isConnection_gradient ρ (isConnection_add_snd_toPair hα u))) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  obtain ⟨Φ, Λ, hΦc, hΦb, hΦ, hΛ, hΦd⟩ := exists_fieldMap P 0 hα (n := 2) le_rfl
  obtain ⟨Γ, hΓc, hΓb, hΓ0, hΓd⟩ := exists_contDiff_gradientMap P hα (n := 2) le_rfl
  obtain ⟨hNc, hNb, hd, hdp⟩ := contDiff_pointSum hΦc hΓc hΦb hΓb
  refine ⟨_, Λ, hNc, hNb, fun q u => ?_, hΛ, fun q b hb v => ?_, fun q ρ u => ?_⟩
  · rw [hΦ, hΓ0, ← map_add, fieldTerm_add_gradient]
  · refine ((congrArg₂ (· + ·) (hd q (hT.embed 2 (formField e b hb)) (0, hT.embed 2 v)) rfl).trans
      (add_right_comm _ _ _)).trans ?_
    refine (congrArg₂ (· + ·) (hΦd b hb v) (hΓd q 0 (formField e b hb) v)).trans ?_
    exact (map_add (hT.embed 2) _ _).symm.trans
      (congrArg (hT.embed 2) (hessianEnd_add_gradient P hα q hb v))
  · exact (hdp q (hT.embed 2 u) ρ).trans (eq_of_linear_zero (hT.embed 2)
      (gradientDerivEnd P q (isConnection_add_snd_toPair hα u)) (hΓd q ρ u 0))

/-- **The model exists** for every positive weight. -/
theorem exists_velocityModel {r : ℝ} (hr : 0 < r) : Nonempty (VelocityModel P hα r) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  have : CompleteSpace P.Element := P.completeSpace_element
  obtain ⟨σ, G, hG⟩ := exists_isEndOperator_shift hT
  obtain ⟨J, hJ, hJd, hJb, hJt⟩ := exists_weightedPrimitive
    (H := Completion (PairFields e)) (w := fun s => Real.exp (-weightLog r s))
    (continuous_iff_continuousAt.2 fun t => ((hasDerivAt_weightLog r t).neg.exp).continuousAt)
    (integrable_exp_neg_weightLog hr)
  obtain ⟨N, Λ, hNc, hNb, hN, hΛ, hNd, hNp⟩ := exists_velocityField P hα
  obtain ⟨F, hFc, hF1, hF2, hF1d, hF2d⟩ := exists_velocityEquation hNc hNb Λ hT.inclusion
    ((hT.shiftConst + 2 * r) • ContinuousLinearMap.id ℝ _ - (2 * r) • formMap hα)
    (velocityShift hα r σ) J G
  exact ⟨⟨σ, G, hG, J, hJ, hJd, hJb, hJt, N, hNc, hNb, hN, Λ, hΛ, hNd, hNp, F, hFc, hF1, hF2,
    hF1d, hF2d⟩⟩

namespace VelocityModel

variable {P hα} {r : ℝ} (m : VelocityModel P hα r)

omit [ConnectedSpace M] in
/-- The field consists of forms. -/
theorem formMap_field (p : P.Element × Completion (PairFields e)) :
    formMap hα (m.field p) = m.field p := by
  obtain ⟨q, x⟩ := p
  have hd : DenseRange ((solvableOperator_extendedHessianEnd (e := e) hα).embed 2) :=
    (solvableOperator_extendedHessianEnd hα).denseRange_embed 2
  have hc : Continuous fun y => m.field (q, y) :=
    m.contDiff_field.continuous.comp (continuous_const.prodMk continuous_id)
  refine congrFun (hd.equalizer ((formMap hα).continuous.comp hc) hc (funext fun u => ?_)) x
  show formMap hα (m.field (q, _)) = m.field (q, _)
  rw [m.field_embed, formMap_embed]
  refine congrArg _ (toPair_injective ?_)
  rw [toPair_formPart, fieldTerm, map_add, toPair_bracketMap_formPart, toPair_formField]
  simp

omit [ConnectedSpace M] in
/-- The derivative of the field consists of forms. -/
theorem formMap_fderiv_field (p v : P.Element × Completion (PairFields e)) :
    formMap hα (fderiv ℝ m.field p v) = fderiv ℝ m.field p v := by
  have h := ((formMap hα).hasFDerivAt (x := m.field p)).comp p
    (m.contDiff_field.differentiable (by simp) p).hasFDerivAt
  rw [show (formMap hα ∘ m.field) = m.field from funext m.formMap_field] at h
  exact (congrArg (fun L : _ →L[ℝ] _ => L v) h.fderiv).symm

omit [ConnectedSpace M] in
/-- The brackets of the moving gauge fixing consist of functions. -/
theorem formMap_gauge (x y : Completion (PairFields e)) : formMap hα (m.gauge x y) = 0 := by
  have hd : DenseRange ((solvableOperator_extendedHessianEnd (e := e) hα).embed 2) :=
    (solvableOperator_extendedHessianEnd hα).denseRange_embed 2
  induction x using hd.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_const
  | ih u =>
    induction y using hd.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_const
    | ih v =>
      rw [m.gauge_embed, formMap_embed,
        ← map_zero ((solvableOperator_extendedHessianEnd hα).embed 2)]
      refine congrArg _ (toPair_injective ?_)
      simp [toPair_formPart]

end VelocityModel

end FarTopology.InstantonClosed

end
