/-
Bump targets and function rows fill the target of the moving model map.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingOrderFredholm
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityReading
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityRangeReduction
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingRangeDense

/-!
# Bump targets and function rows fill the target of the moving model map

On the rays where the frames rest, the row of paths at a reading is an equation with a constant
principal part whose term of order zero has a limit.  Where the equations of the limits are
solvable its range and the paths which vanish at both ends give all bounded paths.  As the row of
the early end is onto, a closed subspace with the range of the derivative, every row of functions
and every product of a bump of the time with a field of forms is everything.

## Main results

* `FarTopology.InstantonClosed.MovingVelocityModel.eq_top_of_targets`: the reduction.
* `FarTopology.InstantonClosed.exists_gain`: the primitive of a solution one order higher.
* `FarTopology.InstantonClosed.exists_rowTerms`, `FarTopology.InstantonClosed.tendsto_pointTerm`:
  the terms of the row of paths, that of the point vanishing at the ends.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}
  {Bp Bm : H →L[ℝ] H} {Ap Am : S →ₗ[ℝ] H} {a : ℝ}

/-- A closed subspace with the range of a triangular operator, whose part in the second unknown
is an equation with a term vanishing at both ends, has every path in the first factor if it has
the vanishing ones. -/
theorem comap_inl_eq_top_of_ends {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Submodule ℝ ((ℝ →ᵇ H) × X)} (hvan : vanishingPaths H ≤ W.comap (LinearMap.inl ℝ _ X))
    (hrow : ∀ g ∈ pathRightHandSides i A B,
      ∃ k ∈ vanishingPaths H, (g + k, (0 : X)) ∈ W)
    (hsup : ∀ f, ∃ g ∈ pathRightHandSides i A B, f - g ∈ vanishingPaths H) :
    W.comap (LinearMap.inl ℝ (ℝ →ᵇ H) X) = ⊤ :=
  eq_top_iff.2 fun f _ => by
    obtain ⟨g, hg, hfg⟩ := hsup f
    obtain ⟨k, hk, hgk⟩ := hrow g hg
    have h : (f - g - k, (0 : X)) ∈ W := hvan ((vanishingPaths H).sub_mem hfg hk)
    show (f, (0 : X)) ∈ W
    convert W.add_mem h hgk using 1
    exact Prod.ext (by simp) (by simp)

/-- A derivative with bounded second derivative moves at most linearly. -/
theorem norm_fderiv_sub_le {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ξ : ℝ × Z → Y} (hΞ : IsTimeMap Ξ) (ρ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ →
      ‖fderiv ℝ Ξ (t, z) - fderiv ℝ Ξ (t, z')‖ ≤ C * ‖z - z'‖ := by
  obtain ⟨C, hC⟩ := hΞ.fderiv.bound 1 ρ
  refine ⟨max C 0, le_max_right _ _, fun t z z' hz hz' => ?_⟩
  have h : ∀ y ∈ (Metric.closedBall (0 : Z) ρ),
      HasFDerivWithinAt (fun y => fderiv ℝ Ξ (t, y))
        ((fderiv ℝ (fderiv ℝ Ξ) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ Z))
        (Metric.closedBall (0 : Z) ρ) y := fun y _ =>
    ((hΞ.fderiv.contDiff.differentiable (by simp) (t, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right t y)).hasFDerivWithinAt
  refine (convex_closedBall (0 : Z) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le h
    (fun y hy => ?_) (mem_closedBall_zero_iff.2 hz') (mem_closedBall_zero_iff.2 hz)
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Z))).trans ?_
  rw [← norm_iteratedFDeriv_one]
  exact (hC (t, y) (mem_closedBall_zero_iff.1 hy)).trans (le_max_left _ _)

/-- The weight `exp (-weightLog r)` as a bounded path, with its logarithmic derivative. -/
theorem exists_expWeight {r : ℝ} (hr : 0 < r) : ∃ w μ : ℝ →ᵇ ℝ,
    (∀ t, w t = Real.exp (-weightLog r t)) ∧ (∀ t, 0 < w t) ∧ MeasureTheory.Integrable w ∧
      (∀ t, HasDerivAt w (w t * μ t) t) ∧ Tendsto w (cocompact ℝ) (𝓝 0) := by
  have hd := fun t => (hasDerivAt_weightLog r t).fun_neg.exp
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => Real.exp (-weightLog r t))
      (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt) (Real.exp (-weightLog r 0))
      fun t => ?_,
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => -(r * Real.tanh t))
      (continuous_const.mul (isBddSmooth_tanh 0).continuous).neg r fun t => ?_,
    fun t => rfl, fun t => Real.exp_pos _, integrable_exp_neg_weightLog hr, fun t => hd t, ?_⟩
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff,
      weightLog, weightLog, Real.cosh_zero, Real.log_one, mul_zero]
    exact mul_nonneg hr.le (Real.log_nonneg (Real.one_le_cosh t))
  · rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le
      (abs_le.2 ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩)
  · rw [cocompact_eq_atBot_atTop]
    refine Tendsto.sup (tendsto_exp_neg_weightLog_atBot hr) ?_
    have := (tendsto_exp_neg_weightLog_atBot hr).comp tendsto_neg_atTop_atBot
    simpa [Function.comp_def, weightLog, Real.cosh_neg] using this

/-- The range of a row on pairs: a right hand side, up to the term of the point, is a value. -/
theorem exists_rightHandSide_mem_range {X' Z P' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] {D : Z →L[ℝ] (ℝ →ᵇ H) × X'}
    {N K : ℝ →ᵇ (H →L[ℝ] H)} (hKp : Tendsto (⇑K) atTop (𝓝 0)) (hKm : Tendsto (⇑K) atBot (𝓝 0))
    (rhs vel pri : P' → ℝ →ᵇ H) (ι : P' → Z)
    (h₁ : ∀ p, (D (ι p)).1 = rhs p + mulOp N (vel p) + mulOp K (pri p))
    (h₂ : ∀ p, (D (ι p)).2 = 0)
    (hgain : ∀ f v : ℝ →ᵇ H, IsWeakPath i A ⇑(0 : ℝ →ᵇ (H →L[ℝ] H)) f v →
      ∃ p, rhs p = f ∧ vel p = v)
    {W : Submodule ℝ ((ℝ →ᵇ H) × X')} (hrange : D.range ≤ W) (g : ℝ →ᵇ H)
    (hg : g ∈ pathRightHandSides i A N) :
    ∃ k ∈ vanishingPaths H, (g + k, (0 : X')) ∈ W := by
  obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 hg
  obtain ⟨p, hp₁, hp₂⟩ := hgain (g - mulOp N v) v fun φ t => (hv φ t).congr_deriv (by
    simp [inner_sub_left]
    ring)
  refine ⟨mulOp K (pri p), mulOp_mem_vanishingPaths hKp hKm _,
    hrange ⟨ι p, Prod.ext ?_ (h₂ p)⟩⟩
  refine (h₁ p).trans ?_
  rw [hp₁, hp₂, sub_add_cancel]

/-- **The abstract reduction**: moving rays with end operators, a row on pairs with the gain and
the vanishing paths. -/
theorem eq_top_of_row {X' Z P' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] {D : Z →L[ℝ] (ℝ →ᵇ H) × X'}
    {N K : ℝ →ᵇ (H →L[ℝ] H)} (hp : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeak i Ap (fun _ => Bp) f v)
    (hm : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeak i Am (fun _ => Bm) f v)
    (hAp : ∀ t, a ≤ t → A t = Ap) (hAm : ∀ t, t ≤ -a → A t = Am)
    (hBp : Tendsto (⇑N) atTop (𝓝 Bp)) (hBm : Tendsto (⇑N) atBot (𝓝 Bm))
    (hK : Tendsto (⇑K) atTop (𝓝 0) ∧ Tendsto (⇑K) atBot (𝓝 0))
    (rhs vel pri : P' → ℝ →ᵇ H) (ι : P' → Z)
    (h₁ : ∀ p, (D (ι p)).1 = rhs p + mulOp N (vel p) + mulOp K (pri p))
    (h₂ : ∀ p, (D (ι p)).2 = 0)
    (hgain : ∀ f v : ℝ →ᵇ H, IsWeakPath i A ⇑(0 : ℝ →ᵇ (H →L[ℝ] H)) f v →
      ∃ p, rhs p = f ∧ vel p = v)
    (hsurj : ∀ y, ∃ z, (D z).2 = y) {W : Submodule ℝ ((ℝ →ᵇ H) × X')} (hrange : D.range ≤ W)
    (hvan : vanishingPaths H ≤ W.comap (LinearMap.inl ℝ _ X')) : W = ⊤ :=
  eq_top_of_triangular hsurj hrange (comap_inl_eq_top_of_ends hvan
    (exists_rightHandSide_mem_range hK.1 hK.2 rhs vel pri ι h₁ h₂ hgain hrange)
    fun f => (Cylinder.exists_pathRightHandSide_sub_tendsto_zero hp hm hAp hAm hBp hBm f).imp
      fun _ hg => ⟨hg.1, hg.2.1, hg.2.2⟩)

/-- The derivatives along a bounded path, in one direction of the position. -/
theorem exists_derivPath {Z Y V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ξ : ℝ × Z → Y} (hΞ : IsTimeMap Ξ) {z : ℝ → Z} (hz : Continuous z) {ρ : ℝ}
    (hρ : ∀ t, ‖z t‖ ≤ ρ) (L : V →L[ℝ] ℝ × Z) :
    ∃ N : ℝ →ᵇ (V →L[ℝ] Y), ∀ t v, N t v = -fderiv ℝ Ξ (t, z t) (L v) := by
  obtain ⟨C, hC⟩ := hΞ.bound 1 ρ
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => -(fderiv ℝ Ξ (t, z t)).comp L) ?_ (max C 0 * ‖L‖) fun t => ?_, fun t v => rfl⟩
  · exact (((hΞ.contDiff.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk hz)).clm_comp continuous_const).neg
  · rw [norm_neg]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← norm_iteratedFDeriv_one]
    exact (hC (t, z t) (hρ t)).trans (le_max_left _ _)

variable {Q U Y : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ξ : ℝ × (Q × (U × U)) → Y}

omit [NormedSpace ℝ Q] [NormedSpace ℝ U] in
/-- A parameter with two bounded paths is bounded. -/
theorem exists_norm_point_le (q : Q) (u v : ℝ →ᵇ U) : ∃ ρ, ∀ t, ‖(q, (u t, v t))‖ ≤ ρ :=
  ⟨max ‖q‖ (max ‖u‖ ‖v‖), fun t =>
    max_le_max le_rfl (max_le_max (u.norm_coe_le_norm t) (v.norm_coe_le_norm t))⟩

/-- **The terms of a row** along a point and a velocity: of the velocity and of the point. -/
theorem exists_rowTerms (hΞ : IsTimeMap Ξ) (q : Q) (u v : ℝ →ᵇ U) :
    ∃ N K : ℝ →ᵇ (U →L[ℝ] Y), (∀ t x, N t x = -fderiv ℝ Ξ (t, (q, (u t, v t))) (0, (0, (0, x)))) ∧
      ∀ t x, K t x = -fderiv ℝ Ξ (t, (q, (u t, v t))) (0, (0, (x, 0))) := by
  obtain ⟨ρ, hρ⟩ := exists_norm_point_le q u v
  have hz : Continuous fun t => (q, (u t, v t)) :=
    continuous_const.prodMk (u.continuous.prodMk v.continuous)
  obtain ⟨N, hN⟩ := exists_derivPath hΞ hz hρ ((ContinuousLinearMap.inr ℝ ℝ (Q × (U × U))).comp
    ((ContinuousLinearMap.inr ℝ Q (U × U)).comp (ContinuousLinearMap.inr ℝ U U)))
  obtain ⟨K, hK⟩ := exists_derivPath hΞ hz hρ ((ContinuousLinearMap.inr ℝ ℝ (Q × (U × U))).comp
    ((ContinuousLinearMap.inr ℝ Q (U × U)).comp (ContinuousLinearMap.inl ℝ U U)))
  exact ⟨N, K, hN, hK⟩

/-- The derivative in the position at a time splits in the point and the velocity. -/
theorem fderiv_position (hΞ : IsTimeMap Ξ) (t : ℝ) (z : Q × (U × U)) (a b : U) :
    fderiv ℝ (fun z => Ξ (t, z)) z (0, (a, b)) =
      fderiv ℝ Ξ (t, z) (0, (0, (0, b))) + fderiv ℝ Ξ (t, z) (0, (0, (a, 0))) := by
  rw [show fderiv ℝ (fun z => Ξ (t, z)) z = _ from
    ((hΞ.contDiff.differentiable (by simp) (t, z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right t z)).fderiv, ← map_add]
  simp

/-- **The term of the point vanishes at the ends** where the velocity does and the row without
velocity does. -/
theorem tendsto_pointTerm (hΞ : IsTimeMap Ξ) (q : Q) (u v : ℝ →ᵇ U) {l : Filter ℝ}
    (hl : ∀ᶠ t in l, ∀ x : U, Ξ (t, (q, (x, 0))) = 0) (hv : Tendsto (⇑v) l (𝓝 0))
    {K : ℝ →ᵇ (U →L[ℝ] Y)}
    (hK : ∀ t x, K t x = -fderiv ℝ Ξ (t, (q, (u t, v t))) (0, (0, (x, 0)))) :
    Tendsto (⇑K) l (𝓝 0) := by
  obtain ⟨ρ, hρ⟩ := exists_norm_point_le q u v
  obtain ⟨C, hC0, hC⟩ := norm_fderiv_sub_le hΞ ρ
  refine squeeze_zero_norm' ?_ (show Tendsto (fun t => C * ‖v t‖) l (𝓝 0) by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hv).const_mul C)
  filter_upwards [hl] with t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg _)) fun x => ?_
  have hd : fderiv ℝ Ξ (t, (q, (u t, (0 : U)))) (0, (0, (x, 0))) = 0 := by
    have h1 := (hΞ.contDiff.differentiable (by simp) (t, (q, (u t, (0 : U))))).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (f := fun s : ℝ => (t, (q, (u t + s • x, (0 : U)))))
      ((hasDerivAt_const 0 t).prodMk ((hasDerivAt_const 0 q).prodMk
        ((((hasDerivAt_id 0).smul_const x).const_add _).prodMk (hasDerivAt_const 0 _)))) (by simp)
    simp only [one_smul] at h1
    exact h1.unique ((hasDerivAt_const 0 (0 : Y)).congr_of_eventuallyEq
      (.of_forall fun s => ht _))
  rw [hK, norm_neg, ← sub_zero (fderiv ℝ Ξ (t, (q, (u t, v t))) _), ← hd, ← sub_apply]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (hC t _ _ (hρ t) ?_) _).trans ?_
  · exact (max_le_max le_rfl (max_le_max le_rfl (norm_zero.trans_le (norm_nonneg _)))).trans
      (hρ t)
  · refine mul_le_mul (le_of_eq ?_) ?_ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
    · simp [Prod.norm_def]
    · simp [Prod.norm_def]

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- Bumps of forms and all rows of functions give the vanishing paths. -/
theorem vanishingPaths_le_of_formTargets
    {W : Submodule ℝ (FieldPaths e × Completion (PairFields e))}
    (hW : IsClosed (W : Set (FieldPaths e × Completion (PairFields e))))
    (hfun : ∀ f : FieldPaths e, (∀ t, orderForms e (le_refl 2) (f t) = 0) → (f, 0) ∈ W)
    (htargets : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ u : PairFields e,
      formPart u = u → ∃ f : FieldPaths e, (∀ t, f t = χ t • (trivialScale e).embed 2 u) ∧
        (f, (0 : Completion (PairFields e))) ∈ W) :
    vanishingPaths (Completion (PairFields e)) ≤
      W.comap (LinearMap.inl ℝ (FieldPaths e) (Completion (PairFields e))) := by
  refine vanishingPaths_le_of_forall_smul_mem ((trivialScale e).denseRange_embed 2)
    (hW.preimage (continuous_id.prodMk continuous_const)) fun χ hχ hs v hv => ?_
  obtain ⟨u, rfl⟩ := hv
  have hpp : formPart (formPart u) = formPart u :=
    toPair_injective <| by rw [toPair_formPart, toPair_formPart]
  obtain ⟨f, hf, hfW⟩ := htargets χ hχ hs (formPart u) hpp
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hχ.continuous
  set g : FieldPaths e := mulOp (scalePath χ hχ.continuous (C := C) hC
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ _)))
    (BoundedContinuousFunction.const ℝ ((trivialScale e).embed 2 (u - formPart u)))
  have hg : ∀ t, g t = χ t • (trivialScale e).embed 2 (u - formPart u) := fun t => by simp [g]
  refine ⟨f + g, ?_, fun t => ?_⟩
  · have h0 := W.add_mem hfW (hfun g fun t => by
      rw [hg, map_smul, orderForms_embed, map_sub, hpp, sub_self, map_zero,
        smul_zero])
    show (f + g, (0 : Completion (PairFields e))) ∈ W
    simpa using h0
  · rw [BoundedContinuousFunction.coe_add, Pi.add_apply, hf, hg, ← smul_add, ← map_add,
      add_sub_cancel]

/-- An unknown from a pair and its primitive one order higher. -/
theorem exists_velocityPairs_of_gain {F : ℝ → OrientedFrame o}
    {J : FieldPaths e →L[ℝ] FieldPaths e} {f v : FieldPaths e}
    (hη : ∃ η : FieldPaths e, ∀ t, (trivialScale e).inclusion (η t) = J v t)
    (h : IsWeakPath toCompletion (movingOrderHessian e F 2)
      ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) f v) :
    ∃ p : velocityPairs e F J, pairRhs e F J p = f ∧ pairVelocity e F J p = v :=
  hη.elim fun η hη => ⟨⟨((f, v), η), ⟨h, trivial⟩,
    LinearMap.mem_ker.2 (sub_eq_zero.2 (BoundedContinuousFunction.ext hη))⟩, rfl, rfl⟩

/-- The primitive of a solution of the principal part one order higher. -/
theorem exists_gain {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R) {r : ℝ} (hr : 0 < r)
    {J : FieldPaths e →L[ℝ] FieldPaths e}
    (hJ : ∀ f t, J f t = ∫ s in Iic t, Real.exp (-weightLog r s) • f s) {f v : FieldPaths e}
    (h : IsWeakPath toCompletion (movingOrderHessian e F 2)
      ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) f v) :
    ∃ η : FieldPaths e, ∀ t, (trivialScale e).inclusion (η t) = J v t := by
  have hFc : ∀ t, F t = F (max (-R) (min R t)) := fun t => by
    rcases le_total R t with ht | ht
    · rw [min_eq_left ht, max_eq_right (by linarith), hr' t ht]
    · rcases le_total t (-R) with ht' | ht'
      · rw [min_eq_right ht, max_eq_left ht', hl t ht']
      · rw [min_eq_right ht, max_eq_right ht']
  obtain ⟨c, μ, hc, hc0, hci, hμ, hcl⟩ := exists_expWeight hr
  obtain ⟨η, hη⟩ := exists_orderPrimitive_moving F hF hR hFc hc0 hci hμ hcl
    (J := J) (fun g t => by simp only [hJ, hc]) 1
  exact ⟨η ⟨(f, v), h⟩, hη ⟨(f, v), h⟩⟩

variable [ConnectedSpace M] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : ℝ → OrientedFrame o} {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

namespace MovingVelocityModel

variable (m : MovingVelocityModel e F hF G hG hα r R)

omit [ConnectedSpace M] in
/-- Far out the terms without velocity vanish. -/
theorem forcing_zero_velocity {t : ℝ} (ht : R + 2 ≤ |t|) (q : X) (u : Completion (PairFields e)) :
    movingForcing e F r R m.field m.gauge m.drift m.highDrift (t, (q, (u, 0))) = 0 := by
  have hc : cutWeight r R t = 0 := by
    rcases le_abs.1 ht with h | h
    · rw [cutWeight, Real.smoothTransition.zero_of_nonpos (x := R + 2 - t) (by linarith),
        mul_zero, mul_zero]
    · rw [cutWeight, Real.smoothTransition.zero_of_nonpos (x := t + R + 2) (by linarith),
        zero_mul, mul_zero]
  have h0 : ((0 : ℝ), ((0 : X), (0 : Completion (PairFields e)))) = 0 := rfl
  simp [movingForcing, hc, h0]

omit [ConnectedSpace M] in
/-- The derivative of the row of paths in the velocity. -/
theorem fderiv_map_fst_zero (q : X) (w : Completion (PairFields e) × velocityPairs e F m.primitive)
    (dp : velocityPairs e F m.primitive)
    {N K : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t v, N t v = -fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift)
      (t, (q, ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t,
        pairVelocity e F m.primitive w.2 t))) (0, (0, (0, v))))
    (hK : ∀ t v, K t v = -fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift)
      (t, (q, ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t,
        pairVelocity e F m.primitive w.2 t))) (0, (0, (v, 0)))) :
    (fderiv ℝ m.map (q, w) (0, (0, dp))).1 = pairRhs e F m.primitive dp +
      mulOp N (pairVelocity e F m.primitive dp) + mulOp K (pairPrimitive e F m.primitive dp) :=
  BoundedContinuousFunction.ext fun t => ((m.fderiv_map_fst q w.1 w.2 0 0 dp t).trans
    (congrArg (pairRhs e F m.primitive dp t - ·)
      ((fderiv_position m.isTimeMap_forcing t _ _ _).trans
        (congrArg₂ (· + ·) (neg_eq_iff_eq_neg.1 (hN t _).symm)
          (neg_eq_iff_eq_neg.1 (hK t _).symm))))).trans (by simp; abel)

omit [ConnectedSpace M] in
/-- **The gain**: a weak pair of the principal part is part of an unknown. -/
theorem exists_velocityPairs_of_isWeakPath (hR : 0 ≤ R)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R) (hr : 0 < r) {f v : FieldPaths e}
    (h : IsWeakPath toCompletion (movingOrderHessian e F 2)
      ⇑(0 : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) f v) :
    ∃ p : velocityPairs e F m.primitive,
      pairRhs e F m.primitive p = f ∧ pairVelocity e F m.primitive p = v :=
  exists_velocityPairs_of_gain (exists_gain hF hR hl hr' hr m.primitive_apply h) h

omit [ConnectedSpace M] in
/-- The early row does not see the velocity. -/
theorem fderiv_map_snd_zero (q : X) (w : Completion (PairFields e) × velocityPairs e F m.primitive)
    (dp : velocityPairs e F m.primitive) : (fderiv ℝ m.map (q, w) (0, (0, dp))).2 = 0 :=
  (m.fderiv_map_snd q w.1 w.2 0 0 dp).trans
    (((m.fderiv_map_snd q w.1 w.2 0 0 0).symm).trans (by simp [Prod.mk_zero_zero]))

omit [ConnectedSpace M] in
/-- **The reduction to form bumps and function rows.**  Where the velocity vanishes at both ends,
the term of the velocity has limits with end operators and the row of the early end is onto, a
closed subspace with the range of the derivative, every row of functions and every product of a
bump with a field of forms is everything. -/
theorem eq_top_of_targets (hR : 0 ≤ R) (hl : ∀ t, t ≤ -R → F t = F (-R))
    (hr' : ∀ t, R ≤ t → F t = F R) (hr : 0 < r)
    (q : X) (w : Completion (PairFields e) × velocityPairs e F m.primitive)
    (hvp : Tendsto (pairVelocity e F m.primitive w.2) atTop (𝓝 0))
    (hvm : Tendsto (pairVelocity e F m.primitive w.2) atBot (𝓝 0))
    {N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t v, N t v = -fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift)
      (t, (q, ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t,
        pairVelocity e F m.primitive w.2 t))) (0, (0, (0, v))))
    {Np Nm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hNp : Tendsto (⇑N) atTop (𝓝 Np)) (hNm : Tendsto (⇑N) atBot (𝓝 Nm))
    (hGp : ∀ f : FieldPaths e, ∃ v : FieldPaths e,
      IsWeak toCompletion (movingOrderHessian e F 2 R) (fun _ => Np) f v)
    (hGm : ∀ f : FieldPaths e, ∃ v : FieldPaths e,
      IsWeak toCompletion (movingOrderHessian e F 2 (-R)) (fun _ => Nm) f v)
    (hsurj : ∀ y, ∃ dx, (fderiv ℝ m.map (q, w) (0, (dx, 0))).2 = y)
    {W : Submodule ℝ (FieldPaths e × Completion (PairFields e))}
    (hW : IsClosed (W : Set (FieldPaths e × Completion (PairFields e))))
    (hrange : ((fderiv ℝ m.map (q, w)).comp (ContinuousLinearMap.inr ℝ X
      (Completion (PairFields e) × velocityPairs e F m.primitive))).range ≤ W)
    (hfun : ∀ f : FieldPaths e, (∀ t, orderForms e (le_refl 2) (f t) = 0) → (f, 0) ∈ W)
    (htargets : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ u : PairFields e,
      formPart u = u → ∃ f : FieldPaths e, (∀ t, f t = χ t • (trivialScale e).embed 2 u) ∧
        (f, (0 : Completion (PairFields e))) ∈ W) : W = ⊤ := by
  obtain ⟨N', K, hN', hK⟩ := exists_rowTerms m.isTimeMap_forcing q
    (BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2)
    (pairVelocity e F m.primitive w.2)
  have hev : ∀ᶠ t : ℝ in atTop ⊔ atBot, ∀ x : Completion (PairFields e),
      movingForcing e F r R m.field m.gauge m.drift m.highDrift (t, (q, (x, 0))) = 0 :=
    eventually_sup.2 ⟨(eventually_ge_atTop (R + 2)).mono fun t ht x =>
        m.forcing_zero_velocity (ht.trans (le_abs_self t)) q x,
      (eventually_le_atBot (-(R + 2))).mono fun t ht x =>
        m.forcing_zero_velocity (by linarith [neg_le_abs t]) q x⟩
  have hK0 := tendsto_sup.1 (tendsto_pointTerm m.isTimeMap_forcing q _ _ hev
    (tendsto_sup.2 ⟨hvp, hvm⟩) hK)
  exact eq_top_of_row (a := R)
    (D := (fderiv ℝ m.map (q, w)).comp (ContinuousLinearMap.inr ℝ X
      (Completion (PairFields e) × velocityPairs e F m.primitive)))
    hGp hGm (fun t ht => by rw [movingOrderHessian, movingOrderHessian, hr' t ht])
    (fun t ht => by rw [movingOrderHessian, movingOrderHessian, hl t ht])
    hNp hNm hK0 (pairRhs e F m.primitive) (pairVelocity e F m.primitive)
    (pairPrimitive e F m.primitive) (fun p => ((0 : Completion (PairFields e)), p))
    (fun p => m.fderiv_map_fst_zero q w p hN hK) (m.fderiv_map_snd_zero q w)
    (fun _ _ => m.exists_velocityPairs_of_isWeakPath hR hl hr' hr)
    (fun y => (hsurj y).elim fun dx hdx => ⟨(dx, 0), hdx⟩) hrange
    (vanishingPaths_le_of_formTargets hW hfun htargets)

end MovingVelocityModel

end FarTopology.InstantonClosed

end
