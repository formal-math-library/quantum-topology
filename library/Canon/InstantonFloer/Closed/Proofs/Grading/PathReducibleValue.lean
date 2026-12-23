/-
The value of a solution of moving coefficients between any critical points.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.RateDamping
import Canon.InstantonFloer.Closed.Proofs.Grading.PathValue
import Canon.InstantonFloer.Closed.Proofs.Grading.ReducibleValue

/-!
# The value along moving frames and coefficients at reducible ends

Let frames that are `e` outside an interval of times and two moving perturbations that are `π` and
zero there, in particular coefficients of one family that are those of `π` there, have a
transversely cut out solution between non-degenerate critical points of `π`, which may be
reducible.  With a negative damping of the functions, which grows at most at its rate along the
frames, the linearised equation is onto all bounded paths.  Its index is the difference of the
flows to the ends, so the value of the solution is not negative.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_pathRateDamping`: the damping along frames that
  rest early and late.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.damped`: damping a moving equation.
* `FarTopology.InstantonClosed.le_pathValue_of_damped`,
  `FarTopology.InstantonClosed.add_three_le_pathValue_of_damped`: damped indices bound the value.
* `FarTopology.InstantonClosed.twoGradient_value_nonneg_of_critical`: the value is not negative.
* `FarTopology.InstantonClosed.pathValue_nonneg_of_critical`: for coefficients of one family.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {F : ℝ → OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- **A damping of one sign along frames that rest early and late**: it is as small as one likes,
constant early and late and grows at most at the rate of itself times the trace of the velocity of
the frames. -/
theorem Cylinder.exists_pathRateDamping
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℝ → ℝ) (dm dp R : ℝ), (∀ j, IsBddSmooth j d) ∧ (∀ t, t ≤ -R → d t = dm) ∧
      (∀ t, R ≤ t → d t = dp) ∧ (∀ t x, deriv d t ≤ d t * (pathVelocity e F t x).trace) ∧
      0 < σ * dm ∧ |dm| ≤ ε ∧ 0 < σ * dp ∧ |dp| ≤ ε := by
  have hrest : ∀ t x, a < |t| → (pathVelocity e F t x).trace = 0 := fun t x ht => by
    have hev : ∀ᶠ s in 𝓝 t, F s = e :=
      ((continuous_abs.tendsto t).eventually (eventually_gt_nhds ht)).mono fun s hs => hFe s hs.le
    rw [pathVelocity_congr (F' := fun _ => e) hev, pathVelocity_const, Matrix.trace_zero]
  obtain ⟨K, hK, hKb⟩ :
      ∃ K, 0 ≤ K ∧ ∀ t x, |(pathVelocity e F t x).trace| ≤ K := by
    have hJ := contMDiff_det_transition hF
    have hc : Continuous fun p : ℝ × M => (pathVelocity e F p.1 p.2).trace := by
      refine ((contMDiff_timeDeriv hJ).continuous.div₀ hJ.continuous fun p =>
        (det_transition_pos e (F p.1) p.2).ne').congr fun p => ?_
      simp only
      rw [(hasDerivAt_det_transition hF p.1 p.2).deriv,
        mul_div_cancel_right₀ _ (det_transition_pos e (F p.1) p.2).ne']
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -a) (b := a)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨|C|, abs_nonneg C, fun t x => ?_⟩
    rcases lt_or_ge a |t| with ht | ht
    · rw [hrest t x ht, abs_zero]
      exact abs_nonneg C
    · exact (hC (t, x) ⟨abs_le.1 ht, trivial⟩).trans (le_abs_self C)
  obtain ⟨θ, φ, hθ, hθd, hφ0, hφ1, hθl, Θ, hθb, hθr⟩ := exists_rampFunction
  set L := 2 * a + 1 with hL
  have hL0 : 0 < L := by positivity
  set d : ℝ → ℝ := fun t => σ * ε * Real.exp (-(σ * (K * L)) * θ ((t + a) / L) - K * L * Θ)
  have hd : ∀ t, HasDerivAt d (-(σ * K) * φ ((t + a) / L) * d t) t := fun t => by
    refine (((((hθd _).comp t (((hasDerivAt_id t).add_const a).div_const L)).const_mul
      (-(σ * (K * L)))).sub_const (K * L * Θ)).exp.const_mul (σ * ε)).congr_deriv ?_
    simp only [d, Function.comp_apply, id]
    field_simp
  have hsmooth : ContDiff ℝ ∞ d :=
    contDiff_const.mul ((contDiff_const.mul
      (hθ.comp ((contDiff_id.add contDiff_const).div_const L))).sub contDiff_const).exp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hpos : ∀ t, 0 < σ * d t := fun t => by
    simp only [d, ← mul_assoc, hσ2, one_mul]
    positivity
  have habs : ∀ t, |d t| ≤ ε := fun t => by
    have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [d, abs_mul, hs, one_mul, abs_of_pos hε, Real.abs_exp]
    refine mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.2 ?_)
    rcases hσ with rfl | rfl <;> nlinarith [hθb ((t + a) / L), mul_nonneg hK hL0.le,
      mul_le_mul_of_nonneg_left (hθb ((t + a) / L)).2 (mul_nonneg hK hL0.le)]
  have hl : ∀ t, t ≤ -(2 * L) → d t = d (-(2 * L)) := fun t ht => by
    simp only [d, hθl _ ((div_le_iff₀ hL0).2 (by linarith : t + a ≤ -(1 / 2) * L)),
      hθl _ ((div_le_iff₀ hL0).2 (by linarith : -(2 * L) + a ≤ -(1 / 2) * L))]
  have hr : ∀ t, 2 * L ≤ t → d t = d (2 * L) := fun t ht => by
    simp only [d, hθr _ ((le_div_iff₀ hL0).2 (by linarith : 3 / 2 * L ≤ t + a)),
      hθr _ ((le_div_iff₀ hL0).2 (by linarith : 3 / 2 * L ≤ 2 * L + a))]
  set dm := d (-(2 * L))
  set dp := d (2 * L)
  refine ⟨d, dm, dp, 2 * L, fun j => ?_, hl, hr, fun t x => ?_, hpos _, habs _, hpos _, habs _⟩
  · -- the step between the two values and a part with compact support
    have hs : IsBddSmooth j Real.smoothTransition :=
      isBddSmooth_of_eventually_const (p := 0) (q := 1) Real.smoothTransition.contDiff
        (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
        (fun t ht => Real.smoothTransition.one_of_one_le ht.le) j
    have h := (isBddSmooth_add_of_support dm
      (ρ := fun t => d t - dm - (dp - dm) * Real.smoothTransition t)
      ((hsmooth.sub contDiff_const).sub (contDiff_const.mul Real.smoothTransition.contDiff))
      (a := 2 * L) (fun t ht => by
        rcases le_abs'.1 ht with h | h
        · rw [hl t h, Real.smoothTransition.zero_of_nonpos (by linarith)]
          ring
        · rw [hr t h, Real.smoothTransition.one_of_one_le (by linarith)]
          ring) j).add (hs.map ((dp - dm) • ContinuousLinearMap.id ℝ ℝ))
    convert h using 1
    funext t
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  rw [(hd t).deriv]
  rcases lt_or_ge a |t| with ht | ht
  · rw [hrest t x ht, mul_zero,
      show -(σ * K) * φ ((t + a) / L) * d t = -(K * φ ((t + a) / L) * (σ * d t)) by ring,
      neg_nonpos]
    exact mul_nonneg (mul_nonneg hK (hφ0 _)) (hpos t).le
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    have hV := abs_le.1 (hKb t x)
    have h := hpos t
    rw [hφ1 _ ⟨(le_div_iff₀ hL0).2 (by linarith), (div_le_iff₀ hL0).2 (by linarith)⟩, mul_one]
    rcases hσ with rfl | rfl
    · nlinarith [mul_le_mul_of_nonneg_right hV.1 (show 0 ≤ d t by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_right hV.2 (show 0 ≤ -d t by linarith)]

omit [T2Space M] in
/-- **Damping a moving equation**: less a multiple of the projection to the functions. -/
theorem Cylinder.IsMovingOperator.damped {K : ℝ → End ℝ (PairFields e)}
    {D : PairPath M → PairPath M} (hD : IsMovingOperator e F K D) (d : ℝ → ℝ) :
    IsMovingOperator e F (fun t => K t - d t • (functionEnd : End ℝ (PairFields e)))
      fun u t => D u t - (d t • (u t).1, 0) := fun u t => by
  obtain ⟨z, hz, hzd⟩ := hD u t
  refine ⟨z - d t • functionEnd (smoothField (F t) u t), ?_, fun φ =>
    (hzd φ).congr_deriv (congrArg (⟪·, φ⟫) ?_)⟩
  · simp only [hz, map_sub, map_smul, toPair_functionEnd, toPair_smoothField, Prod.smul_mk,
      smul_zero]
  · rw [show pathPairFields e F u t = frameFields e (F t) (smoothField (F t) u t) from rfl]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      functionEnd_frameFields]
    abel

/-- Damping a path of order zero. -/
theorem Cylinder.exists_isZeroOrderPath_damped [ConnectedSpace M]
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial K B) {d : ℝ → ℝ} (hd : ∀ j, IsBddSmooth j d) :
    ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial
        (fun t => K t - d t • (functionEnd : End ℝ (PairFields e))) B' ∧
        ∀ t, B' t = B t - d t • (isJetBounded_functionEnd (e := e)).extension := by
  obtain ⟨_, hJ⟩ :=
    (isJetBounded_functionEnd (e := e)).exists_isZeroOrderPath isConnection_trivial
  obtain ⟨_, hJs⟩ := hJ.exists_smul (s := fun t => -d t) fun j => by
    simpa using (hd j).map (-ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B', hB'⟩ := hB.exists_add hJs
  refine ⟨B', by simpa only [neg_smul, ← sub_eq_add_neg] using hB', fun t =>
    ContinuousLinearMap.ext fun y => ?_⟩
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  | ih u =>
    rw [sub_apply, smul_apply, hB'.apply_coe, hB.apply_coe, IsJetBounded.extension_coe,
      LinearMap.add_apply, LinearMap.smul_apply, neg_smul, Completion.coe_add,
      Completion.coe_neg, Completion.coe_smul, sub_eq_add_neg]

/-- The term of a damped end is self-adjoint. -/
theorem Cylinder.adjoint_shiftedEndTerm {P : PerturbationFamily e} {π : P.Element} {c : Form M}
    (hc : IsConnection c) (p : ℝ) :
    ContinuousLinearMap.adjoint (shiftedEndTerm P π hc p) = shiftedEndTerm P π hc p :=
  adjoint_eq_self_of_coe
    (S := extendedHessianEnd isConnection_trivial - shiftedHessianEnd P π hc p 0)
    (shiftedEndTerm_coe hc p) ((isSymmetric_extendedHessianEnd isConnection_trivial).sub
      (solvableOperator_shiftedHessianEnd hc p 0).isSymmetric)

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}

omit [ConnectedSpace M] in
/-- The gap and the Green operator of a damped end at a time of rest. -/
theorem Cylinder.exists_isEndGap_shiftedEndTerm_of_rest {c : Form M} (hc : IsConnection c)
    (hn : IsNondegenerate P π c) {p : ℝ}
    (hi : Function.Injective (shiftedHessianEnd P π hc p 0)) {t : ℝ} (ht : F t = e) :
    (∃ μ, IsEndGap toCompletion (movingHessian e F t) (shiftedEndTerm P π hc p) μ) ∧
      ∃ G, IsEndOperator toCompletion (movingHessian e F t) (shiftedEndTerm P π hc p) G := by
  obtain ⟨μ, hμ⟩ := exists_isEndGap_shiftedEndTerm hc hn hi
  rw [← movingHessian_eq_of_eq ht] at hμ
  obtain ⟨G, hG⟩ := hμ.exists_end 0 (by simpa using hμ.pos)
  rw [zero_smul, add_zero] at hG
  exact ⟨⟨μ, hμ⟩, G, hG⟩

variable
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) {P' : PerturbationFamily e'} {η : ℝ → P.Element}
  {η' : ℝ → P'.Element} {G : ℝ → Form M → Form M}
  (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
    (P'.gradient (η' t) (matForm (e.transition e') B)))
  (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η') (hηπ : ∀ t, a < |t| → η t = π)
  (hη0 : ∀ t, a < |t| → η' t = 0) {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
  {A : ℝ → Form M} (hA : IsPathSolution e F G α β A)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  {d : ℝ → ℝ} {dm dp R : ℝ} (hd : ∀ j, IsBddSmooth j d)

include hF ha hM in
/-- Between the times of rest the moving Hessian with a small shift has no kernel. -/
theorem Cylinder.exists_gap_clamp :
    ∃ c₀ > 0, ∀ c ∈ Ioc (0 : ℝ) c₀, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ φ : PairFields e,
      movingHessian e F (-a + (a - -a) * σ) φ + c • toCompletion φ = 0 → toCompletion φ = 0 := by
  obtain ⟨c₀, hc₀, hgap⟩ := exists_gap_frameHessian (e := e) hM F hF
    (isCompact_Icc (a := -a) (b := a))
  refine ⟨c₀, hc₀, fun c hc σ hσ φ hφ => ?_⟩
  have h0 : (frameHessian e (F (-a + (a - -a) * σ)) - c • LinearMap.id :
      End ℝ (PairFields e)) φ = 0 := by
    refine Completion.coe_injective (PairFields e) ?_
    simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply] at hφ
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub,
      Completion.coe_smul, Completion.coe_zero, sub_eq_zero]
    exact neg_add_eq_zero.1 hφ
  rw [hgap _ ⟨by linarith [mul_nonneg ha hσ.1],
      by linarith [mul_nonneg ha (sub_nonneg.2 hσ.2)]⟩ c hc.1.ne'
      (by rw [abs_of_pos hc.1]; exact hc.2) (h0.trans (map_zero _).symm), map_zero]

include hF ha hFe hG hη hη' hηπ hη0 hA hd

/-- **The damped term along a solution**: the rates to the damped ends, the moving equation and
the adjoint in reversed time. -/
theorem exists_dampedPathTerm (hdm : ∀ t, t ≤ -R → d t = dm) (hdp : ∀ t, R ≤ t → d t = dp) :
    ∃ (K : ℝ → End ℝ (PairFields e))
      (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ),
      0 < κ ∧ IsZeroOrderPath isConnection_trivial K B ∧
      (∀ t, t ≤ 0 → ‖B t - shiftedEndTerm P π hα dm‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖B t - shiftedEndTerm P π hβ dp‖ ≤ C * Real.exp (-κ * t)) ∧
      Tendsto B atBot (𝓝 (shiftedEndTerm P π hα dm)) ∧
      Tendsto B atTop (𝓝 (shiftedEndTerm P π hβ dp)) ∧
      IsMovingOperator e F K (fun u t =>
        pathLinearization e F G A u t - (d t • (u t).1, 0)) ∧
      ∃ (K' : ℝ → End ℝ (PairFields e))
        (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
        IsZeroOrderPath isConnection_trivial K' B' ∧ ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫ := by
  obtain ⟨K₀, B₀, C₀, κ₀, hκ₀, hB₀, hm₀, hp₀, -, -, hD₀, K₀', B₀', hB₀', hadj₀⟩ :=
    exists_twoGradientTerm_operator hG hF ha hFe hη hη' hηπ hη0 hA hα hβ
  obtain ⟨B, hB, hval⟩ := exists_isZeroOrderPath_damped hB₀ hd
  obtain ⟨B', hB', hval'⟩ := exists_isZeroOrderPath_damped hB₀' (d := fun t => d (-t))
    fun j => (hd j).comp_neg
  have hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫ := fun t p q => by
    rw [hval', hval]
    simp only [sub_apply, smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hadj₀, IsJetBounded.inner_extension _ isSymmetric_functionEnd p q]
  obtain ⟨C, κ, hκ, hm, hp, htm, htp⟩ := exists_exp_rates_of_outside B (R := max R 0) (C := C₀)
    hκ₀ (a := shiftedEndTerm P π hα dm) (b := shiftedEndTerm P π hβ dp)
    (fun t ht => by
      rw [hval, hdm t (by linarith [le_max_left R 0]), shiftedEndTerm, sub_sub_sub_cancel_right]
      exact hm₀ t (by linarith [le_max_right R 0]))
    fun t ht => by
      rw [hval, hdp t ((le_max_left R 0).trans ht), shiftedEndTerm, sub_sub_sub_cancel_right]
      exact hp₀ t ((le_max_right R 0).trans ht)
  exact ⟨_, B, C, κ, hκ, hB, hm, hp, htm, htp, hD₀.damped d, _, B', hB', hadj⟩

variable {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))} {C κ : ℝ} (hκ : 0 < κ)
  (hB : IsZeroOrderPath isConnection_trivial K B)
  (hm : ∀ t, t ≤ 0 → ‖B t - shiftedEndTerm P π hα dm‖ ≤ C * Real.exp (κ * t))
  (hp : ∀ t, 0 ≤ t → ‖B t - shiftedEndTerm P π hβ dp‖ ≤ C * Real.exp (-κ * t))
  (hD : IsMovingOperator e F K (fun u t =>
    pathLinearization e F G A u t - (d t • (u t).1, 0)))
  (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)
  (hαi : Function.Injective (shiftedHessianEnd P π hα dm 0))
  (hβi : Function.Injective (shiftedHessianEnd P π hβ dp 0))

include hκ hB hm hp hD hαn hβn hαi hβi

omit hG hη hη' hηπ hη0 hA hd in
/-- The bounded solutions of the damped equation are strong. -/
theorem isStrongPath_of_isWeakPath_dampedPath {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (movingHessian e F) B 0 x) :
    IsStrongPath toCompletion (movingHessian e F) B x := by
  have hla : a ≤ |(-a)| := by rw [abs_neg, abs_of_nonneg ha]
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith), hFe (-a) hla]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  obtain ⟨⟨μm, hgm⟩, -⟩ := exists_isEndGap_shiftedEndTerm_of_rest hα hαn hαi (hFe (-a) hla)
  obtain ⟨⟨μp, hgp⟩, -⟩ :=
    exists_isEndGap_shiftedEndTerm_of_rest hβ hβn hβi (hFe a (le_abs_self a))
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hl hr)
  obtain ⟨u, hu, hDu, hux⟩ := hD.exists_sections_eq hF hl hr hAs hAj
    (exists_eigenScale_movingHessian F) hB hκ hp hm hgp hgm (g := 0)
    ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)) x
    (by simpa only [map_zero, Pi.zero_apply, Completion.coe_zero, ← Pi.zero_def] using hx)
  obtain ⟨y, hy, -, hys⟩ := hD.exists_isStrongPath_of_sections hF ha hl hr hB hu hDu
  rwa [show y = x from BoundedContinuousFunction.ext fun t => (hy t).trans (hux t)] at hys

omit hη hη' hηπ hη0 in
/-- **The reversed damped equation has no bounded solution** where the 1-form row is onto. -/
theorem eq_zero_of_reversed_dampedPath
    (honto : IsOntoSolution e F G A)
    (hrate : ∀ t x, deriv d t ≤ d t * (pathVelocity e F t x).trace)
    {K' : ℝ → End ℝ (PairFields e)}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB' : IsZeroOrderPath isConnection_trivial K' B')
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e F (-t)) B' 0 x) : x = 0 := by
  have hla : a ≤ |(-a)| := by rw [abs_neg, abs_of_nonneg ha]
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith), hFe (-a) hla]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  obtain ⟨⟨μm, hgm⟩, -⟩ := exists_isEndGap_shiftedEndTerm_of_rest hα hαn hαi (hFe (-a) hla)
  obtain ⟨⟨μp, hgp⟩, -⟩ :=
    exists_isEndGap_shiftedEndTerm_of_rest hβ hβn hβi (hFe a (le_abs_self a))
  obtain ⟨c, hc, hcx⟩ := exists_sections_eq_reversed_frames hF ha hl hr hB' hκ
    (fun t ht => by
      rw [norm_sub_eq_of_adjoint (adjoint_shiftedEndTerm hα dm) (hadj t),
        show -κ * t = κ * -t by ring]
      exact hm (-t) (by linarith))
    (fun t ht => by
      rw [norm_sub_eq_of_adjoint (adjoint_shiftedEndTerm hβ dp) (hadj t),
        show κ * t = -κ * -t by ring]
      exact hp (-t) (by linarith)) hgm hgp hx
  have hc' := toPair_pathPairFields_mem_sections hF hl hr hc
  have horth := fun v hv =>
    hD.integral_pairInner_eq_zero hF ha hl hr hB hadj hx hc hcx (u := v) hv
  have hdc : ContDiff ℝ ∞ d := contDiff_of_forall_isBddSmooth hd
  obtain ⟨Qd, hQd⟩ := (hd 0).exists_bound
  have hfst := path_fst_eq_zero_of_damped_orthogonal hF (hasChainRule_twoGradient hG F)
    (fun g hg t X hX => twoGradient_gaugeTransform hG hg t hX) ha hl hr hA
    (fun t => (hdc.differentiable (by simp) t).hasDerivAt) (hdc.continuous_deriv (by simp)) hrate
    ⟨Qd, fun t => by simpa [Real.norm_eq_abs] using hQd t⟩ hc' horth
  obtain ⟨u, hu, huw⟩ := honto _ hc'
  have hzero := eq_zero_of_row hfst hc'.2.1 hc'.2.2.2 huw
    ((integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun z => by
      simp [pairInner, hfst t z]))).trans (horth u hu))
  have hc0 : c = 0 := (injective_pathPairFields (e := e) (F := F)) (funext fun t =>
    toPair_injective (by simpa using congrFun hzero t))
  refine BoundedContinuousFunction.ext fun t => ?_
  have h := hcx (-t)
  rw [neg_neg] at h
  simp [← h, hc0, Completion.coe_zero]

omit hκ hB hm hp hD

include hM in
/-- **The damped equation of a transversely cut out solution is onto**, and its term tends to
those of the damped ends. -/
theorem exists_dampedPathTerm_eq_top
    (honto : IsOntoSolution e F G A)
    (hdm : ∀ t, t ≤ -R → d t = dm) (hdp : ∀ t, R ≤ t → d t = dp)
    (hrate : ∀ t x, deriv d t ≤ d t * (pathVelocity e F t x).trace) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Tendsto B atBot (𝓝 (shiftedEndTerm P π hα dm)) ∧
      Tendsto B atTop (𝓝 (shiftedEndTerm P π hβ dp)) ∧
      pathRightHandSides toCompletion (movingHessian e F) B = ⊤ := by
  obtain ⟨K, B, C, κ, hκ, hB, hm, hp, htm, htp, hD, K', B', hB', hadj⟩ :=
    exists_dampedPathTerm hF ha hFe hG hη hη' hηπ hη0 hα hβ hA hd hdm hdp
  have hstrong : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e F) B 0 x →
        IsStrongPath toCompletion (movingHessian e F) B x := fun x =>
    isStrongPath_of_isWeakPath_dampedPath hF ha hFe hα hβ hκ hB hm hp hD hαn hβn hαi hβi
  have hrev : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (fun t => movingHessian e F (-t)) B' 0 x → x = 0 := fun x =>
    eq_zero_of_reversed_dampedPath hF ha hFe hG hα hβ hA hd hκ hB hm hp hD hαn hβn hαi hβi
      honto hrate hB' hadj
  obtain ⟨c, hc, hgap⟩ := exists_gap_clamp hF ha hM
  obtain ⟨-, Gm, hGm⟩ := exists_isEndGap_shiftedEndTerm_of_rest hα hαn hαi
    (hFe (-a) (by rw [abs_neg, abs_of_nonneg ha]))
  obtain ⟨-, Gp, hGp⟩ := exists_isEndGap_shiftedEndTerm_of_rest hβ hβn hβi
    (hFe a (le_abs_self a))
  obtain ⟨D', hD', hD'p, hD'm⟩ := exists_adjointPath_ends B htm htp (adjoint_shiftedEndTerm hα dm)
    (adjoint_shiftedEndTerm hβ dp)
  obtain rfl : B' = D' := BoundedContinuousFunction.ext fun t => ContinuousLinearMap.ext fun p =>
    ext_inner_right ℝ fun q => (hadj t p q).trans (hD' t p q).symm
  refine ⟨B, htm, htp, ?_⟩
  have hclamp := movingHessian_eq_clamp (e := e) ha hFe
  rw [hclamp] at hstrong hrev ⊢
  refine pathRightHandSides_eq_top_of_reversed_kernel (A := movingHessian e F)
    (inner_movingHessian F) (eventually_norm_movingHessian_sub_le F hF)
    (exists_eigenBasis_movingHessian F) (θ := fun t => max (-a) (min a t)) (lo := -a) (hi := a)
    (a := a) (c := c) (by fun_prop)
    (fun t ht => by rw [min_eq_right (show t ≤ a by linarith), max_eq_left ht])
    (fun t ht => by rw [min_eq_left ht, max_eq_right (show -a ≤ a by linarith)])
    (hgap c ⟨hc, le_rfl⟩)
    hGp hGm htp htm (D' := B') hD'p hD'm hadj hstrong hrev

omit hd hG hη hη' hηπ hη0 hA

include hM in
/-- **The index of a damped term** is the sum of the indices at its two ends. -/
theorem exists_pathIndex_eq_damped_add
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (htm : Tendsto B atBot (𝓝 (shiftedEndTerm P π hα dm)))
    (htp : Tendsto B atTop (𝓝 (shiftedEndTerm P π hβ dp))) :
    ∃ c₀ > 0, ∀ c ∈ Ioc (0 : ℝ) c₀, pathIndex toCompletion (movingHessian e F) B =
      Cylinder.index toCompletion
            (-(toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial))
            (stepPath (shiftedEndTerm P π hα dm) (c • ContinuousLinearMap.id ℝ _)) +
          Cylinder.index toCompletion
            (-(toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial))
            (stepPath (c • ContinuousLinearMap.id ℝ _) (shiftedEndTerm P π hβ dp)) := by
  have hla : a ≤ |(-a)| := by rw [abs_neg, abs_of_nonneg ha]
  obtain ⟨c₀, hc₀, hgap⟩ := exists_gap_clamp (e := e) hF ha hM
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  obtain ⟨-, Gm, hGm⟩ := exists_isEndGap_shiftedEndTerm_of_rest hα hαn hαi (hFe (-a) hla)
  obtain ⟨-, Gp, hGp⟩ := exists_isEndGap_shiftedEndTerm_of_rest hβ hβn hβi
    (hFe a (le_abs_self a))
  have h := pathIndex_eq_add (inner_movingHessian (e := e) F)
    (eventually_norm_movingHessian_sub_le F hF) (exists_eigenBasis_movingHessian F)
    (θ := fun t => max (-a) (min a t)) (lo := -a) (hi := a) (a := a) (c := c) (by fun_prop)
    (fun t ht => by rw [min_eq_right (by linarith), max_eq_left ht])
    (fun t ht => by rw [min_eq_left ht, max_eq_right (by linarith)])
    (hgap c hc)
    hGp hGm htp htm (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2
    (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2
  rwa [← movingHessian_eq_clamp ha hFe, movingHessian_eq_of_eq (hFe (-a) hla),
    movingHessian_eq_of_eq (hFe a (le_abs_self a))] at h

omit hαi hβi

variable {δ : ℝ} (hδ : IsShift P π δ) (hπ : IsSmall P π) (hred : HasOnlyTrivialReducible P π)
  (hαc : α ∈ criticalSet P π) (hβc : β ∈ criticalSet P π) {f : Form M → ℝ}
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)

omit hα hβ
include hM hδ hπ hred hαc hβc hadd

/-- **A bound of the damped indices bounds the value**: where every small negative damping has a
term with index at least `N` between its ends, the value is at least `N`. -/
theorem le_pathValue_of_damped {N : ℤ}
    (hN : ∀ (d : ℝ → ℝ) (dm dp R : ℝ), (∀ j, IsBddSmooth j d) → (∀ t, t ≤ -R → d t = dm) →
      (∀ t, R ≤ t → d t = dp) → (∀ t x, deriv d t ≤ d t * (pathVelocity e F t x).trace) →
      Function.Injective (shiftedHessianEnd P π hαc.1 dm 0) →
      Function.Injective (shiftedHessianEnd P π hβc.1 dp 0) →
      ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Tendsto B atBot (𝓝 (shiftedEndTerm P π hαc.1 dm)) ∧
        Tendsto B atTop (𝓝 (shiftedEndTerm P π hβc.1 dp)) ∧
        N ≤ pathIndex toCompletion (movingHessian e F) B) :
    (N : ℝ) ≤ pathValue P π f α β := by
  obtain ⟨δa, hδa, hinja⟩ := exists_injective_shifted P π hαc.1 hαn
  obtain ⟨δb, hδb, hinjb⟩ := exists_injective_shifted P π hβc.1 hβn
  obtain ⟨d, dm, dp, R, hd, hdm, hdp, hrate, hsm, ham, hsp, hap⟩ :=
    exists_pathRateDamping hF ha hFe (σ := -1) (.inr rfl) (lt_min hδa hδb)
  rw [neg_one_mul, neg_pos] at hsm hsp
  rw [le_min_iff] at ham hap
  have hαi := hinja dm 0 hsm.ne ham.1 (by simpa using hδa.le)
  have hβi := hinjb dp 0 hsp.ne hap.2 (by simpa using hδb.le)
  obtain ⟨B, htm, htp, hBN⟩ := hN d dm dp R hd hdm hdp hrate hαi hβi
  obtain ⟨c₀, hc₀, hsum⟩ := exists_pathIndex_eq_damped_add hF ha hFe hαc.1 hβc.1 hM hαn hβn hαi
    hβi htm htp
  obtain ⟨c₁, hc₁, hl⟩ := exists_shift_gap P π hπ hδ
  set c := min (min c₀ c₁) (min δa δb)
  have hc : 0 < c := lt_min (lt_min hc₀ hc₁) (lt_min hδa hδb)
  obtain ⟨⟨hcc₀, hcc₁⟩, hca, hcb⟩ : (c ≤ c₀ ∧ c ≤ c₁) ∧ c ≤ δa ∧ c ≤ δb := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  obtain ⟨hcs, hgap⟩ := hl c ⟨hc, hcc₁⟩
  have hC := isPath_segment (M := M) isConnection_trivial hαc.1
  have hC' := isPath_segment (M := M) isConnection_trivial hβc.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC
  obtain ⟨n', hn'⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC'
  have hneg : ∀ {p b : ℝ}, p < 0 → |p| ≤ b → c ≤ b → ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) * p + u * -c ≠ 0 ∧ |(1 - u) * p + u * -c| ≤ b ∧ |u * -c| ≤ b := by
    intro p b hp hpb hcb u hu
    have hcn : |-c| ≤ b := by rwa [abs_neg, abs_of_pos hc]
    refine ⟨ne_of_lt ((Convex.combo_le_max p (-c) (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 u)).trans_lt (max_lt hp (neg_lt_zero.2 hc))), abs_combo_le hu hpb hcn, ?_⟩
    simpa using abs_combo_le hu (p := 0) (by simpa using hc.le.trans hcb) hcn
  rw [hsum c ⟨hc, hcc₀⟩,
    index_damped_leave P π hαc.1 hgap
    (fun u hu => by
      obtain ⟨h, h', h''⟩ := hneg hsm ham.1 hca u hu
      exact hinja _ _ h h' h'') (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2 hC
      (isSpectralFlow_shiftedHessian_shift_to_critical hred hαc hC hδ hcs hn),
    index_damped_arrive P π hgap hβc.1 rfl (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2
      hC'.2.2.1 (continuous_of_isPath hC') hC'.1 hC'.2.1 continuous_const continuous_const rfl rfl
      (fun u hu => by
        obtain ⟨h, h', h''⟩ := hneg hsp hap.2 hcb u hu
        exact hinjb _ _ h h' h'')
      (isSpectralFlow_shiftedHessianEnd_of_shiftedHessian P π hC'
        (isSpectralFlow_shiftedHessian_shift_to_critical hred hβc hC' hδ hcs hn'))] at hBN
  rw [pathValue, ← flow_sub_eq_potential hadd hadd rfl hC hC' hn hn']
  exact_mod_cast (show N ≤ n - n' by omega)

/-- **A bound of the damped indices into a reducible point bounds the value less three**: where
from an irreducible into a reducible critical point every small damping has a term with index at
least `N` between its ends, the value is at least `N + 3`. -/
theorem add_three_le_pathValue_of_damped (hαi : IsIrreducible e α) (hβi : ¬ IsIrreducible e β)
    {N : ℤ}
    (hN : ∀ (d : ℝ → ℝ) (dm dp R : ℝ), (∀ j, IsBddSmooth j d) → (∀ t, t ≤ -R → d t = dm) →
      (∀ t, R ≤ t → d t = dp) → (∀ t x, deriv d t ≤ d t * (pathVelocity e F t x).trace) →
      Function.Injective (shiftedHessianEnd P π hαc.1 dm 0) →
      Function.Injective (shiftedHessianEnd P π hβc.1 dp 0) →
      ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Tendsto B atBot (𝓝 (shiftedEndTerm P π hαc.1 dm)) ∧
        Tendsto B atTop (𝓝 (shiftedEndTerm P π hβc.1 dp)) ∧
        N ≤ pathIndex toCompletion (movingHessian e F) B) :
    (N : ℝ) + 3 ≤ pathValue P π f α β := by
  obtain ⟨δa, hδa, hinja⟩ := exists_injective_shifted_of_injective P π hαc.1 (by
    simpa using injective_hessianEnd_sub P π hαc.1 hδ ⟨hαc, hαi⟩ (c := 0)
      (left_mem_Icc.2 hδ.1.le))
  obtain ⟨δb, hδb, hinjb⟩ := exists_injective_shifted P π hβc.1 hβn
  obtain ⟨δc, hδc, hcross⟩ := exists_isSpectralFlow_crossing P π hβc.1 hβn
  obtain ⟨d, dm, dp, R, hd, hdm, hdp, hrate, hsm, ham, hsp, hap⟩ :=
    exists_pathRateDamping hF ha hFe (σ := 1) (.inl rfl) (lt_min hδa hδb)
  rw [one_mul] at hsm hsp
  rw [le_min_iff] at ham hap
  have hia := hinja dm 0 ham.1 (by simpa using hδa.le)
  have hib := hinjb dp 0 hsp.ne' hap.2 (by simpa using hδb.le)
  obtain ⟨B, htm, htp, hBN⟩ := hN d dm dp R hd hdm hdp hrate hia hib
  obtain ⟨c₀, hc₀, hsum⟩ := exists_pathIndex_eq_damped_add hF ha hFe hαc.1 hβc.1 hM hαn hβn hia
    hib htm htp
  obtain ⟨c₁, hc₁, hl⟩ := exists_shift_gap P π hπ hδ
  set c := min (min c₀ c₁) (min (min δa δb) (min δc (1 / 8)))
  have hc : 0 < c := by positivity
  obtain ⟨⟨hcc₀, hcc₁⟩, ⟨hca, hcb⟩, hcc, hc8⟩ :
      (c ≤ c₀ ∧ c ≤ c₁) ∧ (c ≤ δa ∧ c ≤ δb) ∧ c ≤ δc ∧ c ≤ 1 / 8 := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff]
  obtain ⟨hcs, hgap⟩ := hl c ⟨hc, hcc₁⟩
  have hC := isPath_segment (M := M) isConnection_trivial hαc.1
  have hC' := isPath_segment (M := M) isConnection_trivial hβc.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC
  obtain ⟨n', hn'⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC'
  obtain ⟨C, hC₀, a', b', ha', hb', hCc, hC0, hC1, ha0, hb0, ha1, hb1, hflow⟩ :=
    exists_path_flow_add_crossing P π isConnection_trivial hβc.1 ⟨hc, hc8⟩
      (fun q hq => hinjb (-c) q (neg_ne_zero.2 hc.ne') (by rwa [abs_neg, abs_of_pos hc])
        (hq.trans hcb)) (hcross c ⟨hc, hcc⟩) hC'
      (isSpectralFlow_shiftedHessian_shift_to_critical hred hβc hC' hδ hcs hn')
  rw [hsum c ⟨hc, hcc₀⟩,
    index_damped_leave P π hαc.1 hgap
    (fun u hu => by
      have hcn : |-c| ≤ δa := by rwa [abs_neg, abs_of_pos hc]
      exact hinja _ _ (abs_combo_le hu ham.1 hcn)
        (by simpa using abs_combo_le hu (p := 0) (by simpa using hδa.le) hcn))
      (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2 hC
      (isSpectralFlow_shiftedHessian_shift_to_critical hred hαc hC hδ hcs hn),
    index_damped_arrive P π hgap hβc.1 rfl (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2
      hC₀ hCc hC0 hC1 ha' hb' ha0 hb0
      (fun u hu => by
        rw [ha1, hb1, mul_zero]
        exact hinjb _ _ (ne_of_gt ((lt_min hsp hc).trans_le (Convex.min_le_combo dp c
            (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u))))
          (abs_combo_le hu hap.2 (by rwa [abs_of_pos hc])) (by simpa using hδb.le)) hflow,
    eigenCount_hessianEnd_of_reducible P π hred hβc hβi] at hBN
  rw [pathValue, ← flow_sub_eq_potential hadd hadd rfl hC hC' hn hn']
  exact_mod_cast (show N + 3 ≤ n - n' by omega)

variable (honto : IsOntoSolution e F G A)

include hG hη hη' hηπ hη0 hA honto

/-- **The value of a transversely cut out solution is not negative**, also where its ends are
reducible. -/
theorem twoGradient_value_nonneg_of_critical : 0 ≤ pathValue P π f α β :=
  Int.cast_zero (R := ℝ) ▸ le_pathValue_of_damped hF ha hFe hM hαn hβn hδ hπ hred hαc hβc hadd
    fun d dm dp R hd hdm hdp hrate hαi hβi => by
      obtain ⟨B, htm, htp, htop⟩ := exists_dampedPathTerm_eq_top hF ha hFe hG hη hη' hηπ hη0
        hαc.1 hβc.1 hA hM hd hαn hβn hαi hβi honto hdm hdp hrate
      exact ⟨B, htm, htp, (pathIndex_eq_finrank_of_eq_top htop).symm ▸ Int.natCast_nonneg _⟩

omit hG hη hη' hηπ hη0 hA honto

/-- **The value along moving coefficients of one family is not negative**, also where the ends are
reducible. -/
theorem pathValue_nonneg_of_critical {ρ : ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ t, a ≤ |t| → ρ t = 0)
    (hA : IsPathSolution e F (fun t => P.gradient (π + ρ t)) α β A)
    (honto : IsOntoSolution e F (fun t => P.gradient (π + ρ t)) A) :
    0 ≤ pathValue P π f α β :=
  twoGradient_value_nonneg_of_critical (η := fun t => π + ρ t) (η' := fun _ => (0 : P.Element))
    hF ha hFe (fun t X _ => gradient_eq_twoGradient (π + ρ t) X)
    (isBddSmooth_add_of_support π hρ hρ0) (fun j => isBddSmooth_const (0 : P.Element) j)
    (fun t ht => by simp [hρ0 t ht.le]) (fun _ _ => rfl) hA hM hαn hβn hδ hπ hred hαc hβc hadd honto

end FarTopology.InstantonClosed

end
