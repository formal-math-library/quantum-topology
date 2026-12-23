/-
The equation of small holomorphic discs.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Operators
import Canon.Lemmas.FloerAnalysis.TR.Superposition
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The equation of small holomorphic discs

A small disc with a given point `p` and velocity `v` is a map `p + t v + w(t)`, where `w` is the
potential of a solution `f` in `L⁴` of an equation `f = F(f)`. The right side `F` is smooth in `f`
and in the parameters.

## Main results

* `HolomorphicDisc.discMap`: the right side of the equation.
* `HolomorphicDisc.exists_contDiffOn_discMap`: it is smooth, also in a parameter of the structure,
  and vanishes at the origin with its derivative.
* `HolomorphicDisc.discMap_translate`: the translates of solutions are solutions for other times.
-/

open MeasureTheory Set Metric ContinuousLinearMap Complex FloerAnalysis
open scoped ENNReal Topology ContDiff BoundedContinuousFunction

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

universe u

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] {J : W → W →L[ℝ] W} {r : ℝ}

/-- A smooth function that is one near the origin and vanishes off the unit disc. -/
def bump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The parameters of a disc: a scale, a time, a point and a velocity. -/
abbrev Param (W : Type u) := ℝ × ℂ × W × W

/-- The coefficient of the equation at the point `ζ` of the plane, for given parameters and a given
value of the potential. -/
def coefficient (J : W → W →L[ℝ] W) (ζ : ℂ) (x : Param W × W) : W →L[ℝ] W :=
  bump (ζ + x.1.2.1) • (ContinuousLinearMap.id ℝ W + lsmul ℝ ℂ I ∘L
    J (x.1.1 • (x.1.2.2.1 + (ζ + x.1.2.1) • x.1.2.2.2 + x.2)))

/-- A retraction of the plane to the disc of radius three. -/
def retract (z : ℂ) : ℂ := (3 / max 3 ‖z‖) • z

theorem continuous_retract : Continuous retract :=
  (continuous_const.div (continuous_const.max continuous_norm) fun z =>
    (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 3)).ne').smul continuous_id

theorem retract_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 3) : retract z = z := by
  rw [retract, max_eq_left hz, div_self (by norm_num), one_smul]

theorem norm_retract_of_le {z : ℂ} (hz : 3 ≤ ‖z‖) : ‖retract z‖ = 3 := by
  rw [retract, max_eq_right hz, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (by norm_num),
    div_mul_cancel₀ _ (by linarith)]

theorem norm_retract_le (z : ℂ) : ‖retract z‖ ≤ 3 := by
  rcases le_total ‖z‖ 3 with h | h
  · rwa [retract_of_norm_le h]
  · exact (norm_retract_of_le h).le

omit [FiniteDimensional ℝ W] in
/-- The coefficients are a smooth family, also for a structure that depends on a parameter. -/
theorem isSmoothFibreFamily_coefficient {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hr1 : r ≤ 1) {J : ℝ × W → W →L[ℝ] W}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 (7 * r))) {c : V → ℝ × Param W × W}
    (hc : ContDiff ℝ ∞ c) (hcr : ∀ v, ‖v‖ < r → ‖(c v).2‖ < r) :
    IsSmoothFibreFamily (fun z v => coefficient (fun w => J ((c v).1, w)) (retract z) (c v).2)
      r := by
  refine isSmoothFibreFamily_of_contDiffOn (S := ball (0 : ℂ) 4)
    (f := fun ζ v => coefficient (fun w => J ((c v).1, w)) ζ (c v).2) isOpen_ball.uniqueDiffOn ?_
    continuous_retract (fun z => mem_ball_zero_iff.2 ((norm_retract_le z).trans_lt (by norm_num)))
    (isCompact_closedBall (0 : ℂ) 3) fun z => ⟨retract z, mem_closedBall_zero_iff.2
      (norm_retract_le z), (retract_of_norm_le (norm_retract_le z)).symm⟩
  have h1 : ContDiff ℝ ∞ fun z : ℂ × V => z.1 + (c z.2).2.1.2.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun z : ℂ × V => ((c z.2).1, (c z.2).2.1.1 •
      ((c z.2).2.1.2.2.1 + (z.1 + (c z.2).2.1.2.1) • (c z.2).2.1.2.2.2 + (c z.2).2.2)) := by
    fun_prop
  refine (bump.contDiff.comp h1).contDiffOn.smul (contDiffOn_const.add
    (contDiffOn_const.clm_comp (hJ.comp h2.contDiffOn ?_)))
  rintro ⟨ζ, v⟩ ⟨hζ, hv⟩
  refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
  have hx := hcr v (mem_ball_zero_iff.1 hv)
  dsimp only
  generalize c v = y at hx ⊢
  obtain ⟨t, ⟨ρ, z, p, u⟩, w⟩ := y
  simp only [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff] at hζ hx
  obtain ⟨⟨hρ, ht, hp, hv⟩, hw⟩ := hx
  have h3 : ‖(ζ + z) • u‖ ≤ 5 * r := by
    rw [norm_smul]
    exact mul_le_mul ((norm_add_le _ _).trans (by linarith)) hv.le (norm_nonneg _) (by norm_num)
  have h4 : ‖p + (ζ + z) • u + w‖ < 7 * r := norm_add₃_le.trans_lt (by linarith)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hρ.le.trans hr1)).trans_lt h4

/-- Constant functions. -/
def constant (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] : W →L[ℝ] ℂ →ᵇ W :=
  LinearMap.mkContinuous
    { toFun := fun w => BoundedContinuousFunction.const ℂ w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun w => by
    rw [one_mul]
    exact BoundedContinuousFunction.norm_const_le w

/-- Constant maps on the disc of radius three. -/
def discConstant (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    W →L[ℝ] Lp W 4 (volume : Measure ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun w => indicatorConstLp 4 (measurableSet_closedBall (x := (0 : ℂ)) (ε := 3))
        measure_closedBall_lt_top.ne w
      map_add' := fun w w' => indicatorConstLp_add.symm
      map_smul' := fun c w => by
        refine Lp.ext ?_
        rw [RingHom.id_apply]
        filter_upwards [indicatorConstLp_coeFn (p := 4) (μ := volume)
            (hs := measurableSet_closedBall (x := (0 : ℂ)) (ε := 3))
            (hμs := measure_closedBall_lt_top.ne) (c := c • w),
          indicatorConstLp_coeFn (p := 4) (μ := volume)
            (hs := measurableSet_closedBall (x := (0 : ℂ)) (ε := 3))
            (hμs := measure_closedBall_lt_top.ne) (c := w),
          Lp.coeFn_smul c (indicatorConstLp 4 (measurableSet_closedBall (x := (0 : ℂ)) (ε := 3))
            (μ := volume) measure_closedBall_lt_top.ne w)] with z h1 h2 h3
        rw [h1, h3, Pi.smul_apply, h2, ← indicator_const_smul_apply] }
    (volume.real (closedBall (0 : ℂ) 3) ^ (1 / (4 : ℝ≥0∞).toReal)) fun w => by
    rw [mul_comm]
    exact norm_indicatorConstLp_le (hs := measurableSet_closedBall)
      (hμs := measure_closedBall_lt_top.ne)

/-- The parameters and the values of the potential. -/
def argument (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] :
    Param W × Lp W 4 (volume : Measure ℂ) →L[ℝ] ℂ →ᵇ Param W × W :=
  constant (Param W × W) ∘L inl ℝ (Param W) W ∘L fst ℝ (Param W) (Lp W 4 (volume : Measure ℂ)) +
    (inr ℝ (Param W) W).compLeftContinuousBounded ℂ ∘L potential ∘L
      snd ℝ (Param W) (Lp W 4 (volume : Measure ℂ))

/-- The derivative of the disc in the direction of the real axis. -/
def velocity (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] :
    Param W × Lp W 4 (volume : Measure ℂ) →L[ℝ] Lp W 4 (volume : Measure ℂ) :=
  discConstant W ∘L snd ℝ W W ∘L snd ℝ ℂ (W × W) ∘L snd ℝ ℝ (ℂ × W × W) ∘L fst ℝ (Param W) _ +
    potentialDeriv ∘L snd ℝ (Param W) _

theorem velocity_apply (x : Param W × Lp W 4 (volume : Measure ℂ)) :
    velocity W x = discConstant W x.1.2.2.2 + potentialDeriv x.2 := rfl

/-- The right side of the equation of small discs. -/
def discMap (J : W → W →L[ℝ] W) (x : Param W × Lp W 4 (volume : Measure ℂ)) :
    Lp W 4 (volume : Measure ℂ) :=
  fibreMul volume 4 (fibreMap (fun z => coefficient J (retract z)) (argument W x)) (velocity W x)

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
theorem coeFn_discConstant (w : W) :
    ∀ᵐ z, discConstant W w z = (closedBall (0 : ℂ) 3).indicator (fun _ => w) z :=
  indicatorConstLp_coeFn (hs := measurableSet_closedBall) (hμs := measure_closedBall_lt_top.ne)

theorem argument_apply (x : Param W × Lp W 4 (volume : Measure ℂ)) (z : ℂ) :
    argument W x z = (x.1, potential x.2 z) := by
  show (x.1, (0 : W)) + (0, potential x.2 z) = _
  simp

omit [FiniteDimensional ℝ W] in
theorem coefficient_eq_zero (h0 : ∀ u, J 0 u = I • u) {x : Param W × W} (hx : x.1.1 = 0) (ζ : ℂ) :
    coefficient J ζ x = 0 := by
  rw [coefficient, hx, zero_smul]
  refine smul_eq_zero_of_right _ (ContinuousLinearMap.ext fun u => ?_)
  simp [h0, smul_smul]

/-- The coefficients of a structure with a parameter, at a fixed value of the parameter. -/
theorem isSmoothFibreFamily_coefficient_left (hr1 : r ≤ 1) {J : ℝ × W → W →L[ℝ] W}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 (7 * r))) (t : ℝ) :
    IsSmoothFibreFamily (fun z => coefficient (fun w => J (t, w)) (retract z)) r :=
  isSmoothFibreFamily_coefficient hr1 hJ (c := fun x => (t, x)) (by fun_prop) fun _ h => h


/-- The parameter and the arguments of the coefficients. -/
def parameterArgument (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] :
    ℝ × Param W × Lp W 4 (volume : Measure ℂ) →L[ℝ] ℂ →ᵇ ℝ × Param W × W :=
  constant (ℝ × Param W × W) ∘L inl ℝ ℝ (Param W × W) ∘L
      fst ℝ ℝ (Param W × Lp W 4 (volume : Measure ℂ)) +
    (inr ℝ ℝ (Param W × W)).compLeftContinuousBounded ℂ ∘L argument W ∘L
      snd ℝ ℝ (Param W × Lp W 4 (volume : Measure ℂ))

theorem parameterArgument_apply (q : ℝ × Param W × Lp W 4 (volume : Measure ℂ)) (z : ℂ) :
    parameterArgument W q z = (q.1, argument W q.2 z) := by
  show (q.1, (0 : Param W × W)) + (0, argument W q.2 z) = _
  simp

theorem norm_parameterArgument_lt {q : ℝ × Param W × Lp W 4 (volume : Measure ℂ)} (h1 : ‖q.1‖ < r)
    (h2 : ‖argument W q.2‖ < r) : ‖parameterArgument W q‖ < r := by
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le ((norm_nonneg q.1).trans
    (le_max_left _ _))).2 fun z => ?_) (max_lt h1 h2)
  rw [parameterArgument_apply, Prod.norm_mk]
  exact max_le_max le_rfl (BoundedContinuousFunction.norm_coe_le_norm _ z)

/-- The coefficients near a value of the parameter. -/
theorem isSmoothFibreFamily_coefficient_add (hr1 : r ≤ 1) {J : ℝ × W → W →L[ℝ] W}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 (7 * r))) (t : ℝ) :
    IsSmoothFibreFamily (fun z (v : ℝ × Param W × W) =>
      coefficient (fun w => J (t + v.1, w)) (retract z) v.2) r := by
  have h := isSmoothFibreFamily_coefficient (V := ℝ × Param W × W) hr1 hJ
    (c := fun v => (t + v.1, v.2)) (by fun_prop) fun v hv => (norm_snd_le v).trans_lt hv
  exact h

/-- The coefficients are a smooth function of the unknown and all parameters. -/
theorem contDiffAt_fibreMap_coefficient (hr : 0 < r) (hr1 : r ≤ 1) {J : ℝ × W → W →L[ℝ] W}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 (7 * r)))
    {q : ℝ × Param W × Lp W 4 (volume : Measure ℂ)} (hq : ‖argument W q.2‖ < r) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Param W × Lp W 4 (volume : Measure ℂ) =>
      fibreMap (fun z => coefficient (fun w => J (q.1, w)) (retract z)) (argument W q.2)) q := by
  have hg := isSmoothFibreFamily_coefficient_add hr1 hJ q.1
  have h0 : ‖parameterArgument W (0, q.2)‖ < r := norm_parameterArgument_lt (by simpa) hq
  have h1 := (contDiffOn_fibreMap hg).contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h0))
  have h2 := h1.comp (0, q.2) (parameterArgument W).contDiff.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × Param W × Lp W 4 (volume : Measure ℂ) =>
    (p.1 - q.1, p.2)) q := (contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd
  have h4 : ((0 : ℝ), q.2) = (q.1 - q.1, q.2) := by rw [sub_self]
  rw [h4] at h2
  refine (h2.comp q h3).congr_of_eventuallyEq ?_
  have h5 : ∀ᶠ p : ℝ × Param W × Lp W 4 (volume : Measure ℂ) in 𝓝 q,
      ‖p.1 - q.1‖ < r ∧ ‖argument W p.2‖ < r :=
    ((Continuous.tendsto' (by fun_prop) q 0 (by simp)).eventually (gt_mem_nhds hr)).and
      ((((argument W).continuous.comp continuous_snd).norm.tendsto q).eventually (gt_mem_nhds hq))
  filter_upwards [h5] with p hp
  ext1 z
  rw [(isSmoothFibreFamily_coefficient_left hr1 hJ p.1).fibreMap_apply hp.2, Function.comp_apply,
    Function.comp_apply, hg.fibreMap_apply
      (norm_parameterArgument_lt (q := (p.1 - q.1, p.2)) hp.1 hp.2)]
  simp only [parameterArgument_apply, add_sub_cancel]

set_option maxSynthPendingDepth 3 in
/-- Multiplication with the coefficients is a smooth function of the unknown and all parameters. -/
theorem contDiffAt_fibreMul_coefficient (hr : 0 < r) (hr1 : r ≤ 1) {J : ℝ × W → W →L[ℝ] W}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 (7 * r)))
    {q : ℝ × Param W × Lp W 4 (volume : Measure ℂ)} (hq : ‖argument W q.2‖ < r) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Param W × Lp W 4 (volume : Measure ℂ) => fibreMul volume 4
      (fibreMap (fun z => coefficient (fun w => J (q.1, w)) (retract z)) (argument W q.2))) q :=
  (ContinuousLinearMap.contDiff (fibreMul (α := ℂ) (V := W) (U := W) volume 4)).contDiffAt.comp q
    (contDiffAt_fibreMap_coefficient hr hr1 hJ hq)

/-- The right side of the equation is smooth. -/
theorem contDiffAt_discMap (hr : 0 < r) (hr1 : r ≤ 1) {J : ℝ × W → W →L[ℝ] W}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 (7 * r)))
    {q : ℝ × Param W × Lp W 4 (volume : Measure ℂ)} (hq : ‖argument W q.2‖ < r) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Param W × Lp W 4 (volume : Measure ℂ) =>
      discMap (fun w => J (q.1, w)) q.2) q :=
  (contDiffAt_fibreMul_coefficient hr hr1 hJ hq).clm_apply
    ((velocity W).contDiff.contDiffAt.comp q contDiffAt_snd)

set_option maxSynthPendingDepth 3 in
/-- The right side of the equation is smooth and vanishes at the origin with its derivative. -/
theorem exists_contDiffOn_discMap (hr : 0 < r) (hr1 : r ≤ 1) {J : ℝ × W → W →L[ℝ] W}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 (7 * r))) (h0 : ∀ t u, J (t, 0) u = I • u) :
    ∃ ε > 0, (∀ x, ‖x‖ < ε → ‖argument W x‖ < r) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × Param W × Lp W 4 (volume : Measure ℂ) =>
        discMap (fun w => J (q.1, w)) q.2) (univ ×ˢ ball 0 ε) ∧
      ∀ t, discMap (fun w => J (t, w)) 0 = 0 ∧ HasFDerivAt (discMap fun w => J (t, w))
        (0 : _ →L[ℝ] Lp W 4 (volume : Measure ℂ)) 0 := by
  have hε : 0 < r / (‖argument W‖ + 1) := div_pos hr (by positivity)
  have hb : ∀ x, ‖x‖ < r / (‖argument W‖ + 1) → ‖argument W x‖ < r := fun x hx => by
    rw [lt_div_iff₀ (by positivity)] at hx
    refine ((argument W).le_opNorm x).trans_lt (lt_of_le_of_lt ?_ hx)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg x)
  have hM0 : ∀ t, fibreMap (fun z => coefficient (fun w => J (t, w)) (retract z))
      (argument W 0) = 0 := fun t => by
    ext1 z
    rw [(isSmoothFibreFamily_coefficient_left hr1 hJ t).fibreMap_apply (hb 0 (by simpa using hε)),
      map_zero]
    exact coefficient_eq_zero (h0 t) rfl _
  refine ⟨_, hε, hb, fun q hq => (contDiffAt_discMap hr hr1 hJ
    (hb _ (mem_ball_zero_iff.1 hq.2))).contDiffWithinAt, fun t => ⟨?_, ?_⟩⟩
  · rw [discMap, hM0, map_zero]
    rfl
  · have h1 := ((contDiffAt_fibreMul_coefficient hr hr1 hJ (q := (t, 0)) (hb 0 (by
      simpa using hε))).comp (0 : Param W × Lp W 4 (volume : Measure ℂ))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    refine (h1.hasFDerivAt.clm_apply (velocity W).hasFDerivAt).congr_fderiv ?_
    rw [Function.comp_apply, hM0, map_zero, map_zero, map_zero]
    simp

/-- The right side of the equation, almost everywhere. -/
theorem coeFn_discMap (hg : IsSmoothFibreFamily (fun z => coefficient J (retract z)) r)
    {x : Param W × Lp W 4 (volume : Measure ℂ)} (hx : ‖argument W x‖ < r) :
    ∀ᵐ z, discMap J x z = coefficient J (retract z) (x.1, potential x.2 z)
      ((closedBall (0 : ℂ) 3).indicator (fun _ => x.1.2.2.2) z + potentialDeriv x.2 z) := by
  filter_upwards [coeFn_fibreMul (μ := volume) (p := 4)
      (fibreMap (fun z => coefficient J (retract z)) (argument W x)) (velocity W x),
    Lp.coeFn_add (discConstant W x.1.2.2.2) (potentialDeriv x.2),
    coeFn_discConstant x.1.2.2.2] with z h1 h2 h3
  rw [discMap, h1, hg.fibreMap_apply hx, argument_apply, velocity_apply, h2, Pi.add_apply, h3]

omit [FiniteDimensional ℝ W] in
theorem coefficient_of_one_le {ζ : ℂ} {x : Param W × W} (h : 1 ≤ ‖ζ + x.1.2.1‖) :
    coefficient J ζ x = 0 := by
  rw [coefficient, bump.zero_of_le_dist (by rwa [dist_zero_right]), zero_smul]

/-- The translates of a solution solve the equation for other times. -/
theorem discMap_translate (hg : IsSmoothFibreFamily (fun z => coefficient J (retract z)) r)
    {ρ : ℝ} {t : ℂ} {p v : W} {f : Lp W 4 (volume : Measure ℂ)} (ht : ‖t‖ ≤ 1)
    (h1 : ‖argument W ((ρ, 0, p, v), f)‖ < r)
    (h2 : ‖argument W ((ρ, t, p, v), translate t f)‖ < r)
    (hf : discMap J ((ρ, 0, p, v), f) = f) :
    discMap J ((ρ, t, p, v), translate t f) = translate t f := by
  refine Lp.ext ?_
  have h3 := coeFn_discMap hg h1
  rw [hf] at h3
  filter_upwards [coeFn_discMap hg h2, coeFn_translate t f,
    coeFn_translate t (potentialDeriv f),
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae h3] with z e1 e2 e3 e4
  rw [e1, e2, e4]
  simp only [potential_translate, potentialDeriv_translate, e3]
  rcases le_or_gt ‖z + t‖ 1 with h | h
  · have hz : ‖z‖ ≤ 3 := by
      linarith [norm_sub_le (z + t) t, congrArg norm (add_sub_cancel_right z t)]
    have hzt : ‖z + t‖ ≤ 3 := by linarith
    rw [retract_of_norm_le hz, retract_of_norm_le hzt,
      indicator_of_mem (mem_closedBall_zero_iff.2 hz),
      indicator_of_mem (mem_closedBall_zero_iff.2 hzt)]
    simp only [coefficient, add_zero]
  · have e5 : 1 ≤ ‖retract (z + t) + 0‖ := by
      rw [add_zero]
      rcases le_total ‖z + t‖ 3 with h' | h'
      · rw [retract_of_norm_le h']
        exact h.le
      · rw [norm_retract_of_le h']
        norm_num
    have e6 : 1 ≤ ‖retract z + t‖ := by
      rcases le_total ‖z‖ 3 with h' | h'
      · rw [retract_of_norm_le h']
        exact h.le
      · have := norm_sub_le (retract z + t) t
        rw [add_sub_cancel_right, norm_retract_of_le h'] at this
        linarith
    rw [coefficient_of_one_le (x := ((ρ, t, p, v), potential f (z + t))) e6,
      coefficient_of_one_le (x := ((ρ, 0, p, v), potential f (z + t))) e5]
    rfl

end HolomorphicDisc
