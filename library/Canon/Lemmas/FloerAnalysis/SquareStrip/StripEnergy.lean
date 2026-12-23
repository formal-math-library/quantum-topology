/-
The energy of solutions on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneDense
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.FloerAnalysis.SquareStrip.TestMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BackwardPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideBounds
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# The energy of solutions on a strip

The adjoint of the Green operator on a wide strip solves the equation `-d/dt a - i d/ds a + m a = f`
on functions that are real on the edges. The equation bounds all derivatives of `a`. So the Green
operator is bounded at a path if the products of this path with smooth functions are bounded by the
derivatives of these.

## Main results

* `FloerAnalysis.dense_adjoint_timeGreen`: smooth solutions.
* `FloerAnalysis.IsStripTest.sqrt_integral_le`: their derivatives, also after a cut in the time.
* `FloerAnalysis.exists_norm_timeGreen_le`: **products with smooth functions**.
-/

open Complex ContinuousLinearMap MeasureTheory FurtherProofs.InstantonKnot Set
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

/-- The derivative in the time is orthogonal to the values of a static operator. -/
private theorem inner_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G : H →L[ℝ] H} (hG : G.toLinearMap.IsSymmetric) {u u' y : SquarePaths H}
    (h : IsTimeDeriv u u') (hy : G.compLpL 2 volume y = u) : ⟪u', y⟫ = 0 := by
  have h1 := isTimeDeriv_timeGreen hG (u' + y)
  rw [h.timeGreen_eq hG hy] at h1
  have h2 := h1.unique h
  have h3 := inner_sub_staticInverse hG (u' + y)
  have h4 : y = staticInverse G (u' + y) := add_left_cancel (sub_eq_iff_eq_add.1 h2)
  rwa [h2, ← h4] at h3

/-- Values of the adjoint of a Green operator. -/
private theorem adjoint_timeGreen_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G : H →L[ℝ] H} (hG : G.toLinearMap.IsSymmetric) {u u' y : SquarePaths H}
    (h : IsTimeDeriv u u') (hy : G.compLpL 2 volume y = u) :
    adjoint (timeGreen G) (y - u') = u := ext_inner_right ℝ fun f => by
  have h1 := h.inner_add (isTimeDeriv_timeGreen hG f)
  have h2 : ⟪y, timeGreen G f⟫ = ⟪u, staticInverse G f⟫ := by
    rw [timeGreen_apply hG, ← inner_compLpL hG, hy]
  rw [inner_sub_right] at h1
  rw [adjoint_inner_left, inner_sub_left, h2]
  linarith

variable {d : ℕ} {α β σ k : ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)} {θ : ℝ → ℝ}
  {u f : SquarePaths (IntervalFunctions d α β)}

/-- **The adjoint of the Green operator** on the strip has smooth values, on a dense set. -/
theorem dense_adjoint_timeGreen (hαβ : α < β) : Dense {f : SquarePaths (IntervalFunctions d α β) |
    ∃ a : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a ∧
      IsPlanePath a (adjoint (timeGreen (intervalInverse α β)) f) ∧
      IsPlanePath (fun z => (-1 : ℝ) • fderiv ℝ a z I +
        ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)) f} := by
  refine (backwardPath.surjective.denseRange.dense_image backwardPath.continuous
    (dense_isStripTest hαβ)).mono ?_
  rintro _ ⟨x, ⟨a, ha, hx⟩, rfl⟩
  let a' (z : ℂ) := a (conj z)
  have h1 (z v : ℂ) : fderiv ℝ a' z v = fderiv ℝ a (conj z) (conj v) :=
    congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin d) => L v)
      ((ha.contDiff.differentiable (by simp) (conj z)).hasFDerivAt.comp z
        conjCLE.hasFDerivAt).fderiv
  have ha' : IsStripTest α β a' := ⟨ha.contDiff.comp conjCLE.contDiff,
    ha.hasCompactSupport.comp_homeomorph conjCLE.toHomeomorph, fun t => ha.left (-t),
      fun t => ha.right (-t)⟩
  obtain ⟨u, u', y, hu, hu', hy, h, hG⟩ := ha'.exists_path hαβ
  have h2 : IsPlanePath (fun z => (-1 : ℝ) • fderiv ℝ a' z I +
      ((intervalMass α β : ℂ) • a' z - I • fderiv ℝ a' z 1)) (backwardPath x) := by
    filter_upwards [coeFn_backwardPath x,
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hx] with t k1 k2
    rw [k1]
    filter_upwards [k2] with s k3
    rw [k3, h1, h1, conj_I, map_neg, neg_smul, one_smul, neg_neg, map_one (starRingEnd ℂ)]
    rfl
  have h3 : backwardPath x = y - u' := h2.unique (by
    filter_upwards [hu', hy, Lp.coeFn_sub y u'] with t k1 k2 k3
    rw [k3, Pi.sub_apply]
    filter_upwards [k1, k2, Lp.coeFn_sub (y t) (u' t)] with s k4 k5 k6
    rw [k6, Pi.sub_apply, k4, k5, neg_smul, one_smul, neg_add_eq_sub])
  refine ⟨a', ha', ?_, h2⟩
  rw [h3, adjoint_timeGreen_apply (isSymmetric_intervalInverse hαβ subset_rfl) h hG]
  exact hu

/-- The derivative of a function that is cut off in the time. -/
private theorem norm_fderiv_smul_sq_le {a : ℂ → EuclideanSpace ℂ (Fin d)} (ha : ContDiff ℝ ∞ a)
    (hθ : ContDiff ℝ ∞ θ) {z : ℂ} (hθ1 : |θ z.im| ≤ 1) (hk : |deriv θ z.im| ≤ k) (m : ℝ) :
    ‖θ z.im • a z‖ ^ 2 + ‖fderiv ℝ (fun z => θ z.im • a z) z‖ ^ 2 ≤
      (1 + 6 * m ^ 2 + 3 * k ^ 2) * ‖a z‖ ^ 2 + 3 * ‖fderiv ℝ a z I‖ ^ 2 +
        6 * ‖(m : ℂ) • a z - I • fderiv ℝ a z 1‖ ^ 2 := by
  have h1 : HasFDerivAt (fun z => θ z.im • a z)
      (θ z.im • fderiv ℝ a z + (deriv θ z.im • imCLM).smulRight (a z)) z := by
    have h2 := ((hθ.differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt)
    exact h2.smul (ha.differentiable (by simp) z).hasFDerivAt
  have h2 : ‖fderiv ℝ (fun z => θ z.im • a z) z‖ ≤
      ‖fderiv ℝ a z 1‖ + ‖fderiv ℝ a z I‖ + k * ‖a z‖ := by
    rw [h1.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hθ1).trans ?_)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      have h3 : fderiv ℝ a z w = w.re • fderiv ℝ a z 1 + w.im • fderiv ℝ a z I := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        exact Complex.ext (by simp) (by simp)
      rw [h3, add_mul]
      refine norm_add_le_of_le ?_ ?_
      · rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (abs_re_le_norm w) (norm_nonneg _)
      · rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (abs_im_le_norm w) (norm_nonneg _)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_smul_le _ _).trans ?_
      rw [imCLM_norm, mul_one]
      exact hk
  have h3 : ‖θ z.im • a z‖ ≤ ‖a z‖ :=
    (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hθ1)
  have h4 : ‖fderiv ℝ a z 1‖ ≤ |m| * ‖a z‖ + ‖(m : ℂ) • a z - I • fderiv ℝ a z 1‖ := by
    have h5 : ‖fderiv ℝ a z 1‖ = ‖I • fderiv ℝ a z 1‖ := by rw [norm_smul, norm_I, one_mul]
    have h6 : |m| * ‖a z‖ = ‖(m : ℂ) • a z‖ := by rw [norm_smul, norm_real, Real.norm_eq_abs]
    rw [h5, h6]
    exact norm_le_norm_add_norm_sub _ _
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h7 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  generalize ‖(m : ℂ) • a z - I • fderiv ℝ a z 1‖ = y at h7 ⊢
  generalize ‖fderiv ℝ a z 1‖ = s at h5 h7
  generalize ‖fderiv ℝ a z I‖ = t at h5 ⊢
  have h8 : (s + t + k * ‖a z‖) ^ 2 ≤ 3 * (s ^ 2 + t ^ 2 + (k * ‖a z‖) ^ 2) := by
    linarith [sq_nonneg (s - t), sq_nonneg (s - k * ‖a z‖), sq_nonneg (t - k * ‖a z‖)]
  have h9 : (|m| * ‖a z‖ + y) ^ 2 ≤ 2 * (m ^ 2 * ‖a z‖ ^ 2 + y ^ 2) := by
    rw [← sq_abs m]
    linarith [sq_nonneg (|m| * ‖a z‖ - y)]
  linarith

/-- **The energy of functions on the strip** that are cut off in the time. -/
theorem IsStripTest.sqrt_integral_le (ha : IsStripTest α β a) (hαβ : α < β) (hσ : σ * σ = 1)
    (hu : IsPlanePath a u) (hf : IsPlanePath (fun z => σ • fderiv ℝ a z I +
      ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)) f) (hθ : ContDiff ℝ ∞ θ)
    (hθ1 : ∀ t, |θ t| ≤ 1) (hk : ∀ t, |deriv θ t| ≤ k) :
    √(∫ z in {z : ℂ | z.re ∈ Icc α β},
      (‖θ z.im • a z‖ ^ 2 + ‖fderiv ℝ (fun z => θ z.im • a z) z‖ ^ 2)) ≤
        3 * (1 + k + |intervalMass α β|) * (‖f‖ + ‖u‖) := by
  have hk0 : 0 ≤ k := (abs_nonneg _).trans (hk 0)
  set m := intervalMass α β
  obtain ⟨v, u', y, hv, hu', hy, hd, hG⟩ := ha.exists_path hαβ
  have hs := isSymmetric_intervalInverse (d := d) hαβ subset_rfl
  have ha0 : Continuous (fderiv ℝ a) := ha.contDiff.continuous_fderiv (by simp)
  have ha1 := ha.contDiff.continuous
  have hdc (z : ℂ) : Continuous fun w => fderiv ℝ a w z := ha0.clm_apply continuous_const
  have hds : HasCompactSupport (fderiv ℝ a) := ha.hasCompactSupport.fderiv ℝ
  -- the norms
  have e1 : ‖f‖ ^ 2 = ‖u'‖ ^ 2 + ‖y‖ ^ 2 := by
    have k1 := hf.norm_sq_eq (by fun_prop)
    have k2 : IsPlanePath (fun z => σ • fderiv ℝ a z I + ((m : ℂ) • a z - I • fderiv ℝ a z 1))
        (σ • u' + y) := by
      filter_upwards [hu', hy, Lp.coeFn_add (σ • u') y, Lp.coeFn_smul σ u'] with t g1 g2 g3 g4
      rw [g3, Pi.add_apply, g4, Pi.smul_apply]
      filter_upwards [g1, g2, Lp.coeFn_add (σ • u' t) (y t), Lp.coeFn_smul σ (u' t)]
        with s g5 g6 g7 g8
      rw [g7, Pi.add_apply, g8, Pi.smul_apply, g5, g6]
    rw [k1, ← k2.norm_sq_eq (by fun_prop), norm_add_sq_real, real_inner_smul_left,
      inner_eq_zero hs hd hG, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq σ, hσ]
    ring
  have e2 := hu.norm_sq_eq ha1.aestronglyMeasurable
  have e3 := hu'.norm_sq_eq (hdc I).aestronglyMeasurable
  have e4 := hy.norm_sq_eq (by fun_prop)
  have hint {g : ℂ → EuclideanSpace ℂ (Fin d)} (hg : Continuous g) (hgs : HasCompactSupport g) :
      IntegrableOn (fun z => ‖g z‖ ^ 2) {z : ℂ | z.re ∈ Icc α β} :=
    ((hg.norm.pow 2).integrable_of_hasCompactSupport
      (hgs.mono fun z hz h0 => hz (by simp [show g z = 0 from h0]))).integrableOn
  have i1 := hint ha1 ha.hasCompactSupport
  have i2 := hint (hdc I) (hds.mono fun z hz h0 => hz (by simp [show fderiv ℝ a z = 0 from h0]))
  have i3 := hint (g := fun z => (m : ℂ) • a z - I • fderiv ℝ a z 1) (by fun_prop)
    (ha.hasCompactSupport.mono' fun z hz => by
      by_contra h0
      simp [fderiv_of_notMem_tsupport ℝ h0, image_eq_zero_of_notMem_tsupport h0] at hz)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  refine (integral_mono_of_nonneg (.of_forall fun z => by positivity)
    (((i1.const_mul (1 + 6 * m ^ 2 + 3 * k ^ 2)).add (i2.const_mul 3)).add (i3.const_mul 6))
    (.of_forall fun z => norm_fderiv_smul_sq_le ha.contDiff hθ (hθ1 _) (hk _) m)).trans ?_
  have h1 : ∫ z in {z : ℂ | z.re ∈ Icc α β}, ((1 + 6 * m ^ 2 + 3 * k ^ 2) * ‖a z‖ ^ 2 +
      3 * ‖fderiv ℝ a z I‖ ^ 2 + 6 * ‖(m : ℂ) • a z - I • fderiv ℝ a z 1‖ ^ 2) =
        (1 + 6 * m ^ 2 + 3 * k ^ 2) * ‖u‖ ^ 2 + 3 * ‖u'‖ ^ 2 + 6 * ‖y‖ ^ 2 := by
    have h2 : IntegrableOn (fun z => (1 + 6 * m ^ 2 + 3 * k ^ 2) * ‖a z‖ ^ 2 +
      3 * ‖fderiv ℝ a z I‖ ^ 2) {z : ℂ | z.re ∈ Icc α β} := (i1.const_mul _).add (i2.const_mul 3)
    rw [integral_add h2 (i3.const_mul 6), integral_add (i1.const_mul _) (i2.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul, e2, e3, e4]
  refine h1.trans_le ?_
  have h2 : 0 ≤ ‖f‖ * ‖u‖ := by positivity
  rw [← sq_abs m]
  have h3 := abs_nonneg m
  nlinarith [sq_nonneg ‖u'‖, mul_nonneg hk0 h3, sq_nonneg ‖f‖, sq_nonneg ‖u‖]

/-- **Products with smooth functions.** If the products of a path with smooth functions are bounded
by the energy of these, also after a cut in the time, then the Green operator is bounded at the
path. -/
theorem exists_norm_timeGreen_le (d : ℕ) (hαβ : α < β) (k : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {e : SquarePaths (IntervalFunctions d α β)} {θ : ℝ → ℝ} {ε : ℝ}, 0 ≤ ε →
      ContDiff ℝ ∞ θ → (∀ t, |θ t| ≤ 1) → (∀ t, |deriv θ t| ≤ k) →
      (∀ a x, IsStripTest α β a → IsPlanePath a x → ⟪e, x⟫ ≤
        ε * √(∫ z in {z : ℂ | z.re ∈ Icc α β},
          (‖θ z.im • a z‖ ^ 2 + ‖fderiv ℝ (fun z => θ z.im • a z) z‖ ^ 2))) →
      ‖timeGreen (intervalInverse α β) e‖ ≤ C * ε := by
  let R : SquarePaths (IntervalFunctions d α β) →L[ℝ] SquarePaths (IntervalFunctions d α β) :=
    timeGreen (intervalInverse α β)
  obtain ⟨C, hC⟩ : ∃ C, C = 3 * (1 + |k| + |intervalMass α β|) * (1 + ‖adjoint R‖) := ⟨_, rfl⟩
  refine ⟨C, hC ▸ by positivity, fun {e θ ε} hε hθ hθ1 hk he => ?_⟩
  have h1 (f : SquarePaths (IntervalFunctions d α β)) : ⟪e, adjoint R f⟫ ≤ C * ε * ‖f‖ := by
    refine (dense_adjoint_timeGreen hαβ).induction (P := fun f => ⟪e, adjoint R f⟫ ≤ C * ε * ‖f‖) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) f
    rintro f ⟨a, ha, hu, hf⟩
    refine (he a _ ha hu).trans ?_
    rw [mul_comm C, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((ha.sqrt_integral_le hαβ (by norm_num) hu hf hθ hθ1
      fun t => (hk t).trans (le_abs_self k)).trans ?_) hε
    rw [hC, mul_assoc _ (1 + ‖adjoint R‖), add_mul, one_mul]
    gcongr
    exact (adjoint R).le_opNorm f
  have h2 := h1 (R e)
  rw [adjoint_inner_right, real_inner_self_eq_norm_sq, sq] at h2
  by_contra! h3
  exact h2.not_gt (mul_lt_mul_of_pos_right h3 ((mul_nonneg (hC ▸ by positivity) hε).trans_lt h3))

end FloerAnalysis
