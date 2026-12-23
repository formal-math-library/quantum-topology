/-
Tests for one-parameter unitary groups and their generators.
-/
import Canon.Analysis.UnitaryGroup
import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.UnitaryGroup.SchrodingerGenerator
import Canon.Lemmas.Analysis.UnitaryGroup.Stone
import Canon.Lemmas.Supplements.BoundedGenerator
import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for unitary groups

* the group `exp (i a t)` of a number `a`, whose generator is multiplication by `a`;
* the group `exp (i t A)` of a bounded self-adjoint operator `A`, whose generator is `A`;
* families missing one law each are no unitary groups;
* every member is unitary, with inverse the member of the opposite time;
* generators are densely defined and symmetric;
* the position and momentum groups of `L²(ℝ^I)` are unitary groups, the former not continuous in
  the operator norm;
* on `L²(ℝ)` the generator of multiplication by `exp (i t x)` is multiplication by `x`.
-/

noncomputable section

open scoped InnerProductSpace
open MeasureTheory Filter

namespace UnitaryGroup.Sanity

open Complex

/-- Multiplication by `exp (i a t)` is a unitary group. -/
theorem unitaryGroup_scalar (a : ℝ) :
    UnitaryGroup (fun t : ℝ => exp ((a * t : ℝ) * I) • (1 : ℂ →L[ℂ] ℂ)) where
  map_zero := by simp
  map_add s t := by
    ext
    simp only [smul_apply, mul_apply_eq_comp, one_apply_eq_self, smul_eq_mul,
      mul_one, ← exp_add]
    push_cast
    ring_nf
  norm_map t x := by
    simp only [smul_apply, one_apply_eq_self, norm_smul, norm_exp_ofReal_mul_I, one_mul]
  continuous x := by
    fun_prop

/-- The generator of `exp (i a t)` is multiplication by `a`, on the whole line. -/
theorem generator_scalar (a : ℝ) :
    (generator (fun t : ℝ => exp ((a * t : ℝ) * I) • (1 : ℂ →L[ℂ] ℂ))).domain = ⊤ ∧
      ∀ x, generator (fun t : ℝ => exp ((a * t : ℝ) * I) • (1 : ℂ →L[ℂ] ℂ)) x = (a : ℂ) * (x : ℂ) := by
  have hd : ∀ z : ℂ, HasDerivAt (fun t : ℝ => (exp ((a * t : ℝ) * I) • (1 : ℂ →L[ℂ] ℂ)) z)
      (I * a * z) 0 := by
    intro z
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul a).ofReal_comp.mul_const I).cexp).mul_const z
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  refine ⟨Submodule.eq_top_iff'.2 fun z => (hd z).differentiableAt, fun x => ?_⟩
  change -I • deriv (fun t : ℝ => (exp ((a * t : ℝ) * I) • (1 : ℂ →L[ℂ] ℂ)) (x : ℂ)) 0 = _
  rw [(hd x).deriv, smul_eq_mul, ← mul_assoc, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

/-- For a bounded self-adjoint operator `A` the operators `exp (i t A)` form a unitary group, and
its generator is `A`, on the whole space. -/
theorem generator_exp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    UnitaryGroup (fun t : ℝ => NormedSpace.exp ((t * I : ℂ) • A)) ∧
      (generator fun t : ℝ => NormedSpace.exp ((t * I : ℂ) • A)) = LinearMap.toPMap A ⊤ := by
  have hd (x : H) : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t * I : ℂ) • A) x) (I • A x) 0 := by
    have h := ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hasDerivAt_exp_smul_const (I • A) (0 : ℝ))
    simpa [Function.comp_def, mul_smul] using h
  refine ⟨Supplements.unitaryGroup_exp hA, LinearPMap.ext
    (Submodule.eq_top_iff'.2 fun x => (hd x).differentiableAt) fun x hx _ => ?_⟩
  change -I • deriv (fun t : ℝ => NormedSpace.exp ((t * I : ℂ) • A) x) 0 = A x
  rw [(hd x).deriv, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

/-- The exponential `exp t` satisfies the group law and continuity, but is no isometry. -/
theorem not_unitaryGroup_exp : ¬ UnitaryGroup (fun t : ℝ => (Real.exp t : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := by
  intro h
  have := h.norm_map 1 1
  simp only [smul_apply, one_apply_eq_self, norm_smul, norm_one, mul_one,
    norm_real, Real.norm_eq_abs, Real.abs_exp] at this
  exact absurd this (Real.one_lt_exp_iff.2 one_pos).ne'

/-- The phases `exp (i t²)` are isometric and continuous but satisfy no group law. -/
theorem not_unitaryGroup_square :
    ¬ UnitaryGroup (fun t : ℝ => exp ((t ^ 2 : ℝ) * I) • (1 : ℂ →L[ℂ] ℂ)) := by
  intro h
  have e := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) (h.map_add (√(Real.pi / 2)) (√(Real.pi / 2)))
  simp only [smul_apply, mul_apply_eq_comp, one_apply_eq_self, smul_eq_mul, mul_one,
    ← exp_add] at e
  have hs : √(Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
  rw [show (√(Real.pi / 2) + √(Real.pi / 2)) ^ 2 = 2 * Real.pi by linear_combination 4 * hs, hs,
    ← add_mul, ← ofReal_add, add_halves] at e
  norm_num [exp_pi_mul_I] at e

/-- An additive character of the line which is not continuous gives no unitary group, although it
satisfies the group law and is isometric. -/
theorem exists_discontinuous_family :
    ∃ c : ℝ → ℂ, c 0 = 1 ∧ (∀ s t, c (s + t) = c s * c t) ∧ (∀ t, ‖c t‖ = 1) ∧
      ¬ UnitaryGroup (fun t => c t • (1 : ℂ →L[ℂ] ℂ)) := by
  have hne : Submodule.Quotient.mk (p := Submodule.span ℚ {(1 : ℝ)}) √2 ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    rw [Rat.smul_def, mul_one] at hq
    exact irrational_sqrt_two ⟨q, hq⟩
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℚ (ℝ ⧸ Submodule.span ℚ {(1 : ℝ)}),
      g (Submodule.Quotient.mk √2) ≠ 0 := by
    by_contra! h
    exact hne ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set q : ℝ →ₗ[ℚ] ℚ := g ∘ₗ (Submodule.span ℚ {(1 : ℝ)}).mkQ
  have hq2 : (q √2 : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hg
  have hrat : ∀ r : ℚ, q (r : ℝ) = 0 := fun r => by
    have h0 : (Submodule.span ℚ {(1 : ℝ)}).mkQ (r : ℝ) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      exact ⟨r, by rw [Rat.smul_def, mul_one]⟩
    simp only [q, LinearMap.comp_apply, h0, _root_.map_zero]
  refine ⟨fun t => exp (((Real.pi / q √2 * q t : ℝ)) * I), ?_, fun s t => ?_,
    fun t => norm_exp_ofReal_mul_I _, fun h => ?_⟩
  · simp [show q 0 = 0 from _root_.map_zero q]
  · simp only [← exp_add, _root_.map_add]
    push_cast
    ring_nf
  · have hc : Continuous fun t => exp (((Real.pi / q √2 * q t : ℝ)) * I) := by
      simpa using h.continuous 1
    have e := congrFun (Rat.denseRange_cast.equalizer hc (continuous_const (y := (1 : ℂ)))
      (funext fun r => by simp [hrat])) √2
    rw [div_mul_cancel₀ _ hq2, exp_pi_mul_I] at e
    norm_num at e

/-- Every member is unitary and its inverse is the member at the opposite time. -/
theorem mem_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → H →L[ℂ] H} (h : UnitaryGroup U) (t : ℝ) :
    U t * U (-t) = 1 ∧ U (-t) * U t = 1 ∧ U t ∈ unitary (H →L[ℂ] H) := by
  have h1 : U t * U (-t) = 1 := by rw [← h.map_add, add_neg_cancel, h.map_zero]
  have h2 : U (-t) * U t = 1 := by rw [← h.map_add, neg_add_cancel, h.map_zero]
  have h3 : ∀ x y, ⟪U t x, U t y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (LinearMap.norm_map_iff_inner_map_map (U t)).1 (h.norm_map t)
  have h4 : star (U t) = U (-t) := by
    refine (ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← h3 x (U (-t) y), ← mul_apply_eq_comp, h1, one_apply_eq_self]
  exact ⟨h1, h2, Unitary.mem_iff.2 ⟨h4.symm ▸ h2, h4.symm ▸ h1⟩⟩

/-- The generator of a unitary group on a Hilbert space is densely defined and symmetric. -/
theorem generator_symmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : ℝ → H →L[ℂ] H} (h : UnitaryGroup U) :
    Dense ((generator U).domain : Set H) ∧
      ∀ x y : (generator U).domain,
        ⟪generator U x, (y : H)⟫_ℂ = ⟪(x : H), generator U y⟫_ℂ := by
  refine ⟨h.dense_differentiable.mono fun x hx => ?_, fun x y => ?_⟩
  · obtain ⟨z, hz⟩ := hx
    exact hz.differentiableAt
  have hx : HasDerivAt (fun t => U t (x : H))
      (I • (-I • deriv (fun t => U t (x : H)) 0)) 0 := by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
    exact x.2.hasDerivAt
  have hy : HasDerivAt (fun t => U t (y : H))
      (I • (-I • deriv (fun t => U t (y : H)) 0)) 0 := by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
    exact y.2.hasDerivAt
  exact h.inner_deriv_symm hx hy

/-- On `L²(ℝ^I)` the generator of the multiplications by `exp (i t x_i)` is multiplication by
`x_i`, on the functions `f` for which `x_i f` and `x_i² f` are square integrable. -/
theorem generator_positionGroup {I : Type*} [Fintype I] (i : I)
    {f a b : Schrodinger.L2 I}
    (ha : (a : (I → ℝ) → ℂ) =ᵐ[volume] fun x => (x i : ℂ) * f x)
    (hb : (b : (I → ℝ) → ℂ) =ᵐ[volume] fun x => (x i : ℂ) ^ 2 * f x) :
    ∃ h : f ∈ (generator (Schrodinger.positionGroup i)).domain,
      generator (Schrodinger.positionGroup i) ⟨f, h⟩ = a := by
  have hd := Schrodinger.hasDerivAt_phase (φ := ⟨fun x => x i, by fun_prop⟩) (f := f)
    (a := Complex.I • a) (b := b) (by
      filter_upwards [Lp.coeFn_smul Complex.I a, ha] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, ContinuousMap.coe_mk, mul_assoc])
    (by simpa using hb)
  refine ⟨hd.differentiableAt, ?_⟩
  change -Complex.I • deriv (fun t => Schrodinger.positionGroup i t f) 0 = a
  rw [show deriv (fun t => Schrodinger.positionGroup i t f) 0 = Complex.I • a from hd.deriv,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- The position and the momentum groups on `L²(ℝ^I)`, with unbounded generators, are unitary
groups. -/
theorem unitaryGroup_position_momentum {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    UnitaryGroup (Schrodinger.positionGroup i) ∧ UnitaryGroup (Schrodinger.momentumGroup i) :=
  ⟨Schrodinger.unitaryGroup_positionGroup i, Schrodinger.unitaryGroup_momentumGroup i⟩

/-- A nonzero time moves some function by at least its norm under the position group. -/
theorem one_le_norm_positionGroup_sub_one {I : Type*} [Fintype I] (i : I) {t : ℝ} (ht : t ≠ 0) :
    1 ≤ ‖Schrodinger.positionGroup i t - 1‖ := by
  set r : ℝ := Real.pi / (2 * |t|) with hr
  have hr0 : 0 < r := by positivity
  set E : Set (I → ℝ) := Metric.closedBall (fun _ => Real.pi / t) r with hE
  have hEm : MeasurableSet E := measurableSet_closedBall
  set f : Schrodinger.L2 I :=
    indicatorConstLp 2 hEm measure_closedBall_lt_top.ne (1 : ℂ) with hf
  have hf0 : 0 < ‖f‖ := by
    rw [hf, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ hr0).ne'
      measure_closedBall_lt_top.ne) _
  have key : ‖f‖ ≤ ‖(Schrodinger.positionGroup i t - 1) f‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (Schrodinger.positionGroup i t f) f,
      Schrodinger.coeFn_phase ⟨fun x => t * x i, by fun_prop⟩ f,
      indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := measure_closedBall_lt_top.ne)
        (c := (1 : ℂ))] with x h1 h2 h3
    rw [sub_apply, one_apply_eq_self, h1, Pi.sub_apply, Schrodinger.positionGroup, h2, hf, h3]
    by_cases hx : x ∈ E
    · have hd : |x i - Real.pi / t| ≤ r :=
        (Real.dist_eq _ _).symm.trans_le ((dist_le_pi_dist x _ i).trans hx)
      have hc : Real.cos (t * x i) ≤ 0 := by
        have hmul : |t * x i - Real.pi| ≤ Real.pi / 2 := by
          rw [show t * x i - Real.pi = t * (x i - Real.pi / t) by field_simp, abs_mul]
          calc |t| * |x i - Real.pi / t| ≤ |t| * r := by gcongr
            _ = Real.pi / 2 := by rw [hr]; field_simp
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [(abs_le.1 hmul).1])
          (by linarith [(abs_le.1 hmul).2])
      simp only [Set.indicator_of_mem hx, norm_one, mul_one, ContinuousMap.coe_mk]
      have h4 := Complex.abs_re_le_norm (exp ((t * x i : ℝ) * Complex.I) - 1)
      rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re] at h4
      rw [abs_of_nonpos (by linarith)] at h4
      linarith
    · simp [Set.indicator_of_notMem hx]
  have h5 := key.trans (ContinuousLinearMap.le_opNorm _ f)
  nlinarith

/-- Strong continuity is all that is asked: the position group is not continuous in norm. -/
theorem not_continuous_positionGroup {I : Type*} [Fintype I] (i : I) :
    ¬Continuous fun t => Schrodinger.positionGroup i t := fun h => by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (h.continuousAt (x := (0 : ℝ))) 1 one_pos
  have h0 := hd (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [dist_eq_norm, (Schrodinger.unitaryGroup_positionGroup i).map_zero] at h0
  exact absurd (one_le_norm_positionGroup_sub_one i (half_pos hδ).ne') (not_le.2 h0)

end UnitaryGroup.Sanity

end
