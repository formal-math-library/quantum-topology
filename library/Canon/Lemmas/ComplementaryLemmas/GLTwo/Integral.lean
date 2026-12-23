import Canon.Lemmas.ComplementaryLemmas.GLTwo.Balls
import Mathlib.MeasureTheory.Group.Integral

/-!
# Haar integrals of locally constant functions on a non-archimedean local field

Scaling, `∫ φ(cx) dx = |c|⁻¹ ∫ φ(x) dx`, and inversion, `∫ |x|⁻² φ(-x⁻¹) dx = ∫ φ(x) dx` for
locally constant `φ` with compact support that vanish at `0`.
-/

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField
open scoped NNReal ENNReal Pointwise

noncomputable section

namespace ComplementaryLemmas.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- Balls are measurable. -/
theorem measurableSet_ball (a : Fˣ) : MeasurableSet (ball a : Set F) :=
  (isOpen_ball a).measurableSet

omit [BorelSpace F] in
/-- Balls have finite Haar measure. -/
theorem measure_ball_ne_top (a : Fˣ) : μ (ball a : Set F) ≠ ∞ :=
  (isCompact_ball a).measure_lt_top.ne

omit [BorelSpace F] in
/-- Balls have positive Haar measure. -/
theorem measureReal_ball_pos (a : Fˣ) : 0 < μ.real (ball a : Set F) :=
  ENNReal.toReal_pos ((isOpen_ball a).measure_pos _ ⟨0, zero_mem _⟩).ne' (measure_ball_ne_top μ a)

/-- The integral of the indicator of a coset of an open compact subgroup. -/
theorem integral_indicator_sub {L : AddSubgroup F} (hL : MeasurableSet (L : Set F)) (y : F) :
    ∫ x, (L : Set F).indicator (1 : F → ℂ) (x - y) ∂μ = μ.real L := by
  rw [integral_sub_right_eq_self (fun x => (L : Set F).indicator (1 : F → ℂ) x) y,
    integral_indicator hL, Pi.one_def, setIntegral_const, Complex.real_smul, mul_one]

/-- The indicator of a coset of a subgroup of finite measure is integrable. -/
theorem integrable_indicator_sub {L : AddSubgroup F} (hL : MeasurableSet (L : Set F))
    (hL' : μ (L : Set F) ≠ ∞) (y : F) :
    Integrable (fun x => (L : Set F).indicator (1 : F → ℂ) (x - y)) μ :=
  ((integrable_indicator_iff hL).2 (integrableOn_const hL')).comp_sub_right y

variable {M L : AddSubgroup F} [Fintype (M ⧸ L.addSubgroupOf M)] {φ : F → ℂ}

/-- A function that vanishes off `M` and is invariant under the open subgroup `L` of finite
measure is integrable. -/
theorem integrable_of_invariant (hLm : MeasurableSet (L : Set F)) (hL' : μ (L : Set F) ≠ ∞)
    (hL : ∀ x, ∀ v ∈ L, φ (x + v) = φ x) (hM : ∀ x ∉ M, φ x = 0) : Integrable φ μ := by
  rw [funext (eq_sum_cosets hL hM)]
  exact integrable_finsetSum _ fun q _ => (integrable_indicator_sub μ hLm hL' _).const_mul _

/-- The integral of such a function is a finite sum. -/
theorem integral_eq_sum (hLm : MeasurableSet (L : Set F)) (hL' : μ (L : Set F) ≠ ∞)
    (hL : ∀ x, ∀ v ∈ L, φ (x + v) = φ x) (hM : ∀ x ∉ M, φ x = 0) :
    ∫ x, φ x ∂μ = (∑ q : M ⧸ L.addSubgroupOf M, φ (q.out : M)) * μ.real L := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x => eq_sum_cosets hL hM x),
    integral_finsetSum _ fun q _ => (integrable_indicator_sub μ hLm hL' _).const_mul _,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, integral_indicator_sub μ hLm]

variable [μ.Regular]

omit [Fintype (M ⧸ L.addSubgroupOf M)] in
/-- `d(cx) = |c| dx`. -/
theorem map_mul_left_eq (c : Fˣ) :
    Measure.map (Homeomorph.mulLeft₀ (c : F) c.ne_zero).toMeasurableEquiv μ =
      ((normalizedAbsValue F (c : F))⁻¹ : ℝ≥0) • μ := by
  ext S hS
  rw [MeasurableEquiv.map_apply, Measure.smul_apply]
  have e : (Homeomorph.mulLeft₀ (c : F) c.ne_zero).toMeasurableEquiv ⁻¹' S = c⁻¹ • S := by
    ext x
    change (c : F) * x ∈ S ↔ _
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, Units.smul_def, smul_eq_mul]
  rw [e, ← distribHaarChar_mul, map_inv, distribHaarChar_eq_normalizedAbsValue]
  rfl

/-- `∫ φ(cx) dx = |c|⁻¹ ∫ φ(x) dx`. -/
theorem integral_comp_mul_left (c : Fˣ) (φ : F → ℂ) :
    ∫ x, φ (c * x) ∂μ = ((normalizedAbsValue F (c : F) : ℝ) : ℂ)⁻¹ * ∫ x, φ x ∂μ := by
  have := integral_map_equiv (μ := μ) (Homeomorph.mulLeft₀ (c : F) c.ne_zero).toMeasurableEquiv φ
  rw [map_mul_left_eq, integral_smul_nnreal_measure] at this
  refine this.symm.trans ?_
  rw [NNReal.smul_def, NNReal.coe_inv, Complex.real_smul, Complex.ofReal_inv]

omit [MeasurableSpace F] [BorelSpace F] in
/-- Inversion carries the ball `y + {|v| ≤ |a|}`, `|a| < |y|`, to a ball, up to a sign: the
indicator function of one at `-x⁻¹` is that of the other at `x`, and `|x| = |y|⁻¹` there. -/
theorem inversion_indicator {a y : Fˣ}
    (h : normalizedAbsValue F (a : F) < normalizedAbsValue F (y : F)) (x : F) :
    ((normalizedAbsValue F x : ℝ) : ℂ)⁻¹ ^ 2 * (ball a : Set F).indicator 1 (-x⁻¹ - y) =
      ((normalizedAbsValue F (y : F) : ℝ) : ℂ) ^ 2 *
        (ball (a * y⁻¹ * y⁻¹) : Set F).indicator 1 (x - -(y : F)⁻¹) := by
  have hy := normalizedAbsValue_unit_pos y
  have hb : normalizedAbsValue F ((a * y⁻¹ * y⁻¹ : Fˣ) : F) =
      normalizedAbsValue F (a : F) * (normalizedAbsValue F (y : F))⁻¹ ^ 2 := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀,
      mul_assoc, ← pow_two]
  have hb' :
      normalizedAbsValue F ((a * y⁻¹ * y⁻¹ : Fˣ) : F) < (normalizedAbsValue F (y : F))⁻¹ := by
    rw [hb, pow_two, ← mul_assoc]
    refine mul_lt_of_lt_one_left (inv_pos.2 hy) ?_
    rwa [← div_eq_mul_inv, div_lt_one hy]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, NNReal.coe_zero, Complex.ofReal_zero, inv_zero, zero_pow two_ne_zero, zero_mul,
      Set.indicator_of_notMem, mul_zero]
    rw [SetLike.mem_coe, mem_ball, zero_sub, neg_neg, map_inv₀, not_le]
    exact hb'
  have hx' : 0 < normalizedAbsValue F x := normalizedAbsValue_unit_pos (Units.mk0 x hx)
  have key : normalizedAbsValue F (-x⁻¹ - y) =
      normalizedAbsValue F (y : F) * normalizedAbsValue F (x - -(y : F)⁻¹) *
        (normalizedAbsValue F x)⁻¹ := by
    rw [← map_inv₀, ← map_mul, ← map_mul, ← Valuation.map_neg]
    congr 1
    have := y.ne_zero
    field_simp
    ring
  by_cases h1 : -x⁻¹ - y ∈ ball a
  · have h2 : normalizedAbsValue F x = (normalizedAbsValue F (y : F))⁻¹ := by
      have := Valuation.map_add_eq_of_lt_right (normalizedAbsValue F) ((mem_ball.1 h1).trans_lt h)
      rw [sub_add_cancel, Valuation.map_neg, map_inv₀] at this
      rw [← this, inv_inv]
    have h3 : x - -(y : F)⁻¹ ∈ ball (a * y⁻¹ * y⁻¹) := by
      rw [mem_ball, hb]
      rw [mem_ball, key, h2, inv_inv] at h1
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hy 2)]
      calc _ = _ := by ring
        _ ≤ _ := h1
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h3, h2, NNReal.coe_inv, Complex.ofReal_inv,
      inv_inv]
    rfl
  · have h3 : x - -(y : F)⁻¹ ∉ ball (a * y⁻¹ * y⁻¹) := by
      intro h3
      have h2 : normalizedAbsValue F x = (normalizedAbsValue F (y : F))⁻¹ := by
        have := Valuation.map_add_eq_of_lt_right (normalizedAbsValue F)
          (x := x - -(y : F)⁻¹) (y := -(y : F)⁻¹)
          ((mem_ball.1 h3).trans_lt (by rwa [Valuation.map_neg, map_inv₀]))
        rwa [sub_add_cancel, Valuation.map_neg, map_inv₀] at this
      refine h1 ?_
      rw [mem_ball, key, h2, inv_inv]
      rw [mem_ball, hb, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hy 2)] at h3
      calc _ = _ := by ring
        _ ≤ _ := h3
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h3, mul_zero, mul_zero]

/-- The measure of a scaled ball. -/
theorem measureReal_ball_mul (a c : Fˣ) :
    μ.real (ball (a * c) : Set F) = normalizedAbsValue F (c : F) * μ.real (ball a : Set F) := by
  have h : (ball (a * c) : Set F) = c • (ball a : Set F) := by
    rw [coe_ball, coe_ball, smul_smul, mul_comm]
  rw [h, Measure.real, ← distribHaarChar_mul, distribHaarChar_eq_normalizedAbsValue,
    ENNReal.toReal_mul, ENNReal.coe_toReal]
  rfl

/-- `∫ |x|⁻² φ(-x⁻¹) dx = ∫ φ(x) dx` for locally constant `φ` with compact support that vanish
at `0`. -/
theorem integral_inversion {a : Fˣ} {M : AddSubgroup F} (hMc : IsCompact (M : Set F)) {φ : F → ℂ}
    (hL : ∀ x, ∀ v ∈ ball a, φ (x + v) = φ x) (hM : ∀ x ∉ M, φ x = 0) (h0 : φ 0 = 0) :
    ∫ x, ((normalizedAbsValue F x : ℝ) : ℂ)⁻¹ ^ 2 * φ (-x⁻¹) ∂μ = ∫ x, φ x ∂μ := by
  have := finite_quotient M hMc (ball a) (isOpen_ball a)
  have := Fintype.ofFinite (M ⧸ (ball a).addSubgroupOf M)
  rw [integral_eq_sum μ (measurableSet_ball a) (measure_ball_ne_top μ a) hL hM, Finset.sum_mul]
  have hq : ∀ q : M ⧸ (ball a).addSubgroupOf M, ∃ ψ : F → ℂ, Integrable ψ μ ∧
      ∫ x, ψ x ∂μ = φ (q.out : M) * μ.real (ball a : Set F) ∧
      ∀ x, ((normalizedAbsValue F x : ℝ) : ℂ)⁻¹ ^ 2 *
        (φ (q.out : M) * (ball a : Set F).indicator 1 (-x⁻¹ - (q.out : M))) = ψ x := by
    intro q
    by_cases hy : ((q.out : M) : F) ∈ ball a
    · have h1 : φ (q.out : M) = 0 := by
        have := hL 0 _ hy
        rwa [zero_add, h0] at this
      exact ⟨0, integrable_zero _ _ _, by simp [h1], fun x => by simp [h1]⟩
    · have hy0 : ((q.out : M) : F) ≠ 0 := fun h => hy (h ▸ zero_mem _)
      rw [mem_ball, not_le] at hy
      set y : Fˣ := Units.mk0 _ hy0 with hydef
      have hyy : ((q.out : M) : F) = y := rfl
      rw [hyy] at hy ⊢
      refine ⟨fun x => φ (y : F) * (((normalizedAbsValue F (y : F) : ℝ) : ℂ) ^ 2 *
        (ball (a * y⁻¹ * y⁻¹) : Set F).indicator 1 (x - -(y : F)⁻¹)), ?_, ?_, fun x => ?_⟩
      · exact ((integrable_indicator_sub μ (measurableSet_ball _) (measure_ball_ne_top μ _)
          _).const_mul _).const_mul _
      · rw [integral_const_mul, integral_const_mul, integral_indicator_sub μ (measurableSet_ball _),
          measureReal_ball_mul, measureReal_ball_mul, Units.val_inv_eq_inv_val, map_inv₀]
        have := (normalizedAbsValue_unit_pos y).ne'
        have : ((normalizedAbsValue F (y : F) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this
        push_cast
        field_simp
      · beta_reduce
        rw [← inversion_indicator hy x]
        ring
  choose ψ hψ hψ' hψ'' using hq
  have : ∀ x, ((normalizedAbsValue F x : ℝ) : ℂ)⁻¹ ^ 2 * φ (-x⁻¹) = ∑ q, ψ q x := fun x => by
    rw [eq_sum_cosets hL hM, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => hψ'' q x
  rw [integral_congr_ae (Filter.Eventually.of_forall this), integral_finsetSum _ fun q _ => hψ q]
  exact Finset.sum_congr rfl fun q _ => hψ' q

end ComplementaryLemmas.GLTwo
