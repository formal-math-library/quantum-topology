import Canon.Analysis.Complex.OrderOfGrowth
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Bornology Topology
open scoped ENNReal NNReal

/-- The real axis runs off to `∞` in `ℂ`: `x ↦ (x : ℂ)` tends to `cobounded ℂ` along `atTop`. -/
theorem tendsto_ofReal_atTop_cobounded : Tendsto (fun x : ℝ ↦ (x : ℂ)) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa using tendsto_abs_atTop_atTop

namespace Complex

/-- The order of growth only depends on the values of a function near `∞`.
Catalogue: nt-def-entire-function-of-order-one. -/
theorem growthOrder_congr {f g : ℂ → ℂ} (h : f =ᶠ[cobounded ℂ] g) :
    growthOrder f = growthOrder g := by
  unfold growthOrder
  refine iInf_congr fun α ↦ ?_
  have hfg : (∀ᶠ z in cobounded ℂ, ‖f z‖ ≤ Real.exp (‖z‖ ^ (α : ℝ))) ↔
      (∀ᶠ z in cobounded ℂ, ‖g z‖ ≤ Real.exp (‖z‖ ^ (α : ℝ))) :=
    eventually_congr (h.mono fun z hz ↦ by rw [hz])
  rw [propext hfg]

/-- The exponential function has order one: `|exp z| = exp (Re z) ≤ exp |z|`, and along the
positive real axis no exponent `α < 1` is admissible.
Catalogue: nt-def-entire-function-of-order-one. -/
theorem growthOrder_exp : growthOrder Complex.exp = 1 := by
  unfold growthOrder
  refine le_antisymm ?_ ?_
  · have h : ∀ᶠ z in cobounded ℂ, ‖Complex.exp z‖ ≤ Real.exp (‖z‖ ^ ((1 : ℝ≥0) : ℝ)) :=
      Eventually.of_forall fun z ↦ by
        rw [Complex.norm_exp, NNReal.coe_one, Real.rpow_one, Real.exp_le_exp]
        exact Complex.re_le_norm z
    simpa using iInf₂_le (f := fun (α : ℝ≥0) (_ : ∀ᶠ z in cobounded ℂ,
      ‖Complex.exp z‖ ≤ Real.exp (‖z‖ ^ (α : ℝ))) ↦ (α : ℝ≥0∞)) 1 h
  · refine le_iInf₂ fun α hα ↦ ?_
    by_contra hlt
    rw [not_le, ENNReal.coe_lt_one_iff] at hlt
    have hα1 : (α : ℝ) < 1 := by exact_mod_cast hlt
    obtain ⟨x, hxα, hx⟩ :=
      ((tendsto_ofReal_atTop_cobounded.eventually hα).and (eventually_gt_atTop 1)).exists
    have hxα : ‖Complex.exp (x : ℂ)‖ ≤ Real.exp (‖(x : ℂ)‖ ^ (α : ℝ)) := hxα
    rw [Complex.norm_exp, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.exp_le_exp] at hxα
    exact absurd hxα (not_le.2 (Real.rpow_lt_self_of_one_lt hx hα1))

/-- `exp (2 z)` has order one (and exponential type two): the order does not see the type.
Catalogue: nt-def-entire-function-of-order-one. -/
theorem growthOrder_exp_two_mul : growthOrder (fun z ↦ Complex.exp (2 * z)) = 1 := by
  unfold growthOrder
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) ?_
  · have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    have ht := (tendsto_rpow_atTop hε').comp (tendsto_norm_cobounded_atTop (E := ℂ))
    have h : ∀ᶠ z in cobounded ℂ,
        ‖Complex.exp (2 * z)‖ ≤ Real.exp (‖z‖ ^ ((1 + ε : ℝ≥0) : ℝ)) := by
      filter_upwards [ht.eventually_ge_atTop 2, eventually_cobounded_le_norm (E := ℂ) 1]
        with z hz h1
      have hz : 2 ≤ ‖z‖ ^ (ε : ℝ) := hz
      have h2 : (2 * z).re = 2 * z.re := by simp
      rw [Complex.norm_exp, Real.exp_le_exp, h2, NNReal.coe_add, NNReal.coe_one,
        Real.rpow_add (by linarith), Real.rpow_one]
      nlinarith [Complex.re_le_norm z]
    calc _ ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞) :=
          iInf₂_le (f := fun (α : ℝ≥0) (_ : ∀ᶠ z in cobounded ℂ,
            ‖Complex.exp (2 * z)‖ ≤ Real.exp (‖z‖ ^ (α : ℝ))) ↦ (α : ℝ≥0∞)) (1 + ε) h
      _ = 1 + ε := by rw [ENNReal.coe_add, ENNReal.coe_one]
  · refine le_iInf₂ fun α hα ↦ ?_
    by_contra hlt
    rw [not_le, ENNReal.coe_lt_one_iff] at hlt
    have hα1 : (α : ℝ) < 1 := by exact_mod_cast hlt
    obtain ⟨x, hxα, hx⟩ :=
      ((tendsto_ofReal_atTop_cobounded.eventually hα).and (eventually_gt_atTop 1)).exists
    have hxα : ‖Complex.exp (2 * (x : ℂ))‖ ≤ Real.exp (‖(x : ℂ)‖ ^ (α : ℝ)) := hxα
    have h2 : (2 * (x : ℂ)).re = 2 * x := by simp
    rw [Complex.norm_exp, h2, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.exp_le_exp] at hxα
    linarith [Real.rpow_lt_self_of_one_lt hx hα1]

/-- A constant of modulus `10 > e` has order zero: it is not bounded by `exp (|z| ^ 0) = e`, but
every exponent `α > 0` is admissible for large `|z|`.
Catalogue: nt-def-entire-function-of-order-one. -/
theorem growthOrder_const_ten : growthOrder (fun _ : ℂ ↦ (10 : ℂ)) = 0 := by
  unfold growthOrder
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have ht := (tendsto_rpow_atTop hε').comp (tendsto_norm_cobounded_atTop (E := ℂ))
  have h : ∀ᶠ z in cobounded ℂ, ‖(10 : ℂ)‖ ≤ Real.exp (‖z‖ ^ (ε : ℝ)) := by
    filter_upwards [ht.eventually_ge_atTop 10] with z hz
    have hz : 10 ≤ ‖z‖ ^ (ε : ℝ) := hz
    have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
    rw [h10]
    linarith [Real.add_one_le_exp (‖z‖ ^ (ε : ℝ))]
  exact iInf₂_le (f := fun (α : ℝ≥0) (_ : ∀ᶠ z in cobounded ℂ,
    ‖(fun _ : ℂ ↦ (10 : ℂ)) z‖ ≤ Real.exp (‖z‖ ^ (α : ℝ))) ↦ (α : ℝ≥0∞)) ε h

/-- `exp (exp z)` has infinite order: no exponent is admissible, and the empty infimum is `∞`.
Catalogue: nt-def-entire-function-of-order-one. -/
theorem growthOrder_exp_exp : growthOrder (fun z ↦ Complex.exp (Complex.exp z)) = ⊤ := by
  unfold growthOrder
  refine top_unique (le_iInf₂ fun α hα ↦ ?_)
  exfalso
  obtain ⟨x, ⟨hxα, hx⟩, hq⟩ :=
    (((tendsto_ofReal_atTop_cobounded.eventually hα).and (eventually_gt_atTop 0)).and
      ((tendsto_exp_div_rpow_atTop (α : ℝ)).eventually_gt_atTop 1)).exists
  have hxα : ‖Complex.exp (Complex.exp (x : ℂ))‖ ≤ Real.exp (‖(x : ℂ)‖ ^ (α : ℝ)) := hxα
  rw [Complex.norm_exp, Complex.exp_ofReal_re, Complex.norm_real, Real.norm_of_nonneg hx.le,
    Real.exp_le_exp] at hxα
  have hpos : 0 < x ^ (α : ℝ) := Real.rpow_pos_of_pos hx _
  rw [lt_div_iff₀ hpos, one_mul] at hq
  linarith

/-- The exponential function is entire of order one.
Catalogue: nt-def-entire-function-of-order-one. -/
theorem isEntireOfOrderOne_exp : IsEntireOfOrderOne Complex.exp :=
  ⟨Complex.differentiable_exp, growthOrder_exp⟩

/-- A constant function is entire but not of order one (its order is zero): being entire does
not imply having order one.
Catalogue: nt-def-entire-function-of-order-one. -/
theorem not_isEntireOfOrderOne_const : ¬ IsEntireOfOrderOne (fun _ : ℂ ↦ (10 : ℂ)) := by
  rintro ⟨-, h⟩
  rw [growthOrder_const_ten] at h
  exact zero_ne_one h

/-- `exp` with its value at `0` replaced by `0` has order one but is not entire (it is not even
continuous at `0`), so it is not an entire function of order one.
Catalogue: nt-def-entire-function-of-order-one. -/
theorem not_isEntireOfOrderOne_update_exp :
    growthOrder (Function.update Complex.exp 0 0) = 1 ∧
      ¬ IsEntireOfOrderOne (Function.update Complex.exp 0 0) := by
  have hev : Function.update Complex.exp 0 0 =ᶠ[cobounded ℂ] Complex.exp :=
    (eventually_cobounded_le_norm 1).mono fun z hz ↦
      Function.update_of_ne (by rintro rfl; norm_num at hz) _ _
  refine ⟨(growthOrder_congr hev).trans growthOrder_exp, ?_⟩
  rintro ⟨hd, -⟩
  have h1 : Tendsto (Function.update Complex.exp 0 0) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (Function.update Complex.exp 0 0) (𝓝[≠] 0) (𝓝 1) := by
    refine ((Complex.continuous_exp.tendsto' 0 1 Complex.exp_zero).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (Function.update_of_ne hz _ _).symm
  exact zero_ne_one (tendsto_nhds_unique h1 h2)

end Complex

