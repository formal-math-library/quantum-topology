import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Aliases.ExtraB

open Filter Asymptotics Topology

/-- Under eventual positivity of `g`, Mathlib's `f ~[atTop] g` is the source's `f(x)/g(x) → 1`,
and it forces `f` to be eventually positive as well.
Catalogue: nt-def-asymptotic-equivalence-of-functions. -/
theorem isEquivalent_iff_ratio_tendsto_one {f g : ℝ → ℝ} (hg : ∀ᶠ x in atTop, 0 < g x) :
    (f ~[atTop] g ↔ Tendsto (fun x => f x / g x) atTop (𝓝 1)) ∧
      (f ~[atTop] g → ∀ᶠ x in atTop, 0 < f x) := by
  have key : f ~[atTop] g ↔ Tendsto (fun x => f x / g x) atTop (𝓝 1) :=
    isEquivalent_iff_tendsto_one (hg.mono fun x hx => hx.ne')
  refine ⟨key, fun h => ?_⟩
  have hq : ∀ᶠ x in atTop, 0 < f x / g x := (key.mp h).eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [hq, hg] with x hq hgx
  have hfx : f x = f x / g x * g x := by field_simp
  rw [hfx]
  exact mul_pos hq hgx

/-- Under eventual positivity of `g`, Mathlib's `f =O[atTop] g` is the source's bound
`|f(x)| ≤ c g(x)` for a positive constant `c` and all large `x`.
Catalogue: nt-def-big-o-notation. -/
theorem isBigO_iff_source {f g : ℝ → ℝ} (hg : ∀ᶠ x in atTop, 0 < g x) :
    f =O[atTop] g ↔ ∃ c > 0, ∀ᶠ x in atTop, |f x| ≤ c * g x := by
  rw [isBigO_iff']
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h, hg] with x hx hgx
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgx] at hx
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h, hg] with x hx hgx
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgx]

/-- Under eventual positivity of `g`, Mathlib's `f =o[atTop] g` is the source's
`f(x)/g(x) → 0` as `x → ∞`.
Catalogue: nt-def-little-o-notation. -/
theorem isLittleO_iff_ratio_tendsto_zero {f g : ℝ → ℝ} (hg : ∀ᶠ x in atTop, 0 < g x) :
    f =o[atTop] g ↔ Tendsto (fun x => f x / g x) atTop (𝓝 0) :=
  isLittleO_iff_tendsto' (hg.mono fun _ hx h0 => absurd h0 hx.ne')

/-- Mathlib's `Real.exp`, `Real.log`, `Real.logb` are the source's `e^x`, natural `log` and
`log_b`: `e = exp 1 ≈ 2.71828`, `e^x = exp x`, `log` inverts `exp`, `log_b x = log x / log b`.
Catalogue: nt-not-natural-logarithm-and-exponential-function. -/
theorem log_exp_logb_source :
    (2.71828 < Real.exp 1 ∧ Real.exp 1 < 2.71829) ∧
      (∀ x : ℝ, Real.exp 1 ^ x = Real.exp x) ∧
      (∀ x : ℝ, Real.log (Real.exp x) = x) ∧
      (∀ x : ℝ, 0 < x → Real.exp (Real.log x) = x) ∧
      (∀ b x : ℝ, Real.logb b x = Real.log x / Real.log b) := by
  refine ⟨⟨?_, ?_⟩, Real.exp_one_rpow, Real.log_exp, fun x hx => Real.exp_log hx,
    fun _ _ => rfl⟩
  · exact lt_trans (by norm_num) Real.exp_one_gt_d9
  · exact lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- Textbook values: the natural logarithm of `e` is `1` (not `log₁₀ e`), and `log₂ 8 = 3`. -/
theorem log_exp_logb_source_value :
    Real.log (Real.exp 1) = 1 ∧ Real.logb 2 8 = 3 := by
  refine ⟨Real.log_exp 1, ?_⟩
  have h8 : (8 : ℝ) = 2 ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h8, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Absoluteness is a real restriction: `p · x = O(x)` for each `p`, with no absolute constant. -/
theorem absolute_oConstant_value :
    (∀ p : ℕ, (fun x : ℝ => (p : ℝ) * x) =O[atTop] fun x => x) ∧
      ¬ ∃ C : ℝ, ∀ p : ℕ, IsBigOWith C atTop (fun x : ℝ => (p : ℝ) * x) fun x => x := by
  refine ⟨fun p => (isBigO_refl (fun x : ℝ => x) atTop).const_mul_left (p : ℝ), ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨x, hx, h1⟩ :=
    ((hC (⌈C⌉₊ + 1)).bound.and (eventually_ge_atTop (1 : ℝ))).exists
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hx0, Nat.abs_cast] at hx
  have hle : ((⌈C⌉₊ + 1 : ℕ) : ℝ) ≤ C := le_of_mul_le_mul_right hx hx0
  have hc := Nat.le_ceil C
  push_cast at hle
  linarith

end Aliases.ExtraB
