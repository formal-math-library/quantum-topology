/-
A fixed point equation for sequences in the weighted algebras of absolutely summable families.
-/
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Weighted summable families and the equation `h = m + m ∗ (σ h)`

For a weight `w : G → ℝ≥0∞` on an abelian group and a family `f : G → ℂ`, the weighted mass of `f`
is `∑' n, w n * ‖f n‖ₑ`.  When the weight is submultiplicative the mass of a convolution is at
most the product of the masses.  If `‖σ n‖ ≤ 1` for all `n` and the plain mass of `m` is less than
one, the Neumann series solves `h = m + m ∗ (σ h)`, and its mass for every submultiplicative
weight for which the mass of `m` is less than one is bounded by the geometric series.  With
`G = ℤ^d` and `σ` the multiplier of `∂ / ∂̄` this is the Beltrami equation on Fourier
coefficients.

## Main results

* `FloerAnalysis.Beltrami.mass_conv_le`: the mass of a convolution.
* `FloerAnalysis.Beltrami.neumann_eq`: the fixed point equation.
* `FloerAnalysis.Beltrami.mass_neumann_le`: the bound on the weighted mass of the solution.
-/

open scoped ENNReal

noncomputable section

namespace FloerAnalysis.Beltrami

variable {G : Type*}

/-- The mass `∑' n, w n * ‖f n‖ₑ` of a family for a weight. -/
def mass (w : G → ℝ≥0∞) (f : G → ℂ) : ℝ≥0∞ := ∑' n, w n * ‖f n‖ₑ

/-- Multiplying pointwise by a family bounded by one does not increase the mass. -/
theorem mass_mul_le (w : G → ℝ≥0∞) {σ : G → ℂ} (hσ : ∀ n, ‖σ n‖ ≤ 1) (f : G → ℂ) :
    mass w (fun n => σ n * f n) ≤ mass w f := by
  refine ENNReal.tsum_le_tsum fun n => ?_
  refine mul_le_mul' le_rfl ?_
  rw [enorm_mul]
  calc ‖σ n‖ₑ * ‖f n‖ₑ ≤ 1 * ‖f n‖ₑ := by
        refine mul_le_mul' ?_ le_rfl
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 (hσ n)
    _ = ‖f n‖ₑ := one_mul _

/-- A family whose plain mass is finite is absolutely summable. -/
theorem summable_norm_of_mass_one {f : G → ℂ} (hf : mass 1 f ≠ ∞) :
    Summable fun n => ‖f n‖ := by
  refine tsum_enorm_ne_top_iff_summable_norm.1 ?_
  simpa [mass] using hf

variable [AddCommGroup G]

/-- The convolution of two families. -/
def conv (f g : G → ℂ) (n : G) : ℂ := ∑' a, f a * g (n - a)

/-- For a submultiplicative weight the mass of a convolution is at most the product of the
masses. -/
theorem mass_conv_le {w : G → ℝ≥0∞} (hw : ∀ a b, w (a + b) ≤ w a * w b) (f g : G → ℂ) :
    mass w (conv f g) ≤ mass w f * mass w g := by
  calc mass w (conv f g)
      ≤ ∑' n, ∑' a, w a * w (n - a) * (‖f a‖ₑ * ‖g (n - a)‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine le_trans (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm) ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [enorm_mul]
        refine mul_le_mul' ?_ le_rfl
        have h := hw a (n - a)
        rwa [add_sub_cancel] at h
    _ = ∑' a, ∑' n, w a * w (n - a) * (‖f a‖ₑ * ‖g (n - a)‖ₑ) := ENNReal.tsum_comm
    _ = ∑' a, w a * ‖f a‖ₑ * mass w g := by
        refine tsum_congr fun a => ?_
        rw [mass, ← ENNReal.tsum_mul_left, ← (Equiv.addRight a).tsum_eq
          (fun n => w a * w (n - a) * (‖f a‖ₑ * ‖g (n - a)‖ₑ))]
        refine tsum_congr fun b => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        ring
    _ = mass w f * mass w g := ENNReal.tsum_mul_right

/-- The terms of the Neumann series: `m`, `m ∗ (σ m)`, `m ∗ (σ (m ∗ (σ m)))`, … -/
def iterate (m σ : G → ℂ) : ℕ → G → ℂ
  | 0 => m
  | k + 1 => conv m fun n => σ n * iterate m σ k n

/-- The sum of the Neumann series. -/
def neumann (m σ : G → ℂ) (n : G) : ℂ := ∑' k, iterate m σ k n

variable {m σ : G → ℂ} (hσ : ∀ n, ‖σ n‖ ≤ 1)
include hσ

/-- The mass of the terms of the Neumann series decreases geometrically. -/
theorem mass_iterate_le {w : G → ℝ≥0∞} (hw : ∀ a b, w (a + b) ≤ w a * w b) (k : ℕ) :
    mass w (iterate m σ k) ≤ mass w m ^ (k + 1) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [pow_succ' (mass w m) (k + 1)]
    exact (mass_conv_le hw _ _).trans (mul_le_mul' le_rfl ((mass_mul_le w hσ _).trans ih))

/-- The weighted mass of the sum of the Neumann series is bounded by the geometric series. -/
theorem mass_neumann_le {w : G → ℝ≥0∞} (hw : ∀ a b, w (a + b) ≤ w a * w b) :
    mass w (neumann m σ) ≤ mass w m * (1 - mass w m)⁻¹ := by
  calc mass w (neumann m σ) ≤ ∑' n, ∑' k, w n * ‖iterate m σ k n‖ₑ := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm
    _ = ∑' k, mass w (iterate m σ k) := ENNReal.tsum_comm
    _ ≤ ∑' k, mass w m ^ (k + 1) := ENNReal.tsum_le_tsum (mass_iterate_le hσ hw)
    _ = mass w m * (1 - mass w m)⁻¹ := ENNReal.tsum_geometric_add_one _

/-- The sum of the Neumann series solves `h = m + m ∗ (σ h)`. -/
theorem neumann_eq (hm : mass 1 m < 1) (n : G) :
    neumann m σ n = m n + conv m (fun a => σ a * neumann m σ a) n := by
  have hw : ∀ a b : G, (1 : G → ℝ≥0∞) (a + b) ≤ (1 : G → ℝ≥0∞) a * (1 : G → ℝ≥0∞) b := by simp
  have hgeo : ∑' k, mass 1 m ^ (k + 1) ≠ ∞ := by
    rw [ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top hm.ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hm).ne')
  have hterm : ∀ (a : G) (k : ℕ), ‖iterate m σ k a‖ₑ ≤ mass 1 m ^ (k + 1) := fun a k => by
    refine le_trans ?_ (mass_iterate_le hσ hw k)
    refine le_trans ?_ (ENNReal.le_tsum a)
    simp
  have hsum : ∀ a, Summable fun k => iterate m σ k a := fun a =>
    Summable.of_enorm (ne_top_of_le_ne_top hgeo (ENNReal.tsum_le_tsum (hterm a)))
  rw [neumann, (hsum n).tsum_eq_zero_add]
  congr 1
  have hinner : ∀ a : G, σ a * neumann m σ a = ∑' k, σ a * iterate m σ k a := fun a =>
    ((hsum a).tsum_mul_left (σ a)).symm
  have hpair : Summable (Function.uncurry fun a k => m a * (σ (n - a) * iterate m σ k (n - a))) := by
    refine Summable.of_enorm (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top hm.ne_top hgeo) ?_)
    rw [ENNReal.tsum_prod', mass, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    simp only [Function.uncurry_apply_pair, Pi.one_apply, one_mul, enorm_mul]
    refine mul_le_mul' le_rfl (le_trans (mul_le_mul' (?_ : ‖σ (n - a)‖ₑ ≤ 1) (hterm (n - a) k))
      (le_of_eq (by simp [mass])))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hσ _)
  simp only [iterate, conv, hinner]
  rw [hpair.tsum_comm]
  refine tsum_congr fun a => ?_
  exact ((hsum (n - a)).mul_left (σ (n - a))).tsum_mul_left (m a)

end FloerAnalysis.Beltrami
