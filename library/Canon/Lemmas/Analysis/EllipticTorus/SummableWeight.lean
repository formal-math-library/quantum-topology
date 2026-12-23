/-
Negative powers of the weight on the lattice are summable.
-/
import Mathlib.Analysis.PSeries
import Canon.Lemmas.Analysis.EllipticTorus.Sequence

/-!
# Summable powers of the weight

The sum over `ι → ℤ` of `weight n ^ (-p)` is finite as soon as `2 * card ι ≤ p`, since it is then
dominated by a product of one-variable sums.  Hence a family of polynomial decay of high enough
degree has a finite weighted absolute sum.

## Main results

* `EllipticTorus.summable_inv_weight_pow`: the summability.
* `EllipticTorus.kerNorm_ne_top_of_bound`: decay gives a finite weighted absolute sum.
-/

open scoped ENNReal

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

/-- The inverse squares `(1 + |k|)⁻²` are summable over the integers. -/
theorem summable_inv_one_add_abs_sq : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => 1 / (k : ℝ) ^ 2)
    (Real.summable_one_div_int_pow.2 one_lt_two) ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
  rw [Real.norm_of_nonneg (by positivity), one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [← sq_abs (k : ℝ)]
  gcongr
  linarith

/-- A product of summable nonnegative functions of one variable is summable over `ι → α`. -/
theorem summable_prod_pi {α : Type*} {g : α → ℝ} (hg : Summable g) (h0 : ∀ a, 0 ≤ g a) :
    Summable fun n : ι → α => ∏ i, g (n i) := by
  classical
  refine summable_of_sum_le (c := (∑' a, g a) ^ Fintype.card ι)
    (fun n => Finset.prod_nonneg fun i _ => h0 _) fun s => ?_
  let t : ι → Finset α := fun i => s.image fun n => n i
  have hs : s ⊆ Fintype.piFinset t := fun n hn =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image.2 ⟨n, hn, rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs
    fun n _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun a _ => h0 a)
    fun i _ => hg.sum_le_tsum _ fun a _ => h0 a

/-- Negative powers of the weight are summable from the exponent `2 * card ι` on. -/
theorem summable_inv_weight_pow {p : ℕ} (hp : 2 * Fintype.card ι ≤ p) :
    Summable fun n : ι → ℤ => (weight n ^ p)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun n => inv_nonneg.2 (pow_nonneg (weight_pos n).le _))
    (fun n => ?_) (summable_prod_pi summable_inv_one_add_abs_sq fun k => by positivity)
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (by positivity) ?_
  calc ∏ i, (1 + |(n i : ℝ)|) ^ 2 ≤ ∏ _i : ι, weight n ^ 2 := by
        refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact add_le_add le_rfl (Finset.single_le_sum (f := fun j => |(n j : ℝ)|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    _ = weight n ^ (2 * Fintype.card ι) := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    _ ≤ weight n ^ p := pow_le_pow_right₀ (one_le_weight n) hp

variable {V : Type*} [NormedAddCommGroup V]

/-- A family decaying fast enough has a finite weighted absolute sum. -/
theorem kerNorm_ne_top_of_bound {r p : ℕ} (hp : 2 * Fintype.card ι ≤ p) {b : (ι → ℤ) → V} {C : ℝ}
    (hC : ∀ n, weight n ^ (r + p) * ‖b n‖ ≤ C) : kerNorm r b ≠ ⊤ := by
  have hs := (summable_inv_weight_pow (ι := ι) hp).mul_left C
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg (weight_pos n).le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (weight_pos n) _)]
  calc weight n ^ r * ‖b n‖ * weight n ^ p = weight n ^ (r + p) * ‖b n‖ := by rw [pow_add]; ring
    _ ≤ C := hC n

end EllipticTorus
