import Canon.Lemmas.ComplementaryLemmas.LevelEleven.CuspForm
import Canon.Lemmas.Disproofs.SkeinDeformation.Pentagonal

/-!
# The Fourier coefficients of the cusp form of level eleven

The Fourier coefficients of `η(z)² η(11 z)²` are integers, and the first one is `1`. This follows
from the product formula and from the pentagonal number theorem.

## Main results

* `ComplementaryLemmas.LevelEleven.exists_int_coeff`: the coefficients are integers.
* `ComplementaryLemmas.LevelEleven.coeff_one`: the first coefficient is `1`.
-/

noncomputable section

open UpperHalfPlane hiding I
open CongruenceSubgroup ModularForm Complex
open scoped MatrixGroups Real

namespace ComplementaryLemmas.LevelEleven

/-- On the unit disc the function is the sum of a power series with integer coefficients. -/
def IsIntegerSeries (f : ℂ → ℂ) : Prop :=
  ∃ a : ℕ → ℤ, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun m => (a m : ℂ) * q ^ m) (f q)

theorem IsIntegerSeries.of_injective {f : ℂ → ℂ} {e : ℕ → ℕ} (he : Function.Injective e)
    (s : ℕ → ℤ) (h : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k => (s k : ℂ) * q ^ e k) (f q)) :
    IsIntegerSeries f := by
  refine ⟨Function.extend e s 0, fun q hq => ?_⟩
  rw [← he.hasSum_iff]
  · simpa [Function.comp_def, he.extend_apply] using h q hq
  · intro m hm
    rw [Function.extend_apply' _ _ _ (by simpa using hm)]
    simp

theorem IsIntegerSeries.sub {f g : ℂ → ℂ} (hf : IsIntegerSeries f) (hg : IsIntegerSeries g) :
    IsIntegerSeries (f - g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a - b, fun q hq => ?_⟩
  simpa [sub_mul] using (ha q hq).sub (hb q hq)

theorem IsIntegerSeries.mul {f g : ℂ → ℂ} (hf : IsIntegerSeries f) (hg : IsIntegerSeries g) :
    IsIntegerSeries (f * g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun m => ∑ k ∈ Finset.antidiagonal m, a k.1 * b k.2, fun q hq => ?_⟩
  have h1 := (ha q hq).summable.norm
  have h2 := (hb q hq).summable.norm
  have h3 := (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2, (ha q hq).tsum_eq,
    (hb q hq).tsum_eq] at h3
  refine (congrArg (HasSum · (f q * g q)) (funext fun m => ?_)).mpr h3
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mem_antidiagonal.1 hk, pow_add]
  ring

theorem IsIntegerSeries.comp_pow {f : ℂ → ℂ} (hf : IsIntegerSeries f) {n : ℕ} (hn : n ≠ 0) :
    IsIntegerSeries fun q => f (q ^ n) := by
  obtain ⟨a, ha⟩ := hf
  refine .of_injective (e := fun m => n * m) (mul_right_injective₀ hn) a fun q hq => ?_
  have h := ha (q ^ n) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn)
  simpa only [← pow_mul] using h

/-- The product of the `1 - q ^ (n + 1)`. -/
def eulerFn (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

theorem isIntegerSeries_eulerFn : IsIntegerSeries eulerFn := by
  have key (e : ℕ → ℕ) (he : ∀ k, k ≤ e k) (q : ℂ) (hq : ‖q‖ < 1) :
      Summable fun k => (((-1) ^ k : ℤ) : ℂ) * q ^ e k := by
    refine .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun k => ?_
    rw [norm_mul, norm_pow]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (he k)
  have h1 (k : ℕ) : k ≤ pentagonal (-k) := by
    have h := two_mul_natCast_pentagonal_neg (k : ℤ)
    zify
    nlinarith
  have h2 (k : ℕ) : k ≤ pentagonal (k + 1) := by
    have h := two_mul_natCast_pentagonal ((k : ℤ) + 1)
    zify
    nlinarith
  have h3 := IsIntegerSeries.of_injective (e := fun k : ℕ => pentagonal (-k))
    (fun k l h => by simpa using h) (fun k => (-1) ^ k) fun q hq => (key _ h1 q hq).hasSum
  have h4 := IsIntegerSeries.of_injective (e := fun k : ℕ => pentagonal (k + 1))
    (fun k l h => by simpa using h) (fun k => (-1) ^ k) fun q hq => (key _ h2 q hq).hasSum
  obtain ⟨a, ha⟩ := h3.sub h4
  refine ⟨a, fun q hq => ?_⟩
  convert ha q hq using 1
  rw [eulerFn, Disproofs.tprod_one_sub_pow_eq_tsum hq, Pi.sub_apply,
    ← (key _ h1 q hq).tsum_sub (key _ h2 q hq)]
  exact tsum_congr fun k => by push_cast; ring

/-- The form is the value at `q = exp(2πiz)` of `q` times a product. -/
theorem form_eq (z : ℍ) : form z = Function.Periodic.qParam 1 z *
    (eulerFn (Function.Periodic.qParam 1 z) ^ 2 *
      eulerFn (Function.Periodic.qParam 1 z ^ 11) ^ 2) := by
  have h1 : Function.Periodic.qParam 1 (11 * z) = Function.Periodic.qParam 1 z ^ 11 := by
    simp only [Function.Periodic.qParam, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : Function.Periodic.qParam 24 z ^ 2 * Function.Periodic.qParam 24 (11 * z) ^ 2 =
      Function.Periodic.qParam 1 z := by
    simp only [Function.Periodic.qParam, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [form_apply, ← h2]
  simp only [ModularForm.eta, eta_q, eulerFn, h1, h2]
  rw [← h2]
  ring

/-- The power series of the form. -/
theorem exists_hasSum_form : ∃ b : ℕ → ℤ, b 0 = 1 ∧ ∀ z : ℍ,
    HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam 1 z ^ (m + 1)) (form z) := by
  have h1 := isIntegerSeries_eulerFn
  have h2 := h1.comp_pow (show 11 ≠ 0 by norm_num)
  obtain ⟨b, hb⟩ := (h1.mul h1).mul (h2.mul h2)
  refine ⟨b, ?_, fun z => ?_⟩
  · have h := (hb 0 (by simp)).unique (hasSum_single 0 fun m hm => by simp [hm])
    simp [eulerFn] at h
    exact_mod_cast h.symm
  · have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := by simpa using norm_qParam_lt_one 1 z
    have h := (hb _ hq).mul_left (Function.Periodic.qParam 1 z)
    simp only [Pi.mul_apply, ← sq, mul_left_comm, ← pow_succ'] at h
    rw [form_eq]
    exact h

/-- The Fourier coefficients of the form and the coefficients of the product. -/
theorem exists_coeff : ∃ b : ℕ → ℤ, b 0 = 1 ∧ (qExpansion 1 form).coeff 0 = 0 ∧
    ∀ m, (qExpansion 1 form).coeff (m + 1) = b m := by
  obtain ⟨b, h0, hb⟩ := exists_hasSum_form
  let c (m : ℕ) : ℂ := if m = 0 then 0 else b (m - 1)
  have h1 (z : ℍ) : HasSum (fun m => c m • Function.Periodic.qParam 1 z ^ m) (form z) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa [c] using hb z
  have h2 := ModularFormClass.qExpansion_coeff_unique one_pos
    (WeightTwoPeriods.one_mem_strictPeriods_gamma0 11) h1
  exact ⟨b, h0, (h2 0).symm, fun m => (h2 (m + 1)).symm⟩

/-- **The Fourier coefficients are integers.** -/
theorem exists_int_coeff (m : ℕ) : ∃ a : ℤ, (qExpansion 1 form).coeff m = a := by
  obtain ⟨b, -, h0, h⟩ := exists_coeff
  rcases m with - | m
  · exact ⟨0, by rw [h0, Int.cast_zero]⟩
  · exact ⟨b m, h m⟩

/-- **The first Fourier coefficient is one.** -/
theorem coeff_one : (qExpansion 1 form).coeff 1 = 1 := by
  obtain ⟨b, h0, -, h⟩ := exists_coeff
  rw [h 0, h0, Int.cast_one]

theorem form_ne_zero : form ≠ 0 := fun h => by
  have h1 := coeff_one
  rw [h, FunLike.coe_zero, qExpansion_zero, map_zero] at h1
  exact zero_ne_one h1

end ComplementaryLemmas.LevelEleven
