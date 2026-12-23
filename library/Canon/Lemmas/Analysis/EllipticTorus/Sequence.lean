/-
Sobolev norms of Fourier coefficient families on the torus, for all integer orders.
-/
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Sobolev norms of coefficient families

A family `c : (ι → ℤ) → V` stands for the Fourier coefficients of a vector valued distribution
on the torus of dimension `card ι`.  With the weight `J n = 1 + ∑ i, |n i|` its norm of order
`s : ℤ` is the root of the sum of the `(J n ^ s ‖c n‖)²`, in `ℝ≥0∞`.  Multiplication by a
function becomes the convolution with the coefficients of the function; since
`J n ≤ J (n - m) J m`, it is bounded in every order, and exchanging it with a multiplier costs
one order less.

## Main definitions

* `EllipticTorus.ellTwo`: the root of the sum of the squares of a family in `ℝ≥0∞`.
* `EllipticTorus.sobNorm`: the norm of order `s`.
* `EllipticTorus.kerNorm`: the weighted absolute sum of a convolution kernel.
* `EllipticTorus.conv`: the convolution with a kernel of operators.

## Main results

* `EllipticTorus.sobNorm_conv_le`: the bound of a convolution in every order.
* `EllipticTorus.sobNorm_commutator_le`: the bound of a commutator with a multiplier.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace EllipticTorus

/-- The root of the sum of the squares of a family in `ℝ≥0∞`. -/
def ellTwo {α : Type*} (f : α → ℝ≥0∞) : ℝ≥0∞ := (∑' a, f a ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

variable {α : Type*}

/-- The root of a sum of squares is monotone in the family. -/
theorem ellTwo_mono {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : ellTwo f ≤ ellTwo g :=
  ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun a => ENNReal.rpow_le_rpow (h a) (by norm_num))
    (by norm_num)

/-- The root of a sum of squares is homogeneous. -/
theorem ellTwo_const_mul (C : ℝ≥0∞) (f : α → ℝ≥0∞) :
    ellTwo (fun a => C * f a) = C * ellTwo f := by
  simp only [ellTwo, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul]
  norm_num

/-- The inequality of Minkowski for two families. -/
theorem ellTwo_add_le [Countable α] (f g : α → ℝ≥0∞) :
    ellTwo (fun a => f a + g a) ≤ ellTwo f + ellTwo g := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have h := ENNReal.lintegral_Lp_add_le (μ := Measure.count) (p := 2) (f := f) (g := g)
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable one_le_two
  simpa only [lintegral_count, Pi.add_apply, ellTwo] using h

/-- A member is at most the root of the sum of the squares. -/
theorem le_ellTwo (f : α → ℝ≥0∞) (a : α) : f a ≤ ellTwo f := by
  have h := ENNReal.le_tsum (f := fun b => f b ^ (2 : ℝ)) a
  have := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul] at this
  simpa [ellTwo] using this

/-- The inequality of Cauchy and Schwarz for a weighted sum. -/
theorem tsum_mul_le_rpow (A B : α → ℝ≥0∞) [Countable α] :
    (∑' a, A a * B a) ^ (2 : ℝ) ≤ (∑' a, A a) * ∑' a, A a * B a ^ (2 : ℝ) := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count (α := α))
    (Real.HolderConjugate.two_two) (f := fun a => A a ^ (1 / 2 : ℝ))
    (g := fun a => A a ^ (1 / 2 : ℝ) * B a) measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable
  simp only [lintegral_count, Pi.mul_apply, ← mul_assoc] at h
  have e1 : ∀ a, A a ^ (1 / 2 : ℝ) * A a ^ (1 / 2 : ℝ) = A a := fun a => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have e2 : ∀ a, (A a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = A a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [e1, e2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at h2
  simpa using h2

/-- The inequality of Young for the convolution of a summable and a square summable family on a
countable abelian group. -/
theorem ellTwo_conv_le {G : Type*} [AddCommGroup G] [Countable G] (A B : G → ℝ≥0∞) :
    ellTwo (fun n => ∑' m, A (n - m) * B m) ≤ (∑' k, A k) * ellTwo B := by
  have hA : ∀ n, ∑' m, A (n - m) = ∑' k, A k := fun n =>
    (Equiv.subLeft n).tsum_eq A
  have hA' : ∀ m, ∑' n, A (n - m) = ∑' k, A k := fun m =>
    (Equiv.subRight m).tsum_eq A
  have key : ∑' n, (∑' m, A (n - m) * B m) ^ (2 : ℝ) ≤
      (∑' k, A k) ^ (2 : ℝ) * ∑' m, B m ^ (2 : ℝ) := by
    calc ∑' n, (∑' m, A (n - m) * B m) ^ (2 : ℝ)
        ≤ ∑' n, (∑' k, A k) * ∑' m, A (n - m) * B m ^ (2 : ℝ) :=
          ENNReal.tsum_le_tsum fun n => by
            simpa [hA n] using tsum_mul_le_rpow (fun m => A (n - m)) B
      _ = (∑' k, A k) * ∑' m, ∑' n, A (n - m) * B m ^ (2 : ℝ) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
      _ = (∑' k, A k) ^ (2 : ℝ) * ∑' m, B m ^ (2 : ℝ) := by
          simp_rw [ENNReal.tsum_mul_right, hA', ENNReal.tsum_mul_left]
          rw [← mul_assoc, ENNReal.rpow_two, sq]
  refine (ENNReal.rpow_le_rpow key (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul]
  simp [ellTwo]

variable {ι : Type*} [Fintype ι]
variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- The weight `1 + ∑ i, |n i|` of a lattice point. -/
def weight (n : ι → ℤ) : ℝ := 1 + ∑ i, |(n i : ℝ)|

/-- The weight is at least one. -/
theorem one_le_weight (n : ι → ℤ) : 1 ≤ weight n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The weight is positive. -/
theorem weight_pos (n : ι → ℤ) : 0 < weight n := zero_lt_one.trans_le (one_le_weight n)

/-- The weight of the negated point. -/
@[simp]
theorem weight_neg (n : ι → ℤ) : weight (-n) = weight n := by simp [weight]

/-- The weights differ by at most the weight of the difference. -/
theorem abs_weight_sub_le (n m : ι → ℤ) : |weight n - weight m| ≤ weight (n - m) := by
  have h : |weight n - weight m| ≤ ∑ i, |((n - m) i : ℝ)| := by
    simp only [weight, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Pi.sub_apply,
      Int.cast_sub]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => abs_abs_sub_abs_le_abs_sub _ _)
  exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- The inequality of Peetre for the weight. -/
theorem weight_le_mul (n m : ι → ℤ) : weight n ≤ weight (n - m) * weight m := by
  have h : weight n ≤ weight (n - m) + (weight m - 1) := by
    simp only [weight, add_sub_cancel_left, add_assoc, ← Finset.sum_add_distrib, Pi.sub_apply,
      Int.cast_sub]
    refine (add_le_add_iff_left _).2 (Finset.sum_le_sum fun i _ => ?_)
    linarith [abs_sub_abs_le_abs_sub (n i : ℝ) (m i)]
  nlinarith [one_le_weight m, one_le_weight (n - m)]

/-- The inequality of Peetre for every integer power. -/
theorem weight_zpow_le (s : ℤ) (n m : ι → ℤ) :
    weight n ^ s ≤ weight (n - m) ^ s.natAbs * weight m ^ s := by
  rcases Int.natAbs_eq s with hs | hs
  · rw [hs]
    simp only [Int.natAbs_natCast, zpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (weight_pos n).le (weight_le_mul n m) _
  · rw [hs]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast]
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (weight_pos m) _), ← le_div_iff₀'
      (inv_pos.2 (pow_pos (weight_pos n) _)), div_inv_eq_mul, ← mul_pow]
    refine pow_le_pow_left₀ (weight_pos m).le ?_ _
    have := weight_le_mul m n
    rwa [← weight_neg (n - m), neg_sub]

/-- Two numbers of at least one that are within a factor `d` have powers whose difference is
bounded by one order less. -/
theorem abs_pow_sub_pow_le {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 1 ≤ d) (hab : a ≤ d * b)
    (hdist : |a - b| ≤ d) (k : ℕ) : |a ^ k - b ^ k| ≤ k * d ^ k * b ^ (k - 1) := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [← geom_sum₂_mul, abs_mul]
  have h1 : ∀ i ∈ Finset.range k, |a ^ i * b ^ (k - 1 - i)| ≤ d ^ (k - 1) * b ^ (k - 1) := by
    intro i hi
    have hi' : i ≤ k - 1 := by rw [Finset.mem_range] at hi; omega
    rw [abs_of_nonneg (by positivity)]
    calc a ^ i * b ^ (k - 1 - i) ≤ (d * b) ^ i * b ^ (k - 1 - i) := by gcongr
      _ = d ^ i * b ^ (k - 1) := by rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hi']
      _ ≤ d ^ (k - 1) * b ^ (k - 1) := by gcongr
  calc |∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)| * |a - b|
      ≤ (k * (d ^ (k - 1) * b ^ (k - 1))) * d := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum h1).trans (by simp))
    _ = k * (d ^ (k - 1) * d) * b ^ (k - 1) := by ring
    _ = k * d ^ k * b ^ (k - 1) := by rw [← pow_succ, Nat.sub_add_cancel hk]

/-- Integer powers of the weight at two points differ by one order less. -/
theorem abs_weight_zpow_sub_le (s : ℤ) (n m : ι → ℤ) :
    |weight n ^ s - weight m ^ s| ≤
      s.natAbs * weight (n - m) ^ (2 * s.natAbs) * weight m ^ (s - 1) := by
  set a := weight n
  set b := weight m
  set d := weight (n - m)
  have ha := weight_pos n
  have hb := weight_pos m
  have hd := one_le_weight (n - m)
  have hd0 : (0 : ℝ) ≤ d := zero_le_one.trans hd
  set k := s.natAbs with hk
  have hpow := abs_pow_sub_pow_le ha.le hb.le hd (weight_le_mul n m) (abs_weight_sub_le n m) k
  have hd2 : d ^ k ≤ d ^ (2 * k) := pow_le_pow_right₀ hd (by omega)
  rcases Nat.eq_zero_or_pos k with h0 | hk0
  · have : s = 0 := Int.natAbs_eq_zero.1 (hk ▸ h0)
    simp [this, h0]
  have hb1 : b ^ (k - 1) = b ^ ((k : ℤ) - 1) := by
    rw [← zpow_natCast, Nat.cast_sub hk0, Nat.cast_one]
  rcases Int.natAbs_eq s with hs | hs
  · rw [← hk] at hs
    rw [hs, zpow_natCast, zpow_natCast, ← hb1]
    exact hpow.trans (by gcongr)
  · rw [← hk] at hs
    have hbd : b ≤ d * a := by
      have := weight_le_mul m n
      rwa [← weight_neg (m - n), neg_sub] at this
    rw [hs, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      inv_sub_inv (pow_pos ha k).ne' (pow_pos hb k).ne', abs_div, abs_sub_comm,
      abs_of_pos (by positivity : (0 : ℝ) < a ^ k * b ^ k), div_le_iff₀ (by positivity)]
    have hbk : b ^ k ≤ d ^ k * a ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hb.le hbd k
    have e : b ^ (k - 1) = b ^ (-(k : ℤ) - 1) * (b ^ k * b ^ k) := by
      rw [hb1, ← zpow_natCast b k, ← zpow_add₀ hb.ne', ← zpow_add₀ hb.ne']
      congr 1
      ring
    calc |a ^ k - b ^ k| ≤ k * d ^ k * b ^ (k - 1) := hpow
      _ = k * d ^ k * b ^ (-(k : ℤ) - 1) * b ^ k * b ^ k := by rw [e]; ring
      _ ≤ k * d ^ k * b ^ (-(k : ℤ) - 1) * (d ^ k * a ^ k) * b ^ k := by
          gcongr
      _ = k * d ^ (2 * k) * b ^ (-(k : ℤ) - 1) * (a ^ k * b ^ k) := by ring

/-- The Sobolev norm of order `s` of a coefficient family. -/
def sobNorm (s : ℤ) (c : (ι → ℤ) → V) : ℝ≥0∞ :=
  ellTwo fun n => ENNReal.ofReal (weight n ^ s) * ‖c n‖ₑ

/-- The Sobolev norms increase with the order. -/
theorem sobNorm_mono {s t : ℤ} (h : s ≤ t) (c : (ι → ℤ) → V) : sobNorm s c ≤ sobNorm t c :=
  ellTwo_mono fun n =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (one_le_weight n) h)) le_rfl

/-- The triangle inequality of a Sobolev norm. -/
theorem sobNorm_add_le (s : ℤ) (c d : (ι → ℤ) → V) :
    sobNorm s (c + d) ≤ sobNorm s c + sobNorm s d := by
  refine (ellTwo_mono fun n => ?_).trans (ellTwo_add_le _ _)
  rw [← mul_add]
  exact mul_le_mul' le_rfl (enorm_add_le _ _)

/-- The Sobolev norm of the negated family. -/
@[simp]
theorem sobNorm_neg (s : ℤ) (c : (ι → ℤ) → V) : sobNorm s (-c) = sobNorm s c := by
  simp [sobNorm]

/-- The Sobolev norm of the zero family. -/
@[simp]
theorem sobNorm_zero (s : ℤ) : sobNorm s (0 : (ι → ℤ) → V) = 0 := by
  simp [sobNorm, ellTwo]

/-- The triangle inequality for a difference. -/
theorem sobNorm_sub_le (s : ℤ) (c d : (ι → ℤ) → V) :
    sobNorm s (c - d) ≤ sobNorm s c + sobNorm s d := by
  simpa [sub_eq_add_neg] using sobNorm_add_le s c (-d)

/-- The triangle inequality for a finite sum. -/
theorem sobNorm_sum_le {β : Type*} (t : Finset β) (s : ℤ) (c : β → (ι → ℤ) → V) :
    sobNorm s (∑ b ∈ t, c b) ≤ ∑ b ∈ t, sobNorm s (c b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sobNorm_add_le _ _ _).trans (add_le_add le_rfl ih)

/-- A pointwise comparison of weighted norms gives the comparison of Sobolev norms. -/
theorem sobNorm_le_of_le {s t : ℤ} {c : (ι → ℤ) → V} {d : (ι → ℤ) → W} (C : ℝ≥0∞)
    (h : ∀ n, ENNReal.ofReal (weight n ^ s) * ‖c n‖ₑ ≤
      C * (ENNReal.ofReal (weight n ^ t) * ‖d n‖ₑ)) :
    sobNorm s c ≤ C * sobNorm t d :=
  (ellTwo_mono h).trans_eq (ellTwo_const_mul C _)

/-- The weighted absolute sum of a kernel. -/
def kerNorm (r : ℕ) (b : (ι → ℤ) → V) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (weight k ^ r) * ‖b k‖ₑ

/-- The weighted absolute sum increases with the exponent. -/
theorem kerNorm_mono {r r' : ℕ} (h : r ≤ r') (b : (ι → ℤ) → V) : kerNorm r b ≤ kerNorm r' b :=
  ENNReal.tsum_le_tsum fun k =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (one_le_weight k) h)) le_rfl

/-- A family dominated by a convolution has its norm dominated by the sum of the kernel. -/
theorem sobNorm_le_of_conv_le {s t : ℤ} {c : (ι → ℤ) → V} {d : (ι → ℤ) → W}
    (A : (ι → ℤ) → ℝ≥0∞)
    (h : ∀ n, ENNReal.ofReal (weight n ^ s) * ‖d n‖ₑ ≤
      ∑' m, A (n - m) * (ENNReal.ofReal (weight m ^ t) * ‖c m‖ₑ)) :
    sobNorm s d ≤ (∑' k, A k) * sobNorm t c :=
  (ellTwo_mono h).trans (ellTwo_conv_le A _)

variable [NormedSpace ℂ V] [NormedSpace ℂ W]

/-- The convolution of a kernel of operators and a coefficient family. -/
def conv (b : (ι → ℤ) → V →L[ℂ] W) (c : (ι → ℤ) → V) : (ι → ℤ) → W :=
  fun n => ∑' m, b (n - m) (c m)

/-- A convolution is bounded in every order by the weighted absolute sum of its kernel. -/
theorem sobNorm_conv_le (s : ℤ) (b : (ι → ℤ) → V →L[ℂ] W) (c : (ι → ℤ) → V) :
    sobNorm s (conv b c) ≤ kerNorm s.natAbs b * sobNorm s c := by
  refine sobNorm_le_of_conv_le (fun k => ENNReal.ofReal (weight k ^ s.natAbs) * ‖b k‖ₑ)
    fun n => ?_
  calc ENNReal.ofReal (weight n ^ s) * ‖conv b c n‖ₑ
      ≤ ENNReal.ofReal (weight n ^ s) * ∑' m, ‖b (n - m)‖ₑ * ‖c m‖ₑ :=
        mul_le_mul' le_rfl (enorm_tsum_le_tsum_enorm.trans
          (ENNReal.tsum_le_tsum fun m => (b (n - m)).le_opENorm _))
    _ = ∑' m, ENNReal.ofReal (weight n ^ s) * (‖b (n - m)‖ₑ * ‖c m‖ₑ) := by
        rw [ENNReal.tsum_mul_left]
    _ ≤ _ := ENNReal.tsum_le_tsum fun m => by
        calc ENNReal.ofReal (weight n ^ s) * (‖b (n - m)‖ₑ * ‖c m‖ₑ)
            ≤ ENNReal.ofReal (weight (n - m) ^ s.natAbs * weight m ^ s) *
                (‖b (n - m)‖ₑ * ‖c m‖ₑ) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (weight_zpow_le s n m)) le_rfl
          _ = _ := by
              rw [ENNReal.ofReal_mul (pow_nonneg (weight_pos _).le _)]
              ring

/-- Exchanging a scalar multiplier `q` with a convolution costs one order less, if the
multiplier varies by at most `C J(n - m)^p J(m)^(t - s)` between `m` and `n`. -/
theorem sobNorm_commutator_le {s t : ℤ} {p : ℕ} {C : ℝ} (hC : 0 ≤ C) (q : (ι → ℤ) → ℂ)
    (hq : ∀ n m, weight m ^ s * ‖q n - q m‖ ≤ C * weight (n - m) ^ p * weight m ^ t)
    (b : (ι → ℤ) → V →L[ℂ] W) (c : (ι → ℤ) → V) :
    sobNorm s (fun n => ∑' m, (q n - q m) • b (n - m) (c m)) ≤
      ENNReal.ofReal C * kerNorm (s.natAbs + p) b * sobNorm t c := by
  refine (sobNorm_le_of_conv_le
    (fun k => ENNReal.ofReal C * (ENNReal.ofReal (weight k ^ (s.natAbs + p)) * ‖b k‖ₑ))
    fun n => ?_).trans_eq (by rw [ENNReal.tsum_mul_left, kerNorm])
  refine (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [enorm_smul]
  have key : weight n ^ s * ‖q n - q m‖ ≤
      C * weight (n - m) ^ (s.natAbs + p) * weight m ^ t := by
    calc weight n ^ s * ‖q n - q m‖
        ≤ weight (n - m) ^ s.natAbs * weight m ^ s * ‖q n - q m‖ :=
          mul_le_mul_of_nonneg_right (weight_zpow_le s n m) (norm_nonneg _)
      _ = weight (n - m) ^ s.natAbs * (weight m ^ s * ‖q n - q m‖) := by ring
      _ ≤ weight (n - m) ^ s.natAbs * (C * weight (n - m) ^ p * weight m ^ t) :=
          mul_le_mul_of_nonneg_left (hq n m) (pow_nonneg (weight_pos _).le _)
      _ = _ := by rw [pow_add]; ring
  have h1 : ENNReal.ofReal (weight n ^ s) * ‖q n - q m‖ₑ ≤
      ENNReal.ofReal C * ENNReal.ofReal (weight (n - m) ^ (s.natAbs + p)) *
        ENNReal.ofReal (weight m ^ t) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (zpow_nonneg (weight_pos _).le _),
      ← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg (weight_pos _).le _))]
    exact ENNReal.ofReal_le_ofReal key
  calc ENNReal.ofReal (weight n ^ s) * (‖q n - q m‖ₑ * ‖b (n - m) (c m)‖ₑ)
      = ENNReal.ofReal (weight n ^ s) * ‖q n - q m‖ₑ * ‖b (n - m) (c m)‖ₑ := by ring
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (weight (n - m) ^ (s.natAbs + p)) *
        ENNReal.ofReal (weight m ^ t) * (‖b (n - m)‖ₑ * ‖c m‖ₑ) :=
        mul_le_mul' h1 ((b (n - m)).le_opENorm _)
    _ = _ := by ring

end EllipticTorus
