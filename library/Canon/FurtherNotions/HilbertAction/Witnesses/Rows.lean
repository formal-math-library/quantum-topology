/-
The operators of the flags of ideals on the empty subscheme: the coefficients of the rows.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.Characters
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagCoefficients
import Canon.Lemmas.FurtherNotions.HilbertAction.Numberings
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Mathlib.Algebra.Field.GeomSum

/-!
# The coefficient of a row

Between the empty diagram and a row there is one standard Young tableau, so the coefficient of a row
in the image of the empty subscheme is a product.

## Main results

* `FurtherNotions.HilbertActionTests.weight_row`: the weights of the boxes of the tableau of a row.
* `FurtherNotions.HilbertActionTests.flagCoefficient_row`: the coefficients of the rows.
-/

noncomputable section

namespace FurtherNotions.HilbertActionTests

open Finset HilbertAction

variable {K : Type*} [Field K] {q t : K} {N : ℕ} {μ : YoungDiagram}

/-! ### The tableau -/

/-- The boxes of a row. -/
theorem cells_row (hμ : ∀ b : ℕ × ℕ, b ∈ μ ↔ b.1 = 0 ∧ b.2 < N) :
    μ.cells \ (⊥ : YoungDiagram).cells = (Icc 1 N).image fun i => ((0, N - i) : ℕ × ℕ) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.cells_bot, sdiff_empty, YoungDiagram.mem_cells, hμ, mem_image]
  constructor
  · rintro ⟨h0, h⟩
    simp only at h0 h
    exact ⟨N - j, by rw [mem_Icc]; omega, by simp only [Prod.mk.injEq]; omega⟩
  · rintro ⟨k, hk, h⟩
    rw [mem_Icc] at hk
    simp only [Prod.mk.injEq] at h ⊢
    omega

/-- They form a chain. -/
theorem row_le_iff : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N,
    ((0, N - i) : ℕ × ℕ) ≤ (0, N - j) ↔ j ≤ i := by
  intro i hi j hj
  rw [mem_Icc] at hi hj
  rw [Prod.mk_le_mk]
  omega

/-- The weights of the boxes of a row, from the right to the left. -/
theorem weight_row (hμ : ∀ b : ℕ × ℕ, b ∈ μ ↔ b.1 = 0 ∧ b.2 < N) (e : SkewTableau ⊥ μ N) :
    e.weight q t = fun i => if i ∈ Icc 1 N then q ^ (N - i) else 1 := funext fun i => by
  rw [SkewTableau.weight]
  split_ifs with h
  · rw [numbering_eq row_le_iff (cells_row hμ) e.1 e.2 ⟨i, h⟩, boxWeight, pow_zero, mul_one]
  · rfl

/-- A row has one standard Young tableau. -/
theorem card_row (hμ : ∀ b : ℕ × ℕ, b ∈ μ ↔ b.1 = 0 ∧ b.2 < N) :
    Fintype.card (SkewTableau ⊥ μ N) = 1 :=
  card_numberings row_le_iff (cells_row hμ)

/-- The class of the tangent space at the fixed point of a row. -/
theorem tangentClass_row (hμ : ∀ b : ℕ × ℕ, b ∈ μ ↔ b.1 = 0 ∧ b.2 < N) :
    tangentClass q t μ = ∏ a ∈ range N, (1 - q ^ a * t⁻¹) * (1 - q⁻¹ ^ (a + 1)) := by
  have hr : μ.rowLen 0 = N := SymmetricFunction.SmallDiagrams.rowLen_eq fun j => by simp [hμ]
  have hc : ∀ j < N, μ.colLen j = 1 := fun j hj =>
    SymmetricFunction.SmallDiagrams.colLen_eq fun i => by simp [hμ, hj]
  have e : μ.cells = (range N).image fun j => ((0, j) : ℕ × ℕ) := by
    ext ⟨i, j⟩
    simp [hμ, eq_comm, and_comm]
  rw [tangentClass, e, prod_image fun i _ j _ h => congrArg Prod.snd h, ← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [hr, hc _ (by omega), show N - (N - 1 - j) - 1 = j by omega,
    show N - (N - 1 - j) = j + 1 by omega, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one]

/-! ### The factors of the coefficient -/

/-- Reversing a product over `1, …, N`. -/
theorem prod_Icc_sub {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ i ∈ Icc 1 N, f (N - i) = ∏ a ∈ range N, f a := by
  refine prod_nbij' (fun i => N - i) (fun a => N - a) ?_ ?_ ?_ ?_ fun _ _ => rfl
  all_goals simp only [mem_Icc, mem_range]; omega

/-- The values of `ω` at inverses. -/
theorem inv_shuffleFactor_inv {x : K} (hx : x ≠ 0) :
    (shuffleFactor q t x⁻¹)⁻¹ = (1 - q * x) * (1 - t * x) / ((1 - x) * (1 - q * t * x)) := by
  have h : ∀ c, x⁻¹ - c = (1 - c * x) / x := fun c => by field_simp
  rw [shuffleFactor, h, h, h, h, div_mul_div_comm, div_mul_div_comm, div_div_div_cancel_right₀
    (mul_ne_zero hx hx), inv_div, one_mul]

/-- The factors `ω` of a box of a row and the next `b` boxes to its left. -/
theorem prod_shuffleFactor_left (hq : q ≠ 0) (h1 : ∀ d : ℕ, 0 < d → 1 - q ^ d ≠ 0)
    (h2 : ∀ d : ℕ, 1 - q ^ d * t ≠ 0) (i a b : ℕ) (hb : b ≤ a) :
    ∏ j ∈ Ioc i (i + b), (shuffleFactor q t (q ^ (i + a - j) / q ^ a))⁻¹ =
      (1 - q ^ (b + 1)) * (1 - q * t) / ((1 - q) * (1 - q ^ (b + 1) * t)) := by
  have n1 : 1 - q ≠ 0 := pow_one q ▸ h1 1 one_pos
  induction b with
  | zero =>
    have := h2 1
    rw [pow_one] at this
    simp [n1, this]
  | succ b ih =>
    have e : q ^ (i + a - (i + b + 1)) / q ^ a = (q ^ (b + 1))⁻¹ := by
      rw [show i + a - (i + b + 1) = a - (b + 1) by omega, pow_sub₀ q hq hb, mul_comm,
        mul_div_assoc, div_self (pow_ne_zero _ hq), mul_one]
    rw [← add_assoc, prod_Ioc_succ_top (by omega), ih (by omega), e,
      inv_shuffleFactor_inv (pow_ne_zero _ hq)]
    have m1 := h1 (b + 1) b.succ_pos
    have m2 := h2 (b + 1)
    have m3 := h2 (b + 1 + 1)
    rw [pow_succ q (b + 1)] at m3 ⊢
    generalize q ^ (b + 1) = x at *
    rw [show 1 - q * t * x = 1 - x * q * t by ring, show 1 - t * x = 1 - x * t by ring,
      show 1 - q * x = 1 - x * q by ring]
    field_simp

/-- Summation by parts. -/
theorem sum_mul_sub (f : ℕ → ℤ) (hf : f 0 = 0) (N : ℕ) :
    ∑ i ∈ Icc 1 N, ((N - i : ℕ) : ℤ) * (f i - f (i - 1)) = ∑ i ∈ range N, f i := by
  have h : ∀ N, ∑ i ∈ Icc 1 N, (f i - f (i - 1)) = f N := fun N => by
    induction N with
    | zero => simp [hf]
    | succ N ih => rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, add_sub_cancel]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← ih, sum_Icc_succ_top (by omega), Nat.sub_self, Nat.cast_zero, zero_mul,
      add_zero, ← h N, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.sub_add_comm (mem_Icc.1 hi).2]
    push_cast
    ring

variable {χ : ℕ → K} (hq : q ≠ 0) (hχ : ∀ i ∈ Icc 1 N, χ i = q ^ (N - i))

include hq hχ

/-- The quotients of the weights of neighbouring boxes. -/
theorem weight_div_row {i : ℕ} (hi : i ∈ Ico 1 N) : χ (i + 1) / χ i = q⁻¹ := by
  rw [mem_Ico] at hi
  rw [hχ _ (by rw [mem_Icc]; omega), hχ _ (by rw [mem_Icc]; omega),
    show N - i = N - (i + 1) + 1 by omega, pow_succ, div_mul_eq_div_div,
    div_self (pow_ne_zero _ hq), one_div]

/-- The sum over the multiples of the slope. -/
theorem sum_row {k : ℕ} (hk : N / k * k = N) (hn : 0 < N / k) :
    ∑ j ∈ range k, (q * t) ^ j * ∏ r ∈ Icc 1 j, χ (N / k * (k - r) + 1) / χ (N / k * (k - r)) =
      ∑ j ∈ range k, t ^ j := by
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [prod_congr rfl fun r hr => weight_div_row hq hχ ?_, prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, mul_pow, inv_pow, mul_comm (q ^ j),
    mul_inv_cancel_right₀ (pow_ne_zero _ hq)]
  rw [mem_Icc] at hr
  have m1 : N / k ≤ N / k * (k - r) := Nat.le_mul_of_pos_right _ (by omega)
  have m2 : N / k * (k - r) + N / k * r = N := by rw [← mul_add, Nat.sub_add_cancel (by omega), hk]
  have m3 : N / k ≤ N / k * r := Nat.le_mul_of_pos_right _ (by omega)
  rw [mem_Ico]
  omega

/-- The factors of the line bundles. -/
theorem prod_lineBundle_row (M : ℤ) :
    ∏ i ∈ Icc 1 N, χ i ^ (i * (M - N) / N - (i - 1) * (M - N) / N) * (q * t * χ i - 1) =
      q ^ (∑ i ∈ range N, i * M / N) * ∏ a ∈ range N, (q ^ a)⁻¹ * (q ^ (a + 1) * t - 1) := by
  have hs : ∀ (s : Finset ℕ) (f : ℕ → ℤ), ∏ i ∈ s, q ^ f i = q ^ ∑ i ∈ s, f i := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, sum_insert ha, zpow_add₀ hq, ih]
  rw [← sum_mul_sub (fun i => i * M / N) (by simp) N, ← hs, ← prod_Icc_sub, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (by have := mem_Icc.1 hi; omega)
  rw [mul_sub (i : ℤ) M, mul_sub (i - 1 : ℤ) M, Int.sub_mul_ediv_right _ _ hN,
    Int.sub_mul_ediv_right _ _ hN, sub_sub_sub_comm, sub_sub_cancel, hχ i hi,
    zpow_sub_one₀ (pow_ne_zero _ hq), Nat.cast_pred (mem_Icc.1 hi).1, zpow_mul, zpow_natCast,
    pow_succ]
  field_simp

/-- The factors `ω` of the pairs of boxes. -/
theorem prod_shuffleFactor_row (h1 : ∀ d : ℕ, 0 < d → 1 - q ^ d ≠ 0)
    (h2 : ∀ d : ℕ, 1 - q ^ d * t ≠ 0) :
    ∏ i ∈ Icc 1 N, ∏ j ∈ Ioc i N, (shuffleFactor q t (χ j / χ i))⁻¹ =
      ∏ a ∈ range N, (1 - q ^ (a + 1)) * (1 - q * t) / ((1 - q) * (1 - q ^ (a + 1) * t)) := by
  rw [← prod_Icc_sub]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_Icc.1 hi
  rw [← prod_shuffleFactor_left hq h1 h2 i _ _ le_rfl, Nat.add_sub_cancel' hi'.2]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_Ioc] at hj
  rw [hχ i hi, hχ j (by rw [mem_Icc]; omega)]

omit hq hχ

/-! ### The coefficient -/

variable [CharZero K]

/-- The coefficient of a row in the image of the empty subscheme. -/
theorem flagCoefficient_row (hqt : AlgebraicIndependent ℚ ![q, t]) (hN : 0 < N)
    (hμ : ∀ b : ℕ × ℕ, b ∈ μ ↔ b.1 = 0 ∧ b.2 < N) (M : ℤ) :
    (-t) ^ N / ((q - 1) * (1 - t)) * flagCoefficient q t N (M - N) ⊥ μ =
      q ^ (∑ i ∈ range N, i * M / N) /
        ((q ^ Int.gcd N M - 1) * ∏ a ∈ range N, (1 - q ^ a * t⁻¹)) := by
  have hq : q ≠ 0 := hqt.ne_zero 0
  have ht : t ≠ 0 := hqt.ne_zero 1
  have hne : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → 1 - q ^ a * t ^ b ≠ 0 := fun a b => one_sub_ne_zero hqt
  have h1 : ∀ d : ℕ, 0 < d → 1 - q ^ d ≠ 0 := fun d hd => by
    simpa using hne d 0 (by omega)
  have h2 : ∀ d : ℕ, 1 - q ^ d * t ≠ 0 := fun d => by simpa using hne d 1 (by omega)
  have h3 : ∀ d : ℕ, 0 < d → 1 - t ^ d ≠ 0 := fun d hd => by
    simpa using hne 0 d (by omega)
  have h4 : ∀ d : ℕ, 1 - q ^ d * t⁻¹ ≠ 0 := fun d => by simpa using hne d (-1) (by omega)
  obtain ⟨χ, hχ⟩ : ∃ χ : ℕ → K, χ = fun i => if i ∈ Icc 1 N then q ^ (N - i) else 1 := ⟨_, rfl⟩
  have hw : ∀ e : SkewTableau ⊥ μ N, e.weight q t = χ := fun e => (weight_row hμ e).trans hχ.symm
  replace hχ : ∀ i ∈ Icc 1 N, χ i = q ^ (N - i) := fun i hi => by rw [hχ]; exact if_pos hi
  set k := Int.gcd N M with hk
  have hk0 : 0 < k := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have hkN : N / k * k = N := Nat.div_mul_cancel (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_left _ _))
  have hn0 : 0 < N / k := Nat.div_pos (Nat.le_of_dvd hN ⟨N / k, by rw [mul_comm, hkN]⟩) hk0
  have n1 : 1 - q ≠ 0 := pow_one q ▸ h1 1 one_pos
  have n2 : 1 - t ≠ 0 := pow_one t ▸ h3 1 one_pos
  have n3 : 1 - q * t ≠ 0 := by simpa using h2 1
  -- the denominators
  have e3 : ∏ i ∈ Ico 1 N, (1 - q * t * (χ (i + 1) / χ i)) = (1 - t) ^ N / (1 - t) := by
    rw [prod_congr rfl fun i hi => by rw [weight_div_row hq hχ hi, mul_comm q,
      mul_inv_cancel_right₀ hq], prod_const, Nat.card_Ico, eq_div_iff n2, pow_sub_one_mul hN.ne']
  -- the factors of the boxes
  have key : (-t) ^ N * ((q - 1) * (t - 1) / (q * t * (q * t - 1))) ^ N *
      (∏ a ∈ range N, (1 - q ^ a * t⁻¹) * (1 - q⁻¹ ^ (a + 1)))⁻¹ *
      (∏ a ∈ range N, (q ^ a)⁻¹ * (q ^ (a + 1) * t - 1)) * ((1 - t) ^ N)⁻¹ *
      (∏ a ∈ range N, (1 - q ^ (a + 1)) * (1 - q * t) / ((1 - q) * (1 - q ^ (a + 1) * t))) =
      (∏ a ∈ range N, (1 - q ^ a * t⁻¹))⁻¹ := by
    have hc : ∀ x : K, x ^ N = ∏ a ∈ range N, x := fun x => by rw [prod_const, card_range]
    rw [hc, hc, hc, ← prod_inv_distrib, ← prod_inv_distrib, ← prod_inv_distrib, ← prod_mul_distrib,
      ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    have m1 := h4 a
    have m2 := h1 (a + 1) a.succ_pos
    have m3 := h2 (a + 1)
    have m4 : q ^ a ≠ 0 := pow_ne_zero _ hq
    rw [inv_pow]
    rw [pow_succ] at m2 m3 ⊢
    generalize q ^ a = x at *
    rw [show 1 - (x * q)⁻¹ = - (1 - x * q) / (x * q) by field_simp; ring,
      show q - 1 = - (1 - q) by ring, show t - 1 = - (1 - t) by ring,
      show q * t - 1 = - (1 - q * t) by ring, show x * q * t - 1 = - (1 - x * q * t) by ring]
    clear e3
    generalize 1 - x * q * t = c1 at *
    generalize 1 - x * q = c2 at *
    generalize 1 - q * t = c3 at *
    generalize 1 - x * t⁻¹ = c4 at *
    generalize 1 - q = c5 at *
    generalize 1 - t = c6 at *
    field_simp
  simp only [flagCoefficient, bot_le, if_true, hw, sum_const, card_univ, card_row hμ, one_smul,
    YoungDiagram.cells_bot, prod_empty, prod_const_one, mul_one]
  rw [Int.gcd_sub_self_right, ← hk, sum_row hq hχ hkN hn0, prod_lineBundle_row hq hχ, e3,
    prod_shuffleFactor_row hq hχ h1 h2, tangentClass_row hμ,
    show tangentClass q t ⊥ = 1 by simp [tangentClass],
    geom_sum_eq (fun e => n2 (by rw [e, sub_self])), ← div_div _ (q ^ k - 1), div_eq_mul_inv _
    (∏ a ∈ range N, (1 - q ^ a * t⁻¹)), ← key, show t - 1 = -(1 - t) by ring,
    show q - 1 = -(1 - q) by ring, show t ^ k - 1 = -(1 - t ^ k) by ring,
    show q ^ k - 1 = -(1 - q ^ k) by ring, one_div]
  have n4 := h3 k hk0
  have n5 := h1 k hk0
  have n6 : (1 - t) ^ N ≠ 0 := pow_ne_zero _ n2
  clear e3 key
  generalize (∏ a ∈ range N, (1 - q ^ a * t⁻¹) * (1 - q⁻¹ ^ (a + 1)))⁻¹ = c1 at *
  generalize (1 - t) ^ N = c2 at *
  generalize (-(1 - q) * -(1 - t) / (q * t * (q * t - 1))) ^ N = c3 at *
  generalize (-t) ^ N = c4 at *
  generalize ∏ a ∈ range N, (q ^ a)⁻¹ * (q ^ (a + 1) * t - 1) = c7 at *
  generalize ∏ a ∈ range N, (1 - q ^ (a + 1)) * (1 - q * t) / ((1 - q) * (1 - q ^ (a + 1) * t)) = c8
    at *
  generalize 1 - q = c5 at *
  generalize 1 - t = c6 at *
  field_simp

end FurtherNotions.HilbertActionTests

end
