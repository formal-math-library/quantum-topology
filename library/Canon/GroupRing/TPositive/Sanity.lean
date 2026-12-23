import Canon.GroupRing.TPositive
import Canon.Lemmas.GroupRing.Basic
import Canon.Lemmas.GroupRing.TPositive
import Canon.RingTheory.MonoidAlgebra.TExpansion
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `t`-positive and `t`-negative elements

* the definitions unfold to the source's form `g ∈ t ^ K * Tors H` with `K > 0` (resp.
  `K < 0`);
* `t` is `t`-positive and `t⁻¹` is `t`-negative; inversion exchanges the two notions; products
  of `t`-positive elements are `t`-positive;
* when `t` has infinite order, elements of finite order are neither `t`-positive nor
  `t`-negative, and no element is both; when moreover `t` generates `H` modulo torsion, every
  element of infinite order is `t`-positive or `t`-negative;
* in `ℤ` with `t = 1` the positive elements are the positive integers; with `t = 2`, the
  element `1` is neither positive nor negative;
* in `ℤ × ℤ/2` with `t = (1, 0)` the `t`-positive elements are the `(a, b)` with `a > 0`;
* both notions are read off in `H / Tors H`, and depend only on the class of `t` there;
* `IsTLE` is the usual order of `ℤ` for `t = 1`.
-/

namespace GroupRing.TPositiveSanity

open GroupRing

/-- `g` is `t`-positive iff `g = t ^ K * τ` with `K > 0` and `τ` of finite order. -/
theorem isTPositive_iff (H : Type*) [CommGroup H] (t g : H) :
    IsTPositive t g ↔ ∃ K : ℤ, 0 < K ∧ ∃ τ : H, IsOfFinOrder τ ∧ g = t ^ K * τ := by
  constructor
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, g / t ^ K, h, by rw [mul_div_cancel]⟩
  · rintro ⟨K, hK, τ, hτ, rfl⟩
    exact ⟨K, hK, by rwa [mul_div_cancel_left]⟩

/-- `g` is `t`-negative iff `g = t ^ K * τ` with `K < 0` and `τ` of finite order. -/
theorem isTNegative_iff (H : Type*) [CommGroup H] (t g : H) :
    IsTNegative t g ↔ ∃ K : ℤ, K < 0 ∧ ∃ τ : H, IsOfFinOrder τ ∧ g = t ^ K * τ := by
  constructor
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, g / t ^ K, h, by rw [mul_div_cancel]⟩
  · rintro ⟨K, hK, τ, hτ, rfl⟩
    exact ⟨K, hK, by rwa [mul_div_cancel_left]⟩

/-- `t` is `t`-positive. -/
theorem self_isTPositive (H : Type*) [CommGroup H] (t : H) : IsTPositive t t :=
  isTPositive_self

/-- `t⁻¹` is `t`-negative. -/
theorem isTNegative_inv_self (H : Type*) [CommGroup H] (t : H) : IsTNegative t t⁻¹ := by
  rw [isTNegative_iff_isTPositive_inv, inv_inv]
  exact isTPositive_self

/-- `g` is `t`-negative iff `g⁻¹` is `t`-positive. -/
theorem isTNegative_iff_inv (H : Type*) [CommGroup H] (t g : H) :
    IsTNegative t g ↔ IsTPositive t g⁻¹ :=
  isTNegative_iff_isTPositive_inv

/-- The product of two `t`-positive elements is `t`-positive. -/
theorem isTPositive_mul (H : Type*) [CommGroup H] (t g g' : H) (h : IsTPositive t g)
    (h' : IsTPositive t g') : IsTPositive t (g * g') :=
  h.mul h'

/-- If `t` has infinite order, no element is both `t`-positive and `t`-negative. -/
theorem not_isTPositive_and_isTNegative (H : Type*) [CommGroup H] (t g : H)
    (ht : ¬ IsOfFinOrder t) : ¬ (IsTPositive t g ∧ IsTNegative t g) :=
  fun h => not_isTNegative_of_isTPositive ht h.1 h.2

/-- If `t` has infinite order, an element of finite order is neither `t`-positive nor
`t`-negative. -/
theorem not_isTPositive_of_isOfFinOrder (H : Type*) [CommGroup H] (t g : H)
    (ht : ¬ IsOfFinOrder t) (hg : IsOfFinOrder g) : ¬ IsTPositive t g ∧ ¬ IsTNegative t g := by
  refine ⟨fun h => h.not_isOfFinOrder ht hg, fun h => ?_⟩
  rw [isTNegative_iff_isTPositive_inv] at h
  exact h.not_isOfFinOrder ht hg.inv

/-- In the infinite cyclic group with generator `t`, the `t`-positive elements are the
positive powers of `t`. -/
theorem isTPositive_int_iff (k : ℤ) :
    IsTPositive (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd k) ↔ 0 < k := by
  constructor
  · rintro ⟨K, hK, h⟩
    rw [← ofAdd_zsmul, ← ofAdd_sub, isOfFinOrder_ofAdd_int_iff] at h
    simp only [smul_eq_mul, mul_one] at h
    omega
  · intro hk
    refine ⟨k, hk, ?_⟩
    rw [← ofAdd_zsmul, ← ofAdd_sub, isOfFinOrder_ofAdd_int_iff]
    simp

/-- In the infinite cyclic group with generator `t`, the `t`-negative elements are the
negative powers of `t`. -/
theorem isTNegative_int_iff (k : ℤ) :
    IsTNegative (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd k) ↔ k < 0 := by
  constructor
  · rintro ⟨K, hK, h⟩
    rw [← ofAdd_zsmul, ← ofAdd_sub, isOfFinOrder_ofAdd_int_iff] at h
    simp only [smul_eq_mul, mul_one] at h
    omega
  · intro hk
    refine ⟨k, hk, ?_⟩
    rw [← ofAdd_zsmul, ← ofAdd_sub, isOfFinOrder_ofAdd_int_iff]
    simp

/-- In `ℤ` with `t = 2`, which does not generate, the element `1` has infinite order but is
neither `t`-positive nor `t`-negative. -/
theorem not_isTPositive_two_one :
    ¬ IsTPositive (Multiplicative.ofAdd (2 : ℤ)) (Multiplicative.ofAdd 1) ∧
      ¬ IsTNegative (Multiplicative.ofAdd (2 : ℤ)) (Multiplicative.ofAdd 1) := by
  constructor
  · rintro ⟨K, hK, h⟩
    rw [← ofAdd_zsmul, ← ofAdd_sub, isOfFinOrder_ofAdd_int_iff] at h
    simp only [smul_eq_mul] at h
    omega
  · rintro ⟨K, hK, h⟩
    rw [← ofAdd_zsmul, ← ofAdd_sub, isOfFinOrder_ofAdd_int_iff] at h
    simp only [smul_eq_mul] at h
    omega

/-- In `ℤ × ℤ/2` with `t = (1, 0)`, the `t`-positive elements are the `(a, b)` with `a > 0`. -/
theorem isTPositive_int_prod_zmod_two_iff (a : ℤ) (b : ZMod 2) :
    IsTPositive (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)) (Multiplicative.ofAdd (a, b)) ↔
      0 < a := by
  constructor
  · rintro ⟨K, hK, h⟩
    rw [← ofAdd_zsmul, ← ofAdd_sub, Prod.smul_mk, Prod.mk_sub_mk,
      isOfFinOrder_ofAdd_int_prod_iff] at h
    simp only [smul_eq_mul, mul_one] at h
    omega
  · intro ha
    refine ⟨a, ha, ?_⟩
    rw [← ofAdd_zsmul, ← ofAdd_sub, Prod.smul_mk, Prod.mk_sub_mk,
      isOfFinOrder_ofAdd_int_prod_iff]
    simp

/-- If every element of `H` is a power of `t` times an element of finite order, every element
is of finite order, `t`-positive or `t`-negative. -/
theorem isOfFinOrder_or_isTPositive_or_isTNegative (H : Type*) [CommGroup H] (t : H)
    (hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K)) (g : H) :
    IsOfFinOrder g ∨ IsTPositive t g ∨ IsTNegative t g := by
  obtain ⟨K, hK⟩ := hgen g
  rcases lt_trichotomy K 0 with h | rfl | h
  · exact Or.inr (Or.inr ⟨K, h, hK⟩)
  · rw [zpow_zero, div_one] at hK
    exact Or.inl hK
  · exact Or.inr (Or.inl ⟨K, h, hK⟩)

/-- An element is `t`-positive if its class in `H / Tors H` is a positive power of that of `t`. -/
theorem isTPositive_iff_quotient (H : Type*) [CommGroup H] (t g : H) :
    IsTPositive t g ↔
      ∃ K : ℤ, 0 < K ∧ (g : H ⧸ CommGroup.torsion H) = (t : H ⧸ CommGroup.torsion H) ^ K := by
  refine exists_congr fun K => and_congr_right fun _ => ?_
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_iff_div_mem]
  rfl

/-- An element is `t`-negative if its class in `H / Tors H` is a negative power of that of `t`. -/
theorem isTNegative_iff_quotient (H : Type*) [CommGroup H] (t g : H) :
    IsTNegative t g ↔
      ∃ K : ℤ, K < 0 ∧ (g : H ⧸ CommGroup.torsion H) = (t : H ⧸ CommGroup.torsion H) ^ K := by
  refine exists_congr fun K => and_congr_right fun _ => ?_
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_iff_div_mem]
  rfl

/-- The signs of the elements depend only on the class of `t` in `H / Tors H`. -/
theorem isTPositive_congr (H : Type*) [CommGroup H] {t t' : H} (h : IsOfFinOrder (t' / t)) (g : H) :
    (IsTPositive t' g ↔ IsTPositive t g) ∧ (IsTNegative t' g ↔ IsTNegative t g) := by
  have h1 : (t' : H ⧸ CommGroup.torsion H) = t := QuotientGroup.eq_iff_div_mem.2 h
  rw [isTPositive_iff_quotient, isTPositive_iff_quotient, isTNegative_iff_quotient,
    isTNegative_iff_quotient, h1]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- For a generator `t` of `H / Tors H` the other generator `t⁻¹` exchanges the signs. -/
theorem isTPositive_inv_iff (H : Type*) [CommGroup H] (t g : H) :
    IsTPositive t⁻¹ g ↔ IsTNegative t g := by
  constructor <;> rintro ⟨K, hK, h⟩ <;> refine ⟨-K, by omega, ?_⟩
  · rwa [zpow_neg, ← inv_zpow]
  · rwa [zpow_neg, inv_zpow, inv_inv]

/-- The relation `IsTLE` is the order of the integers. -/
theorem isTLE_int_iff (a b : ℤ) :
    IsTLE (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      a ≤ b := by
  have h : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [isOfFinOrder_ofAdd_int_iff]
    exact one_ne_zero
  rw [IsTLE, ← ofAdd_sub, isTPositive_int_iff, Multiplicative.ofAdd.injective.eq_iff]
  constructor
  · rintro (h | h) <;> omega
  · intro h'
    exact h'.eq_or_lt.imp_right fun h' => ⟨h, by omega⟩

/-- In `ℤ × ℤ/2` the elements `(a, 0)` and `(a, 1)` are not comparable. -/
theorem isTLE_int_prod_zmod_two_iff (a a' : ℤ) (b b' : ZMod 2) :
    IsTLE (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)) (Multiplicative.ofAdd (a, b))
      (Multiplicative.ofAdd (a', b')) ↔ (a = a' ∧ b = b') ∨ a < a' := by
  have h : ¬ IsOfFinOrder (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)) := by
    rw [isOfFinOrder_ofAdd_int_prod_iff]
    exact one_ne_zero
  rw [IsTLE, ← ofAdd_sub, Prod.mk_sub_mk, isTPositive_int_prod_zmod_two_iff,
    Multiplicative.ofAdd.injective.eq_iff, Prod.mk.injEq, and_iff_right h, sub_pos]

/-- The notions of `Canon/RingTheory/MonoidAlgebra/TExpansion.lean` are the same. -/
theorem isTPositive_iff_monoidAlgebra (H : Type*) [CommGroup H] (t g : H) :
    (IsTPositive t g ↔ MonoidAlgebra.IsTPositive t g) ∧
      (IsTNegative t g ↔ MonoidAlgebra.IsTNegative t g) := by
  simp only [IsTPositive, IsTNegative, MonoidAlgebra.IsTPositive, MonoidAlgebra.IsTNegative,
    div_eq_mul_inv, zpow_neg, and_self]

end GroupRing.TPositiveSanity
