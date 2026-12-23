/-
The tame symbol of a place of a field.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.Symbol

/-!
# Tame symbols

At a place of a field, with a uniformiser, each element other than zero has an order and a leading
coefficient.  The tame symbol is a homomorphism from the second K-group.

## Main definitions

* `ComplementaryLemmas.KTwo.IsPlace v r`: the function `v` is the order at a place and `r` is the leading
  coefficient.
* `ComplementaryLemmas.KTwo.tameSymbol v r a b`: the tame symbol of `a` and `b`.
* `ComplementaryLemmas.KTwo.tame`: the homomorphism.

## Main results

* `ComplementaryLemmas.KTwo.IsPlace.isOfFinOrder`: the tame symbol of a torsion symbol is a root of unity.
-/

noncomputable section

namespace ComplementaryLemmas.KTwo

variable {F K : Type*} [Field F] [Field K] {v : Fˣ → ℤ} {r : Fˣ → Kˣ}

/-- The function `v` is the order at a place of the field `F` with residue field `K`, and `r` is the
leading coefficient with respect to a uniformiser. -/
structure IsPlace (v : Fˣ → ℤ) (r : Fˣ → Kˣ) : Prop where
  /-- The order of a product. -/
  order_mul : ∀ a b, v (a * b) = v a + v b
  /-- The leading coefficient of a product. -/
  coeff_mul : ∀ a b, r (a * b) = r a * r b
  /-- The leading coefficient of a constant. -/
  coeff_neg_one : r (-1) = -1
  /-- The order and the leading coefficient of a sum. -/
  add_of_lt : ∀ a b c : Fˣ, (a + b : F) = c → v a < v b → v c = v a ∧ r c = r a

/-- The tame symbol of two numbers. -/
def tameSymbol (v : Fˣ → ℤ) (r : Fˣ → Kˣ) (a b : Fˣ) : Kˣ :=
  (-1) ^ (v a * v b) * (r a ^ v b / r b ^ v a)

namespace IsPlace

variable (h : IsPlace v r)
include h

/-- The order of `1`. -/
theorem order_one : v 1 = 0 := by
  have h1 := h.order_mul 1 1
  rwa [mul_one, left_eq_add] at h1

/-- The leading coefficient of `1`. -/
theorem coeff_one : r 1 = 1 := by
  have h1 := h.coeff_mul 1 1
  rwa [mul_one, left_eq_mul] at h1

/-- The order of the negative. -/
theorem order_neg (a : Fˣ) : v (-a) = v a := by
  have h1 := h.order_mul (-1) (-1)
  rw [neg_one_mul, neg_neg, h.order_one] at h1
  rw [← neg_one_mul, h.order_mul]
  omega

/-- The leading coefficient of the negative. -/
theorem coeff_neg (a : Fˣ) : r (-a) = -r a := by
  rw [← neg_one_mul, h.coeff_mul, h.coeff_neg_one, neg_one_mul]

/-- The tame symbol has the relation of Steinberg. -/
theorem tameSymbol_of_add_eq_one {a b : Fˣ} (hab : (a + b : F) = 1) : tameSymbol v r a b = 1 := by
  have h1 : ∀ a b : Fˣ, (a + b : F) = 1 → v a < v b → v a = 0 ∧ r a = 1 := fun a b hab hlt => by
    have h2 := h.add_of_lt a b 1 hab hlt
    rw [h.order_one, h.coeff_one] at h2
    exact ⟨h2.1.symm, h2.2.symm⟩
  rcases lt_trichotomy (v a) (v b) with h2 | h2 | h2
  · obtain ⟨h3, h4⟩ := h1 a b hab h2
    simp [tameSymbol, h3, h4]
  · rcases lt_trichotomy (v a) 0 with h3 | h3 | h3
    · have h4 := (h.add_of_lt (-a) 1 b (by simp [← hab]) (by rwa [h.order_neg, h.order_one])).2
      rw [h.coeff_neg] at h4
      rw [tameSymbol, ← h2, h4, ← neg_one_mul (r a), mul_zpow, div_mul_cancel_right, ← zpow_neg,
        ← zpow_add, ← sub_eq_add_neg, ← mul_sub_one]
      exact (Int.even_mul_pred_self _).neg_one_zpow
    · simp [tameSymbol, ← h2, h3]
    · have h4 := (h.add_of_lt 1 (-a) b (by simp [← hab]) (by rwa [h.order_neg, h.order_one])).1
      rw [h.order_one] at h4
      omega
  · obtain ⟨h3, h4⟩ := h1 b a ((add_comm _ _).trans hab) h2
    simp [tameSymbol, h3, h4]

end IsPlace

/-- The tame symbol at a place. -/
def tame (h : IsPlace v r) : KTwo F →ₗ[ℤ] Additive Kˣ :=
  lift (fun a b => .ofMul (tameSymbol v r a b))
    (fun a b c => by
      rw [← ofMul_mul, tameSymbol, tameSymbol, tameSymbol, h.order_mul, h.coeff_mul,
        add_mul, zpow_add, mul_zpow, zpow_add, mul_div_mul_comm, mul_mul_mul_comm])
    (fun a b c => by
      rw [← ofMul_mul, tameSymbol, tameSymbol, tameSymbol, h.order_mul, h.coeff_mul,
        mul_add, zpow_add, mul_zpow, zpow_add, mul_div_mul_comm, mul_mul_mul_comm])
    fun a b hab => by rw [h.tameSymbol_of_add_eq_one hab, ofMul_one]

/-- Its value on symbols. -/
theorem tame_symbol (h : IsPlace v r) (a b : Fˣ) :
    tame h (symbol a b) = .ofMul (tameSymbol v r a b) :=
  lift_symbol _ _ _ a b

/-- The tame symbol of a torsion symbol is a root of unity. -/
theorem IsPlace.isOfFinOrder (h : IsPlace v r) {a b : Fˣ} (hab : IsOfFinAddOrder (symbol a b)) :
    IsOfFinOrder (tameSymbol v r a b) :=
  isOfFinAddOrder_ofMul_iff.1
    (tame_symbol h a b ▸ (tame h).toAddMonoidHom.isOfFinAddOrder hab)

end ComplementaryLemmas.KTwo

end
