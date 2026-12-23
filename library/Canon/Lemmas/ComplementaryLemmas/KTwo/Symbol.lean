/-
The relations between the symbols in the second K-group of a field.
-/
import Canon.Analysis.Complex.TopologicalRecursion.MarkedPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Symbols in the second K-group of a field

## Main results

* `ComplementaryLemmas.KTwo.symbol_mul_left`, `ComplementaryLemmas.KTwo.symbol_mul_right`: the symbol is bilinear.
* `ComplementaryLemmas.KTwo.symbol_of_add_eq_one`: the relation of Steinberg.
* `ComplementaryLemmas.KTwo.lift`: a bilinear map with the relation of Steinberg factors through it.
* `ComplementaryLemmas.KTwo.map`: a homomorphism of fields induces one of the groups.
* `ComplementaryLemmas.KTwo.symbol_eq_zero_of_figureEight`: the symbol of the eigenvalues of the meridian
  and of the longitude of the figure-eight knot is zero.
-/

noncomputable section

namespace ComplementaryLemmas.KTwo

variable {F : Type*} [Field F]

/-- The symbol is multiplicative in the first argument. -/
theorem symbol_mul_left (a b c : Fˣ) : symbol (a * b) c = symbol a c + symbol b c := by
  rw [symbol, ofMul_mul, TensorProduct.add_tmul]
  rfl

/-- The symbol is multiplicative in the second argument. -/
theorem symbol_mul_right (a b c : Fˣ) : symbol a (b * c) = symbol a b + symbol a c := by
  rw [symbol, ofMul_mul, TensorProduct.tmul_add]
  rfl

/-- The symbol with `1` in the first place. -/
theorem symbol_one_left (a : Fˣ) : symbol 1 a = 0 := by
  have h := symbol_mul_left 1 1 a
  rwa [one_mul, left_eq_add] at h

/-- The symbol with `1` in the second place. -/
theorem symbol_one_right (a : Fˣ) : symbol a 1 = 0 := by
  have h := symbol_mul_right a 1 1
  rwa [one_mul, left_eq_add] at h

/-- The symbol of an inverse in the first place. -/
theorem symbol_inv_left (a b : Fˣ) : symbol a⁻¹ b = -symbol a b := by
  rw [eq_neg_iff_add_eq_zero, ← symbol_mul_left, inv_mul_cancel, symbol_one_left]

/-- The symbol of an inverse in the second place. -/
theorem symbol_inv_right (a b : Fˣ) : symbol a b⁻¹ = -symbol a b := by
  rw [eq_neg_iff_add_eq_zero, ← symbol_mul_right, inv_mul_cancel, symbol_one_right]

/-- The relation of Steinberg. -/
theorem symbol_of_add_eq_one {a b : Fˣ} (h : (a + b : F) = 1) : symbol a b = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨a, b, h, rfl⟩)

/-- The symbol of a number and its negative. -/
theorem symbol_neg_self (a : Fˣ) : symbol a (-a) = 0 := by
  by_cases h : (a : F) = 1
  · rw [Units.val_eq_one.1 h, symbol_one_left]
  · have h0 : (1 - a : F) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h1 : (1 - (a : F)⁻¹) ≠ 0 := fun h1 => h (inv_eq_one.1 (sub_eq_zero.1 h1).symm)
    have h2 : -a = Units.mk0 _ h0 * (Units.mk0 _ h1)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      ext
      have h3 := a.ne_zero
      push_cast [Units.val_mk0]
      field_simp
      ring
    have h3 : symbol a (Units.mk0 _ h0) = 0 := symbol_of_add_eq_one (by simp)
    have h4 : symbol a⁻¹ (Units.mk0 _ h1) = 0 := symbol_of_add_eq_one (by simp)
    rw [symbol_inv_left, neg_eq_zero] at h4
    rw [h2, symbol_mul_right, symbol_inv_right, h3, h4, neg_zero, add_zero]

/-- The symbol of a number with itself. -/
theorem symbol_self (a : Fˣ) : symbol a a = symbol a (-1) := by
  nth_rw 2 [← neg_neg a]
  rw [← neg_one_mul (-a), symbol_mul_right, symbol_neg_self, add_zero]

/-- Twice the symbol with `-1` is zero. -/
theorem two_nsmul_symbol_neg_one (a : Fˣ) : 2 • symbol a (-1) = 0 := by
  rw [two_nsmul, ← symbol_mul_right, neg_one_mul, neg_neg, symbol_one_right]

/-- The symbol of two numbers `s` and `l` with the equation between the eigenvalues of the meridian,
squared, and of the longitude of the figure-eight knot is zero.  With `z = (s l + 1) / (1 - s ^ 2)`
and `w = s / (1 - z)` it is `l = z (z - 1)` and `l w (w - 1) = 1`. -/
theorem symbol_eq_zero_of_figureEight {s l : Fˣ} (hs : (s : F) ^ 2 ≠ 1)
    (h : (s : F) ^ 2 + l * (-1 + s + 2 * s ^ 2 + s ^ 3 - s ^ 4) + l ^ 2 * s ^ 2 = 0) :
    symbol s l = 0 := by
  have hs0 := s.ne_zero
  have hl0 := l.ne_zero
  have h1 : (1 - s ^ 2 : F) ≠ 0 := sub_ne_zero.2 hs.symm
  have h2 : (s + l : F) ≠ 0 := fun h2 => by
    have h3 : (s : F) * (1 - s ^ 2) ^ 2 = 0 := by
      rw [← h, eq_neg_of_add_eq_zero_right h2]
      ring
    exact (mul_ne_zero hs0 (pow_ne_zero 2 h1)) h3
  obtain ⟨z, hz⟩ : ∃ z : F, z = (s * l + 1) / (1 - s ^ 2) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : F, w = (s ^ 2 - 1) / (s + l) := ⟨_, rfl⟩
  have h3 : z * (z - 1) = l := by
    rw [hz]
    field_simp
    linear_combination h
  have h4 : (w * (w - 1)) * l = 1 := by
    rw [hw]
    field_simp
    linear_combination -h
  have h5 : w * (1 - z) = s := by
    rw [hw, hz]
    field_simp
    ring
  have hz0 : z ≠ 0 ∧ 1 - z ≠ 0 := by
    constructor <;> intro h0
    · exact hl0 (by rw [← h3, h0, zero_mul])
    · exact hs0 (by rw [← h5, h0, mul_zero])
  have hw0 : w ≠ 0 ∧ 1 - w ≠ 0 := by
    constructor <;> intro h0
    · exact hs0 (by rw [← h5, h0, zero_mul])
    · exact zero_ne_one (by rw [← h4, ← neg_sub, h0, neg_zero, mul_zero, zero_mul])
  have h6 : s = Units.mk0 w hw0.1 * Units.mk0 (1 - z) hz0.2 := Units.ext h5.symm
  have h7 : l = Units.mk0 z hz0.1 * -Units.mk0 (1 - z) hz0.2 := Units.ext (by
    push_cast [Units.val_mk0]
    linear_combination -h3)
  have h8 : l = (-Units.mk0 w hw0.1 * Units.mk0 (1 - w) hw0.2)⁻¹ := eq_inv_of_mul_eq_one_right
    (Units.ext (by
      push_cast [Units.val_mk0]
      linear_combination h4))
  have h9 : symbol (Units.mk0 w hw0.1) l = 0 := by
    rw [h8, symbol_inv_right, symbol_mul_right, symbol_neg_self, zero_add,
      symbol_of_add_eq_one (add_sub_cancel _ _), neg_zero]
  have h10 : symbol (Units.mk0 (1 - z) hz0.2) l = 0 := by
    rw [h7, symbol_mul_right, symbol_neg_self, add_zero, symbol_of_add_eq_one (sub_add_cancel _ _)]
  rw [h6, symbol_mul_left, h9, h10, add_zero]

/-! ### Maps from the group -/

/-- A bilinear function with the relation of Steinberg is a homomorphism from the second K-group. -/
def lift {A : Type*} [AddCommGroup A] (g : Fˣ → Fˣ → A)
    (h₁ : ∀ a b c, g (a * b) c = g a c + g b c) (h₂ : ∀ a b c, g a (b * c) = g a b + g a c)
    (h₃ : ∀ a b : Fˣ, (a + b : F) = 1 → g a b = 0) : KTwo F →ₗ[ℤ] A :=
  Submodule.liftQ _ (TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a : Additive Fˣ => AddMonoidHom.mk' (fun b : Additive Fˣ =>
      g a.toMul b.toMul) fun b c => h₂ a.toMul b.toMul c.toMul) fun a b =>
        AddMonoidHom.ext fun c => h₁ a.toMul b.toMul c.toMul)
    fun r m n => by rw [map_zsmul, map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply]).toIntLinearMap
    (Submodule.span_le.2 (by
      rintro _ ⟨a, b, hab, rfl⟩
      exact h₃ a b hab))

/-- Its value on symbols. -/
theorem lift_symbol {A : Type*} [AddCommGroup A] {g : Fˣ → Fˣ → A}
    (h₁ : ∀ a b c, g (a * b) c = g a c + g b c) (h₂ : ∀ a b c, g a (b * c) = g a b + g a c)
    (h₃ : ∀ a b : Fˣ, (a + b : F) = 1 → g a b = 0) (a b : Fˣ) :
    lift g h₁ h₂ h₃ (symbol a b) = g a b := rfl

/-- A homomorphism of fields induces one of the second K-groups. -/
def map {F' : Type*} [Field F'] (f : F →+* F') : KTwo F →ₗ[ℤ] KTwo F' :=
  lift (fun a b => symbol (Units.map f a) (Units.map f b))
    (fun a b c => by rw [map_mul, symbol_mul_left]) (fun a b c => by rw [map_mul, symbol_mul_right])
    fun a b h => symbol_of_add_eq_one (by simp [← map_add, h])

/-- Its value on symbols. -/
theorem map_symbol {F' : Type*} [Field F'] (f : F →+* F') (a b : Fˣ) :
    map f (symbol a b) = symbol (Units.map f a) (Units.map f b) :=
  lift_symbol _ _ _ a b

end ComplementaryLemmas.KTwo

end
