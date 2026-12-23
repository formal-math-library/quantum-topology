import Canon.CharacterVariety.CharRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# The trace of a commutator of matrices that commute with a third matrix

If a 2 by 2 matrix `Z` of determinant one commutes with `A` and with `B`, then
`((tr Z)² - 4) • (A B - B A) = 0`: away from the locus `tr Z = ± 2` the matrix `Z` has two
distinct eigenvalues, and the matrices commuting with it commute with one another.  For matrices
of determinant one this gives `((tr Z)² - 4) (tr (A B A⁻¹ B⁻¹) - 2) = 0`, and, applied to the
universal representation, the relation `((tr z)² - 4) (tr (g h g⁻¹ h⁻¹) - 2) = 0` between the
trace functions of a group `Γ` in the universal character ring, for `z` commuting with `g` and
`h`.

In a group with the braid relation `x y x = y x y`, the square of `x y x` commutes with `x` and
`y`, and the word `x⁻³ y x y⁻¹ x y` is a commutator whose product with `x⁶` is that square.

## Main results

* `Matrix.trace_sq_sub_four_smul_mul_sub_mul`: the relation for 2 by 2 matrices.
* `Matrix.SpecialLinearGroup.trace_sq_sub_four_mul_trace_commutator_sub_two`: the relation for
  the trace of a commutator in `SL₂`.
* `CharacterVariety.CharRing.tr_sq_sub_four_mul_tr_commutator_sub_two`: the relation in the
  universal character ring.
* `CharacterVariety.commute_sq_left_of_braid`, `CharacterVariety.commute_sq_right_of_braid`,
  `CharacterVariety.word_eq_commutator_of_braid`, `CharacterVariety.pow_six_mul_word_of_braid`:
  the consequences of the braid relation.
* `CharacterVariety.exists_braid_pair_trace`: two matrices of `SL₂(ℂ)` with the braid relation
  for which the word `X⁻³ Y X Y⁻¹ X Y` has trace `-4097/64`.
-/

namespace Matrix

variable {R : Type*} [CommRing R]

/-- If `u₁ v₂ = u₂ v₁`, `u₁ v₃ = u₃ v₁`, `u₂ v₃ = u₃ v₂`, `u₁ w₂ = u₂ w₁`, `u₁ w₃ = u₃ w₁` and `u₂
w₃ = u₃ w₂`, then `(u₃ ^ 2 + 4 u₁ u₂) (v₁ w₂ - v₂ w₁) = 0`. -/
private theorem aux12 (u1 u2 u3 v1 v2 v3 w1 w2 w3 : R) (h12 : u1 * v2 = u2 * v1)
    (h13 : u1 * v3 = u3 * v1) (h23 : u2 * v3 = u3 * v2) (k12 : u1 * w2 = u2 * w1)
    (k13 : u1 * w3 = u3 * w1) (k23 : u2 * w3 = u3 * w2) :
    (u3 ^ 2 + 4 * u1 * u2) * (v1 * w2 - v2 * w1) = 0 := by
  linear_combination -(u3 * w2) * h13 - (u1 * v3) * k23 + (u3 * w1) * h23 + (u2 * v3) * k13 -
    4 * (u2 * w1) * h12 + 4 * (u2 * v1) * k12

/-- If `u₁ v₃ = u₃ v₁`, `u₁ w₂ = u₂ w₁`, `u₁ w₃ = u₃ w₁` and `u₂ w₃ = u₃ w₂`, then `(u₃ ^ 2 + 4 u₁
u₂) (v₁ w₃ - v₃ w₁) = 0`. -/
private theorem aux13 (u1 u2 u3 v1 v3 w1 w2 w3 : R)
    (h13 : u1 * v3 = u3 * v1) (k12 : u1 * w2 = u2 * w1)
    (k13 : u1 * w3 = u3 * w1) (k23 : u2 * w3 = u3 * w2) :
    (u3 ^ 2 + 4 * u1 * u2) * (v1 * w3 - v3 * w1) = 0 := by
  linear_combination -(u3 * w3) * h13 + (u3 * v3) * k13 + 4 * (u1 * v1) * k23 -
    4 * (u2 * w1) * h13 + 4 * (u3 * v1) * k12

/-- If `u₁ v₂ = u₂ v₁`, `u₁ v₃ = u₃ v₁`, `u₂ v₃ = u₃ v₂` and `u₂ w₃ = u₃ w₂`, then `(u₃ ^ 2 + 4 u₁
u₂) (v₂ w₃ - v₃ w₂) = 0`. -/
private theorem aux23 (u1 u2 u3 v1 v2 v3 w2 w3 : R) (h12 : u1 * v2 = u2 * v1)
    (h13 : u1 * v3 = u3 * v1) (h23 : u2 * v3 = u3 * v2)
    (k23 : u2 * w3 = u3 * w2) :
    (u3 ^ 2 + 4 * u1 * u2) * (v2 * w3 - v3 * w2) = 0 := by
  linear_combination -(u3 * w3) * h23 + (u3 * v3) * k23 + 4 * (u2 * w3) * h12 +
    4 * (u2 * v1) * k23 - 4 * (u2 * w2) * h13

/-- If a 2 by 2 matrix `Z` of determinant one commutes with `A` and with `B`, then
`(tr Z)² - 4` annihilates `A B - B A`. -/
theorem trace_sq_sub_four_smul_mul_sub_mul (Z A B : Matrix (Fin 2) (Fin 2) R) (hZ : Z.det = 1)
    (hA : Z * A = A * Z) (hB : Z * B = B * Z) :
    (Z.trace ^ 2 - 4) • (A * B - B * A) = 0 := by
  have a00 := congrFun (congrFun hA 0) 0
  have a01 := congrFun (congrFun hA 0) 1
  have a10 := congrFun (congrFun hA 1) 0
  have b00 := congrFun (congrFun hB 0) 0
  have b01 := congrFun (congrFun hB 0) 1
  have b10 := congrFun (congrFun hB 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at a00 a01 a10 b00 b01 b10
  rw [Matrix.det_fin_two] at hZ
  have h12 : Z 0 1 * A 1 0 = Z 1 0 * A 0 1 := by linear_combination a00
  have h13 : Z 0 1 * (A 0 0 - A 1 1) = (Z 0 0 - Z 1 1) * A 0 1 := by linear_combination -a01
  have h23 : Z 1 0 * (A 0 0 - A 1 1) = (Z 0 0 - Z 1 1) * A 1 0 := by linear_combination a10
  have k12 : Z 0 1 * B 1 0 = Z 1 0 * B 0 1 := by linear_combination b00
  have k13 : Z 0 1 * (B 0 0 - B 1 1) = (Z 0 0 - Z 1 1) * B 0 1 := by linear_combination -b01
  have k23 : Z 1 0 * (B 0 0 - B 1 1) = (Z 0 0 - Z 1 1) * B 1 0 := by linear_combination b10
  have e12 := aux12 _ _ _ _ _ _ _ _ _ h12 h13 h23 k12 k13 k23
  have e13 := aux13 _ _ _ _ _ _ _ _ h13 k12 k13 k23
  have e23 := aux23 _ _ _ _ _ _ _ _ h12 h13 h23 k23
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.trace_fin_two, Matrix.zero_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
  · linear_combination e12 + 4 * (A 0 1 * B 1 0 - A 1 0 * B 0 1) * hZ
  · linear_combination -e13 + 4 * (A 0 0 * B 0 1 + A 0 1 * B 1 1 -
      (B 0 0 * A 0 1 + B 0 1 * A 1 1)) * hZ
  · linear_combination e23 + 4 * (A 1 0 * B 0 0 + A 1 1 * B 1 0 -
      (B 1 0 * A 0 0 + B 1 1 * A 1 0)) * hZ
  · linear_combination -e12 + 4 * (A 1 0 * B 0 1 - A 0 1 * B 1 0) * hZ

namespace SpecialLinearGroup

/-- If a matrix `Z` of `SL₂` commutes with `A` and with `B`, then `(tr Z)² - 4` annihilates
`tr (A B A⁻¹ B⁻¹) - 2`. -/
theorem trace_sq_sub_four_mul_trace_commutator_sub_two (Z A B : SpecialLinearGroup (Fin 2) R)
    (hA : Commute Z A) (hB : Commute Z B) :
    (Z.1.trace ^ 2 - 4) * ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) R).1.trace - 2) = 0 := by
  have h0 := Matrix.trace_sq_sub_four_smul_mul_sub_mul Z.1 A.1 B.1 Z.2
    (congrArg Subtype.val hA.eq) (congrArg Subtype.val hB.eq)
  have h1 : (A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) R).1 - 1 =
      (A.1 * B.1 - B.1 * A.1) * (A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) R).1 := by
    have e1 : A * B * (A⁻¹ * B⁻¹) = A * B * A⁻¹ * B⁻¹ := by group
    have e2 : B * A * (A⁻¹ * B⁻¹) = 1 := by group
    rw [sub_mul, ← e1]
    conv_lhs => rw [← coe_one, ← e2]
    simp only [coe_mul]
  have h2 : (A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) R).1.trace - 2 =
      ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) R).1 - 1).trace := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [h2, h1, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, h0, zero_mul,
    Matrix.trace_zero]

end SpecialLinearGroup

end Matrix

namespace CharacterVariety

namespace CharRing

/-- In the universal character ring, if `z` commutes with `g` and with `h`, then
`(tr z)² - 4` annihilates `tr (g h g⁻¹ h⁻¹) - 2`. -/
theorem tr_sq_sub_four_mul_tr_commutator_sub_two (k : Type*) [CommRing k] (Γ : Type*) [Group Γ]
    {z g h : Γ} (hg : Commute z g) (hh : Commute z h) :
    (tr k Γ z ^ 2 - 4) * (tr k Γ (g * h * g⁻¹ * h⁻¹) - 2) = 0 := by
  apply Subtype.ext
  have h0 := Matrix.SpecialLinearGroup.trace_sq_sub_four_mul_trace_commutator_sub_two
    (RepRing.univRep k Γ z) (RepRing.univRep k Γ g) (RepRing.univRep k Γ h)
    (hg.map (RepRing.univRep k Γ)) (hh.map (RepRing.univRep k Γ))
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at h0
  have e : ∀ γ : Γ, (RepRing.univRep k Γ γ).1 = RepRing.univMatrix k Γ γ := fun _ => rfl
  rw [e, e] at h0
  refine Eq.trans ?_ h0
  push_cast
  rfl

end CharRing

section braid

variable {G : Type*} [Group G] {x y : G}

/-- In a group with the braid relation `x y x = y x y`, the square of `x y x` commutes with
`x`. -/
theorem commute_sq_left_of_braid (h : x * y * x = y * x * y) : Commute ((x * y * x) ^ 2) x := by
  have h1 : x * y * x * x = y * (x * y * x) := by
    calc x * y * x * x = y * x * y * x := by rw [h]
      _ = y * (x * y * x) := by group
  have h2 : x * y * x * y = x * (x * y * x) := by rw [mul_assoc x y x, mul_assoc x (y * x), ← h,
    mul_assoc]
  show (x * y * x) ^ 2 * x = x * (x * y * x) ^ 2
  rw [pow_two, mul_assoc (x * y * x), h1, ← mul_assoc, h2, mul_assoc]

/-- In a group with the braid relation `x y x = y x y`, the square of `x y x` commutes with
`y`. -/
theorem commute_sq_right_of_braid (h : x * y * x = y * x * y) : Commute ((x * y * x) ^ 2) y := by
  have h1 : x * y * x * x = y * (x * y * x) := by
    calc x * y * x * x = y * x * y * x := by rw [h]
      _ = y * (x * y * x) := by group
  have h2 : x * y * x * y = x * (x * y * x) := by rw [mul_assoc x y x, mul_assoc x (y * x), ← h,
    mul_assoc]
  show (x * y * x) ^ 2 * y = y * (x * y * x) ^ 2
  rw [pow_two, mul_assoc (x * y * x), h2, ← mul_assoc, h1, mul_assoc]

/-- In a group with the braid relation `x y x = y x y`, the word `x⁻³ y x y⁻¹ x y` is the
commutator of `x⁻¹ y` and `x y⁻¹`. -/
theorem word_eq_commutator_of_braid (h : x * y * x = y * x * y) :
    x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y =
      x⁻¹ * y * (x * y⁻¹) * (x⁻¹ * y)⁻¹ * (x * y⁻¹)⁻¹ := by
  have hc : x * (y * x) = y * x * y := by rw [← mul_assoc, h]
  have hc2 : x * x * (y * x) = y * x * (y * y) := by
    rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc]
  have e1 : y⁻¹ * x * y = x * y * x⁻¹ := by
    have : y⁻¹ * x * y = y⁻¹ * (x * y * x) * x⁻¹ := by group
    rw [this, h]
    group
  calc x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y
      = x ^ (-3 : ℤ) * (y * x * (y * y)) * (y * y)⁻¹ * y⁻¹ * x * y := by group
    _ = x ^ (-3 : ℤ) * (x * x * (y * x)) * (y * y)⁻¹ * y⁻¹ * x * y := by rw [hc2]
    _ = x⁻¹ * y * x * y⁻¹ * y⁻¹ * (y⁻¹ * x * y) := by group
    _ = x⁻¹ * y * x * y⁻¹ * y⁻¹ * (x * y * x⁻¹) := by rw [e1]
    _ = x⁻¹ * y * (x * y⁻¹) * (x⁻¹ * y)⁻¹ * (x * y⁻¹)⁻¹ := by group

/-- In a group with the braid relation `x y x = y x y`, the product of `x⁶` and the word
`x⁻³ y x y⁻¹ x y` is the square of `x y x`. -/
theorem pow_six_mul_word_of_braid (h : x * y * x = y * x * y) :
    x ^ 6 * (x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y) = (x * y * x) ^ 2 := by
  have e1 : y⁻¹ * x * y = x * y * x⁻¹ := by
    have : y⁻¹ * x * y = y⁻¹ * (x * y * x) * x⁻¹ := by group
    rw [this, h]
    group
  have hw : y * x * y⁻¹ * x * y = (x * y * x) ^ 2 * x ^ (-3 : ℤ) := by
    calc y * x * y⁻¹ * x * y = y * x * (y⁻¹ * x * y) := by group
      _ = y * x * (x * y * x⁻¹) := by rw [e1]
      _ = y * x * (x * y * x) * x ^ (-2 : ℤ) := by group
      _ = y * x * (y * x * y) * x ^ (-2 : ℤ) := by rw [h]
      _ = (y * x * y) * (x * y * x) * x ^ (-3 : ℤ) := by group
      _ = (x * y * x) * (x * y * x) * x ^ (-3 : ℤ) := by rw [← h]
      _ = (x * y * x) ^ 2 * x ^ (-3 : ℤ) := by rw [pow_two]
  have hc := commute_sq_left_of_braid h
  calc x ^ 6 * (x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y)
      = x ^ (3 : ℤ) * (y * x * y⁻¹ * x * y) := by group
    _ = x ^ (3 : ℤ) * ((x * y * x) ^ 2 * x ^ (-3 : ℤ)) := by rw [hw]
    _ = (x * y * x) ^ 2 * (x ^ (3 : ℤ) * x ^ (-3 : ℤ)) := by
      rw [← mul_assoc, ← (hc.zpow_right 3).eq, mul_assoc]
    _ = (x * y * x) ^ 2 := by rw [← zpow_add]; norm_num

end braid

section complex

open Matrix

/-- For the matrices `X = !![2, 1; 0, 2⁻¹]` and `Y = !![2, 0; -13 / 4, 2⁻¹]` of `SL₂(ℂ)` the braid
relation `X Y X = Y X Y` holds and the trace of `X⁻³ Y X Y⁻¹ X Y` is `-4097 / 64`. -/
private theorem braid_pair_trace_aux (X Y : SpecialLinearGroup (Fin 2) ℂ)
    (hX : X.1 = !![2, 1; 0, 2⁻¹]) (hY : Y.1 = !![2, 0; -13 / 4, 2⁻¹]) :
    X * Y * X = Y * X * Y ∧ (X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y).1.trace = -4097 / 64 := by
  constructor
  · apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul, hX, hY, Matrix.mul_fin_two]
    norm_num
  · rw [_root_.zpow_neg, zpow_ofNat]
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hX, hY, pow_succ, pow_zero,
      one_mul, Matrix.mul_fin_two, Matrix.adjugate_fin_two_of, Matrix.trace_fin_two_of]
    norm_num

/-- The matrices `X = [[2, 1], [0, 1/2]]` and `Y = [[2, 0], [-13/4, 1/2]]` of `SL₂(ℂ)` satisfy
the braid relation `X Y X = Y X Y`, and the word `X⁻³ Y X Y⁻¹ X Y` in them has trace
`-4097/64`. -/
theorem exists_braid_pair_trace :
    ∃ X Y : SpecialLinearGroup (Fin 2) ℂ, X * Y * X = Y * X * Y ∧
      (X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y).1.trace = -4097 / 64 :=
  ⟨⟨!![2, 1; 0, 2⁻¹], by norm_num [Matrix.det_fin_two_of]⟩,
    ⟨!![2, 0; -13 / 4, 2⁻¹], by norm_num [Matrix.det_fin_two_of]⟩,
    braid_pair_trace_aux _ _ rfl rfl⟩

end complex

end CharacterVariety
