import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Mathlib.Algebra.Ring.WithZero
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The periods of the rank two coefficient dynamics with a spectator

The coefficient mutations at two labels, the coefficient at a third label and the two matrix
entries from the two labels to the third one make a closed system. In each of the four types of
finite rank two it closes up after the number of steps of the polygon of the type, in an
arbitrary semifield.

## Main declarations

* `Cluster.Strand`: the state of the system.
* `Cluster.Strand.polygon`: the periods.
-/

namespace Cluster

open ClusterAlgebra

/-- The coefficients at two labels, the first being the next direction of mutation, and at a third
label, the entries between the two labels and the entries from them to the third one. -/
@[ext]
structure Strand (P : Type*) where
  /-- The coefficient at the first label. -/
  a : P
  /-- The coefficient at the second label. -/
  b : P
  /-- The coefficient at the third label. -/
  z : P
  /-- The entry from the first label to the second. -/
  β : ℤ
  /-- The entry from the second label to the first. -/
  γ : ℤ
  /-- The entry from the first label to the third. -/
  u : ℤ
  /-- The entry from the second label to the third. -/
  v : ℤ

namespace Strand

/-- Exchanging the two labels. -/
def swap {P : Type*} (s : Strand P) : Strand P :=
  ⟨s.b, s.a, s.z, s.γ, s.β, s.v, s.u⟩

variable {P : Type*} [CoefficientSemifield P]

/-- A mutation at the first label, after which the second label becomes the first. -/
def turn (s : Strand P) : Strand P where
  a := s.b * s.a ^ max s.β 0 * (s.a + 1) ^ (-s.β)
  b := s.a⁻¹
  z := s.z * s.a ^ max s.u 0 * (s.a + 1) ^ (-s.u)
  β := -s.γ
  γ := -s.β
  u := s.v + max s.γ 0 * s.u + s.γ * max (-s.u) 0
  v := -s.u

section Identities

variable (a b : P)

/-- The semifield with a zero adjoined is a semiring in which the polynomial identities of the
periods can be checked. -/
abbrev adjoinZero : CommSemiring (WithZero P) :=
  letI : RightDistribClass P := ⟨CoefficientSemifield.add_mul⟩
  letI : LeftDistribClass P := ⟨fun x y w => by
    rw [mul_comm, CoefficientSemifield.add_mul, mul_comm y, mul_comm w]⟩
  { (inferInstance : CommMonoidWithZero (WithZero P)),
    (inferInstance : AddCommMonoid (WithZero P)) with
    left_distrib := left_distrib
    right_distrib := right_distrib }

/-- An identity of polynomials with natural coefficients holds in every semifield. -/
theorem of_coe {P : Type*} {x y : P} (h : (x : WithZero P) = y) : x = y :=
  WithZero.coe_injective h

/-- A fraction plus one. -/
theorem frac_add_one {m d x : P} (h : m + d = x) : m * d⁻¹ + 1 = x * d⁻¹ := by
  rw [← h, CoefficientSemifield.add_mul, mul_inv_cancel]

/-- The closing identity of type `A₂`. -/
theorem identity_A : b + (a * b + (a + 1)) = (a + 1) * (b + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The third identity of type `B₂` at `(1, -2)`. -/
theorem identity_B :
    a * b ^ 2 + (a * b + (a + 1)) ^ 2 = (a + 1) * (a * (b + 1) ^ 2 + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The fourth identity of type `B₂` at `(1, -2)`. -/
theorem identity_B' : b + (a * (b + 1) ^ 2 + 1) = (a * b + (a + 1)) * (b + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The third identity of type `B₂` at `(2, -1)`. -/
theorem identity_C :
    a * b + (a ^ 2 * b + (a + 1) ^ 2) = (a + 1) * (a * (b + 1) + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The fourth identity of type `B₂` at `(2, -1)`. -/
theorem identity_C' : b + (a * (b + 1) + 1) ^ 2 = (a ^ 2 * b + (a + 1) ^ 2) * (b + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The third identity of type `G₂` at `(1, -3)`. -/
theorem identity_G₁ :
    a ^ 2 * b ^ 3 + (a * b + (a + 1)) ^ 3 =
      (a + 1) * ((a + 1) ^ 2 + (a + 1) * a * b + (a + 1) * a * b + (a + 1) * a * b +
        a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 3) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The fourth identity of type `G₂` at `(1, -3)`. -/
theorem identity_G₂ :
    a * b ^ 2 + ((a + 1) ^ 2 + (a + 1) * a * b + (a + 1) * a * b + (a + 1) * a * b +
        a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 3) =
      (a * b + (a + 1)) * (a * (b + 1) ^ 2 + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The fifth identity of type `G₂` at `(1, -3)`. -/
theorem identity_G₃ :
    a * b ^ 3 + (a * (b + 1) ^ 2 + 1) ^ 3 =
      ((a + 1) ^ 2 + (a + 1) * a * b + (a + 1) * a * b + (a + 1) * a * b +
        a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 3) *
        (a * (b + 1) ^ 3 + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The sixth identity of type `G₂` at `(1, -3)`. -/
theorem identity_G₄ : b + (a * (b + 1) ^ 3 + 1) = (a * (b + 1) ^ 2 + 1) * (b + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The third identity of type `G₂` at `(3, -1)`. -/
theorem identity_H₁ :
    a ^ 2 * b + (a ^ 3 * b + (a + 1) ^ 3) = (a + 1) * (a ^ 2 * b + (a + 1) ^ 2) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The fourth identity of type `G₂` at `(3, -1)`. -/
theorem identity_H₂ :
    a ^ 3 * b ^ 2 + (a ^ 2 * b + (a + 1) ^ 2) ^ 3 =
      (a ^ 3 * b + (a + 1) ^ 3) *
        ((a + 1) ^ 3 + a ^ 2 * b + a ^ 2 * b + a ^ 2 * b + a ^ 3 * b + a ^ 3 * b +
          a ^ 3 * b ^ 2) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The fifth identity of type `G₂` at `(3, -1)`. -/
theorem identity_H₃ :
    a * b + ((a + 1) ^ 3 + a ^ 2 * b + a ^ 2 * b + a ^ 2 * b + a ^ 3 * b + a ^ 3 * b +
          a ^ 3 * b ^ 2) =
      (a ^ 2 * b + (a + 1) ^ 2) * (a * (b + 1) + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

/-- The sixth identity of type `G₂` at `(3, -1)`. -/
theorem identity_H₄ :
    b + (a * (b + 1) + 1) ^ 3 =
      ((a + 1) ^ 3 + a ^ 2 * b + a ^ 2 * b + a ^ 2 * b + a ^ 3 * b + a ^ 3 * b +
          a ^ 3 * b ^ 2) * (b + 1) := by
  let := adjoinZero (P := P)
  apply of_coe
  push_cast
  ring

end Identities

section Periods

variable (a b z : P) (u v : ℤ)

/-- A turn at a positive entry. -/
theorem turn_pos {x a' : P} (p q : ℕ) (hx : a + 1 = x) (ha : b * a ^ p * (x ^ p)⁻¹ = a') :
    turn ⟨a, b, z, p, -(q : ℤ), u, v⟩ =
      ⟨a', a⁻¹, z * a ^ max u 0 * x ^ (-u), q, -(p : ℤ), v - q * max (-u) 0, -u⟩ := by
  subst hx ha
  simp [turn, sub_eq_add_neg]

/-- A turn at a negative entry. -/
theorem turn_neg {x a' : P} (p q : ℕ) (hx : a + 1 = x) (ha : b * x ^ p = a') :
    turn ⟨a, b, z, -(p : ℤ), q, u, v⟩ =
      ⟨a', a⁻¹, z * a ^ max u 0 * x ^ (-u), -(q : ℤ), p, v + q * u + q * max (-u) 0, -u⟩ := by
  subst hx ha
  simp [turn]

/-- Equations between products of powers are checked in additive notation. -/
theorem of_ofMul {P : Type*} {x y : P} (h : Additive.ofMul x = Additive.ofMul y) : x = y :=
  Additive.ofMul.injective h

/-- The period of type `A₂`. -/
theorem period_one_one :
    turn^[3] ⟨a, b, z, (1 : ℕ), -((1 : ℕ) : ℤ), u, v⟩ =
      swap (turn^[2] ⟨b, a, z, -((1 : ℕ) : ℤ), (1 : ℕ), v, u⟩) := by
  have i₁ := identity_A a b
  obtain ⟨A, hA⟩ : ∃ A, a + 1 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, a * b + A = B := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, b + 1 = C := ⟨_, rfl⟩
  rw [hA, hB, hC] at i₁
  have hD : a * C + 1 = B := by
    subst hA hB hC
    let := adjoinZero (P := P)
    apply of_coe
    push_cast
    ring
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [turn_pos a b z u v 1 1 hA (a' := a * b * A⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 1 (frac_add_one hB) (a' := b * B⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 1 (frac_add_one i₁) (a' := a⁻¹ * C⁻¹) ?_,
    turn_neg b a z v u 1 1 hC (a' := a * C) ?_,
    turn_neg _ _ _ _ _ 1 1 hD (a' := b⁻¹ * B) ?_]
  simp only [swap, Strand.mk.injEq, Nat.cast_one, true_and]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first
      | omega
      | exact of_ofMul (by
          simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)
  all_goals exact of_ofMul (by
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)

/-- The period of type `B₂` at `(1, -2)`. -/
theorem period_one_two :
    turn^[4] ⟨a, b, z, (1 : ℕ), -((2 : ℕ) : ℤ), u, v⟩ =
      swap (turn^[2] ⟨b, a, z, -((2 : ℕ) : ℤ), (1 : ℕ), v, u⟩) := by
  have i₁ := identity_B a b
  have i₂ := identity_B' a b
  obtain ⟨A, hA⟩ : ∃ A, a + 1 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, a * b + A = B := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, b + 1 = D := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, a * D ^ 2 + 1 = C := ⟨_, rfl⟩
  simp only [hA, hB, hD, hC] at i₁ i₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [turn_pos a b z u v 1 2 hA (a' := a * b * A⁻¹) ?_,
    turn_pos _ _ _ _ _ 2 1 (frac_add_one hB) (a' := a * b ^ 2 * (B ^ 2)⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 2 (frac_add_one i₁) (a' := b * C⁻¹) ?_,
    turn_pos _ _ _ _ _ 2 1 (frac_add_one i₂) (a' := a⁻¹ * (D ^ 2)⁻¹) ?_,
    turn_neg b a z v u 2 1 hD (a' := a * D ^ 2) ?_,
    turn_neg _ _ _ _ _ 1 2 hC (a' := b⁻¹ * C) ?_]
  simp only [swap, Strand.mk.injEq, Nat.cast_one, Nat.cast_ofNat, true_and]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first
      | omega
      | exact of_ofMul (by
          simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)
  all_goals exact of_ofMul (by
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)

/-- The period of type `B₂` at `(2, -1)`. -/
theorem period_two_one :
    turn^[4] ⟨a, b, z, (2 : ℕ), -((1 : ℕ) : ℤ), u, v⟩ =
      swap (turn^[2] ⟨b, a, z, -((1 : ℕ) : ℤ), (2 : ℕ), v, u⟩) := by
  have i₁ := identity_C a b
  have i₂ := identity_C' a b
  obtain ⟨A, hA⟩ : ∃ A, a + 1 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, a ^ 2 * b + A ^ 2 = B := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, b + 1 = D := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, a * D + 1 = C := ⟨_, rfl⟩
  simp only [hA, hB, hD, hC] at i₁ i₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [turn_pos a b z u v 2 1 hA (a' := a ^ 2 * b * (A ^ 2)⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 2 (frac_add_one hB) (a' := a * b * B⁻¹) ?_,
    turn_pos _ _ _ _ _ 2 1 (frac_add_one i₁) (a' := b * (C ^ 2)⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 2 (frac_add_one i₂) (a' := a⁻¹ * D⁻¹) ?_,
    turn_neg b a z v u 1 2 hD (a' := a * D) ?_,
    turn_neg _ _ _ _ _ 2 1 hC (a' := b⁻¹ * C ^ 2) ?_]
  simp only [swap, Strand.mk.injEq, Nat.cast_one, Nat.cast_ofNat, true_and]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first
      | omega
      | exact of_ofMul (by
          simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)
  all_goals exact of_ofMul (by
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)

/-- The period of type `G₂` at `(1, -3)`. -/
theorem period_one_three :
    turn^[6] ⟨a, b, z, (1 : ℕ), -((3 : ℕ) : ℤ), u, v⟩ =
      swap (turn^[2] ⟨b, a, z, -((3 : ℕ) : ℤ), (1 : ℕ), v, u⟩) := by
  have i₁ := identity_G₁ a b
  have i₂ := identity_G₂ a b
  have i₃ := identity_G₃ a b
  have i₄ := identity_G₄ a b
  obtain ⟨A, hA⟩ : ∃ A, a + 1 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, a * b + A = B := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, A ^ 2 + A * a * b + A * a * b + A * a * b + a ^ 2 * b ^ 2 +
      a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 3 = C := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, b + 1 = F := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, a * F ^ 2 + 1 = D := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, a * F ^ 3 + 1 = E := ⟨_, rfl⟩
  simp only [hA, hB, hC, hF, hD, hE] at i₁ i₂ i₃ i₄
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [turn_pos a b z u v 1 3 hA (a' := a * b * A⁻¹) ?_,
    turn_pos _ _ _ _ _ 3 1 (frac_add_one hB) (a' := a ^ 2 * b ^ 3 * (B ^ 3)⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 3 (frac_add_one i₁) (a' := a * b ^ 2 * C⁻¹) ?_,
    turn_pos _ _ _ _ _ 3 1 (frac_add_one i₂) (a' := a * b ^ 3 * (D ^ 3)⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 3 (frac_add_one i₃) (a' := b * E⁻¹) ?_,
    turn_pos _ _ _ _ _ 3 1 (frac_add_one i₄) (a' := a⁻¹ * (F ^ 3)⁻¹) ?_,
    turn_neg b a z v u 3 1 hF (a' := a * F ^ 3) ?_,
    turn_neg _ _ _ _ _ 1 3 hE (a' := b⁻¹ * E) ?_]
  simp only [swap, Strand.mk.injEq, Nat.cast_one, Nat.cast_ofNat, true_and]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first
      | omega
      | exact of_ofMul (by
          simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)
  all_goals exact of_ofMul (by
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)

/-- The period of type `G₂` at `(3, -1)`. -/
theorem period_three_one :
    turn^[6] ⟨a, b, z, (3 : ℕ), -((1 : ℕ) : ℤ), u, v⟩ =
      swap (turn^[2] ⟨b, a, z, -((1 : ℕ) : ℤ), (3 : ℕ), v, u⟩) := by
  have i₁ := identity_H₁ a b
  have i₂ := identity_H₂ a b
  have i₃ := identity_H₃ a b
  have i₄ := identity_H₄ a b
  obtain ⟨A, hA⟩ : ∃ A, a + 1 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, a ^ 3 * b + A ^ 3 = B := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, a ^ 2 * b + A ^ 2 = C := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, A ^ 3 + a ^ 2 * b + a ^ 2 * b + a ^ 2 * b + a ^ 3 * b + a ^ 3 * b +
      a ^ 3 * b ^ 2 = D := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, b + 1 = F := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, a * F + 1 = E := ⟨_, rfl⟩
  simp only [hA, hB, hC, hD, hF, hE] at i₁ i₂ i₃ i₄
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [turn_pos a b z u v 3 1 hA (a' := a ^ 3 * b * (A ^ 3)⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 3 (frac_add_one hB) (a' := a ^ 2 * b * B⁻¹) ?_,
    turn_pos _ _ _ _ _ 3 1 (frac_add_one i₁) (a' := a ^ 3 * b ^ 2 * (C ^ 3)⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 3 (frac_add_one i₂) (a' := a * b * D⁻¹) ?_,
    turn_pos _ _ _ _ _ 3 1 (frac_add_one i₃) (a' := b * (E ^ 3)⁻¹) ?_,
    turn_pos _ _ _ _ _ 1 3 (frac_add_one i₄) (a' := a⁻¹ * F⁻¹) ?_,
    turn_neg b a z v u 1 3 hF (a' := a * F) ?_,
    turn_neg _ _ _ _ _ 3 1 hE (a' := b⁻¹ * E ^ 3) ?_]
  simp only [swap, Strand.mk.injEq, Nat.cast_one, Nat.cast_ofNat, true_and]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first
      | omega
      | exact of_ofMul (by
          simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)
  all_goals exact of_ofMul (by
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] <;> match_scalars <;> omega)

/-- The periods of rank two: a side of the length of the polygon closes up with the side of two
turns starting at the other label. -/
theorem polygon (s : Strand P) (hβ : 0 < s.β) (hγ : s.γ < 0) (hle : -(s.β * s.γ) ≤ 3) :
    turn^[if -(s.β * s.γ) = 1 then 3 else if -(s.β * s.γ) = 2 then 4 else 6] s =
      swap (turn^[2] (swap s)) := by
  obtain ⟨a, b, z, β, γ, u, v⟩ := s
  simp only at hβ hγ hle ⊢
  have h₁ : β ≤ 3 := by nlinarith
  have h₂ : -3 ≤ γ := by nlinarith
  interval_cases β <;> interval_cases γ <;>
    first
      | omega
      | simpa [swap] using period_one_one a b z u v
      | simpa [swap] using period_one_two a b z u v
      | simpa [swap] using period_one_three a b z u v
      | simpa [swap] using period_two_one a b z u v
      | simpa [swap] using period_three_one a b z u v

end Periods

end Strand

end Cluster
