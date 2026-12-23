/-
Chebyshev polynomials of a cyclic triple at a root of unity commute with the triple up to a sign.
-/
import Canon.Lemmas.Algebra.CyclicTriple

/-!
# Transparency of the Chebyshev polynomials of a cyclic triple

Let `P`, `Q`, `R` be elements of an algebra over a field which satisfy the cyclic relations
`A P Q - A⁻¹ Q P = (A² - A⁻²) R`, `A Q R - A⁻¹ R Q = (A² - A⁻²) P`,
`A R P - A⁻¹ P R = (A² - A⁻²) Q` of the skein algebra of the once-punctured torus, and let `A⁴` be
a primitive `N`-th root of unity, `N ≥ 1`.  Then `A^(2N)` is `1` or `-1`, and

`T_N(P) Q = A^(2N) Q T_N(P)`,  `T_N(P) R = A^(2N) R T_N(P)`,

with `T_N` the Chebyshev polynomial `Polynomial.Chebyshev.C _ N`.  So `T_N(P)` commutes with the
three generators when `A^(2N) = 1`, and anticommutes with `Q` and `R` when `A^(2N) = -1`.

As for the product formula, the identities are checked in the quantum torus
`Skein.CyclicTorus`, where `T_N` of a generator is the generator with all exponents multiplied
by `N`, and transferred to every algebra with the relations by
`CyclicRelations.lift_eq_lift_of_model`.

## Main results

* `Skein.CyclicTorus.aeval_G1_mul_G2`, `Skein.CyclicTorus.aeval_G2_mul_G1`: the identities in the
  quantum torus.
* `CyclicRelations.chebyshev_mul_comm_of_cyclic`: `T_N(P) Q = A^(2N) Q T_N(P)` and
  `T_N(P) R = A^(2N) R T_N(P)` over an algebraically closed field.
* `CyclicRelations.commute_chebyshev_of_cyclicTriple`: over `ℂ`, `T_N(P)` commutes with `Q` and
  with `R` when `ξ^(2N) = 1`.
-/

open Polynomial

namespace Skein.CyclicTorus

open QuantumTorus

variable {k : Type*} [Field k] {ρ : kˣ} {N : ℕ}

/-- If `ρ^(16N) = 1` and `⟨a, b⟩ - ⟨b, a⟩` is `8` modulo `16`, the monomials `e(N a)` and `e(b)`
commute up to the scalar `ρ^(8N)`. -/
theorem mon_nsmul_mul_mon (h16 : (ρ : k) ^ (16 * N) = 1) {a b : ℤ × ℤ × ℤ} {m : ℤ}
    (hab : form a b - form b a = 8 + 16 * m) :
    e ρ form (N • a) * e ρ form b =
      (ρ : k) ^ (8 * N) • (e ρ form b * e (R := k) ρ form (N • a)) := by
  rw [e_mul_e_comm]
  congr 1
  have hz : form (N • a) b - form b (N • a) = ((8 * N : ℕ) : ℤ) + ((16 * N : ℕ) : ℤ) * m := by
    rw [map_nsmul, map_nsmul, AddMonoidHom.smul_apply, ← smul_sub, hab, nsmul_eq_mul]
    push_cast
    ring
  rw [hz, Units.val_zpow_eq_zpow_val, zpow_add₀ ρ.ne_zero, zpow_mul, zpow_natCast, zpow_natCast,
    h16, one_zpow, mul_one]

/-- In the quantum torus, `T_N (G₁) G₂ = ρ^(8N) G₂ T_N (G₁)` when `ρ¹⁶` is a primitive `N`-th
root of unity. -/
theorem aeval_G1_mul_G2 (hp : IsPrimitiveRoot ((ρ : k) ^ 16) N) (hN : 0 < N) :
    aeval (G1 ρ) (Chebyshev.C k N) * G2 ρ =
      (ρ : k) ^ (8 * N) • (G2 ρ * aeval (G1 ρ) (Chebyshev.C k N)) := by
  have h16 : (ρ : k) ^ (16 * N) = 1 := by rw [pow_mul]; exact hp.pow_eq_one
  rw [aeval_G1 hp hN, G2]
  simp only [mul_add, add_mul, smul_add]
  rw [mon_nsmul_mul_mon h16 (a := (0, 2, 2)) (b := (2, 0, 2)) (m := 0) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (0, 2, 2)) (b := (-2, 0, -2)) (m := -1) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (0, 2, 2)) (b := (2, 0, -2)) (m := -1) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (0, -2, -2)) (b := (2, 0, 2)) (m := -1) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (0, -2, -2)) (b := (-2, 0, -2)) (m := 0) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (0, -2, -2)) (b := (2, 0, -2)) (m := 0) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (0, -2, 2)) (b := (2, 0, 2)) (m := 0) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (0, -2, 2)) (b := (-2, 0, -2)) (m := -1) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (0, -2, 2)) (b := (2, 0, -2)) (m := 1) (by
      norm_num [form_apply])]
  abel

/-- In the quantum torus, `T_N (G₂) G₁ = ρ^(8N) G₁ T_N (G₂)` when `ρ¹⁶` is a primitive `N`-th
root of unity. -/
theorem aeval_G2_mul_G1 (hp : IsPrimitiveRoot ((ρ : k) ^ 16) N) (hN : 0 < N) :
    aeval (G2 ρ) (Chebyshev.C k N) * G1 ρ =
      (ρ : k) ^ (8 * N) • (G1 ρ * aeval (G2 ρ) (Chebyshev.C k N)) := by
  have h16 : (ρ : k) ^ (16 * N) = 1 := by rw [pow_mul]; exact hp.pow_eq_one
  rw [aeval_G2 hp hN, G1]
  simp only [mul_add, add_mul, smul_add]
  rw [mon_nsmul_mul_mon h16 (a := (2, 0, 2)) (b := (0, 2, 2)) (m := -1) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (2, 0, 2)) (b := (0, -2, -2)) (m := 0) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (2, 0, 2)) (b := (0, -2, 2)) (m := -1) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (-2, 0, -2)) (b := (0, 2, 2)) (m := 0) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (-2, 0, -2)) (b := (0, -2, -2)) (m := -1) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (-2, 0, -2)) (b := (0, -2, 2)) (m := 0) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (2, 0, -2)) (b := (0, 2, 2)) (m := 0) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (2, 0, -2)) (b := (0, -2, -2)) (m := -1) (by
      norm_num [form_apply]),
    mon_nsmul_mul_mon h16 (a := (2, 0, -2)) (b := (0, -2, 2)) (m := -2) (by
      norm_num [form_apply])]
  abel

end Skein.CyclicTorus

namespace CyclicRelations

open FreeAlgebra

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

/-- Evaluating the two sides of the identity `f(x) y = e y f(x)`, written in the free algebra on
three generators, at three elements of an algebra. -/
theorem lift_aeval_mul_sides (x y z : B) (f : Polynomial k) (e : k) :
    lift k ![x, y, z] (aeval (ι k 0) f * ι k 1) = aeval x f * y ∧
      lift k ![x, y, z] (e • (ι k 1 * aeval (ι k 0) f)) = e • (y * aeval x f) := by
  constructor
  · rw [map_mul, ← aeval_algHom_apply]
    simp
  · rw [map_smul, map_mul, ← aeval_algHom_apply]
    simp

/-- Evaluating the two sides of the identity `f(y) x = e x f(y)`, written in the free algebra on
three generators, at three elements of an algebra. -/
theorem lift_aeval_mul_sides' (x y z : B) (f : Polynomial k) (e : k) :
    lift k ![x, y, z] (aeval (ι k 1) f * ι k 0) = aeval y f * x ∧
      lift k ![x, y, z] (e • (ι k 0 * aeval (ι k 1) f)) = e • (x * aeval y f) := by
  constructor
  · rw [map_mul, ← aeval_algHom_apply]
    simp
  · rw [map_smul, map_mul, ← aeval_algHom_apply]
    simp

/-- For a cyclic triple `P`, `Q`, `R` with parameter `A = ρ⁻⁴`, when `A⁴` is a primitive `N`-th
root of unity: `T_N(P) Q = ρ^(8N) Q T_N(P)` and `T_N(Q) P = ρ^(8N) P T_N(Q)`. -/
theorem aeval_chebyshev_mul_of_root (ρ : kˣ) {N : ℕ} (hN : 0 < N)
    (hp : IsPrimitiveRoot ((ρ : k) ^ 16) N) {P Q R : B}
    (h₁ : (ρ : k) ^ (-4 : ℤ) • (P * Q) - (ρ : k) ^ (4 : ℤ) • (Q * P) =
      ((ρ : k) ^ (-8 : ℤ) - (ρ : k) ^ (8 : ℤ)) • R)
    (h₂ : (ρ : k) ^ (-4 : ℤ) • (Q * R) - (ρ : k) ^ (4 : ℤ) • (R * Q) =
      ((ρ : k) ^ (-8 : ℤ) - (ρ : k) ^ (8 : ℤ)) • P)
    (h₃ : (ρ : k) ^ (-4 : ℤ) • (R * P) - (ρ : k) ^ (4 : ℤ) • (P * R) =
      ((ρ : k) ^ (-8 : ℤ) - (ρ : k) ^ (8 : ℤ)) • Q) :
    aeval P (Chebyshev.C k N) * Q = (ρ : k) ^ (8 * N) • (Q * aeval P (Chebyshev.C k N)) ∧
      aeval Q (Chebyshev.C k N) * P = (ρ : k) ^ (8 * N) • (P * aeval Q (Chebyshev.C k N)) := by
  have hρ : (ρ : k) ≠ 0 := ρ.ne_zero
  have hαβ : (ρ : k) ^ (-4 : ℤ) * (ρ : k) ^ (4 : ℤ) = 1 := by
    rw [← zpow_add₀ hρ]; norm_num
  have e8 : (ρ : k) ^ (-8 : ℤ) = ((ρ : k) ^ (-4 : ℤ)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  have e8' : (ρ : k) ^ (8 : ℤ) = ((ρ : k) ^ (4 : ℤ)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [e8, e8'] at h₁ h₂ h₃
  have r₁ := Skein.CyclicTorus.rel₁₂ ρ
  have r₂ := Skein.CyclicTorus.rel₂₃ ρ
  have r₃ := Skein.CyclicTorus.rel₃₁ ρ
  rw [e8, e8'] at r₁ r₂ r₃
  have hG := Rules.of_cyclic hαβ r₁ r₂ r₃
  have hB := Rules.of_cyclic hαβ h₁ h₂ h₃
  have hli := Skein.CyclicTorus.linearIndependent_monomials ρ
  have sG := lift_aeval_mul_sides (Skein.CyclicTorus.G1 ρ) (Skein.CyclicTorus.G2 ρ)
    (Skein.CyclicTorus.G3 ρ) (Chebyshev.C k N) ((ρ : k) ^ (8 * N))
  have sG' := lift_aeval_mul_sides' (Skein.CyclicTorus.G1 ρ) (Skein.CyclicTorus.G2 ρ)
    (Skein.CyclicTorus.G3 ρ) (Chebyshev.C k N) ((ρ : k) ^ (8 * N))
  have sB := lift_aeval_mul_sides P Q R (Chebyshev.C k N) ((ρ : k) ^ (8 * N))
  have sB' := lift_aeval_mul_sides' P Q R (Chebyshev.C k N) ((ρ : k) ^ (8 * N))
  constructor
  · have key := lift_eq_lift_of_model hG hli hB
      (P := aeval (ι k 0) (Chebyshev.C k N) * ι k 1)
      (Q := (ρ : k) ^ (8 * N) • (ι k 1 * aeval (ι k 0) (Chebyshev.C k N)))
      (by rw [sG.1, sG.2]; exact Skein.CyclicTorus.aeval_G1_mul_G2 hp hN)
    rwa [sB.1, sB.2] at key
  · have key := lift_eq_lift_of_model hG hli hB
      (P := aeval (ι k 1) (Chebyshev.C k N) * ι k 0)
      (Q := (ρ : k) ^ (8 * N) • (ι k 0 * aeval (ι k 1) (Chebyshev.C k N)))
      (by rw [sG'.1, sG'.2]; exact Skein.CyclicTorus.aeval_G2_mul_G1 hp hN)
    rwa [sB'.1, sB'.2] at key

/-- **Chebyshev polynomials of a cyclic triple are transparent up to a sign.**  Over an
algebraically closed field, if `P`, `Q`, `R` satisfy the cyclic relations
`A P Q - A⁻¹ Q P = (A² - A⁻²) R` and `A⁴` is a primitive `N`-th root of unity, `N ≥ 1`, then
`T_N(P) Q = A^(2N) Q T_N(P)` and `T_N(Q) P = A^(2N) P T_N(Q)`. -/
theorem chebyshev_mul_comm_of_cyclic [IsAlgClosed k] (A : kˣ) {N : ℕ} (hN : 0 < N)
    (hA : IsPrimitiveRoot ((A : k) ^ 4) N) {P Q R : B}
    (h₁ : (A : k) • (P * Q) - ((A⁻¹ : kˣ) : k) • (Q * P) =
      ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) • R)
    (h₂ : (A : k) • (Q * R) - ((A⁻¹ : kˣ) : k) • (R * Q) =
      ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) • P)
    (h₃ : (A : k) • (R * P) - ((A⁻¹ : kˣ) : k) • (P * R) =
      ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) • Q) :
    aeval P (Chebyshev.C k N) * Q = (A : k) ^ (2 * N) • (Q * aeval P (Chebyshev.C k N)) ∧
      aeval Q (Chebyshev.C k N) * P = (A : k) ^ (2 * N) • (P * aeval Q (Chebyshev.C k N)) := by
  have hA0 : (A : k) ≠ 0 := A.ne_zero
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((A⁻¹ : kˣ) : k) (n := 4) (by norm_num)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hr
    exact (A⁻¹).ne_zero hr.symm
  set ρ : kˣ := Units.mk0 r hr0 with hρ
  have hρ4 : (ρ : k) ^ (4 : ℤ) = ((A⁻¹ : kˣ) : k) := by
    rw [hρ, Units.val_mk0]; exact_mod_cast hr
  have hρ4' : (ρ : k) ^ (-4 : ℤ) = (A : k) := by
    rw [zpow_neg, hρ4, Units.val_inv_eq_inv_val, inv_inv]
  have hρ8 : (ρ : k) ^ (-8 : ℤ) = (A : k) ^ 2 := by
    rw [← hρ4', ← zpow_natCast, ← zpow_mul]; norm_num
  have hρ8' : (ρ : k) ^ (8 : ℤ) = ((A⁻¹ : kˣ) : k) ^ 2 := by
    rw [← hρ4, ← zpow_natCast, ← zpow_mul]; norm_num
  have hρ16 : (ρ : k) ^ 16 = ((A : k) ^ 4)⁻¹ := by
    have : (ρ : k) ^ 16 = ((ρ : k) ^ (4 : ℤ)) ^ 4 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]; norm_num
    rw [this, hρ4, Units.val_inv_eq_inv_val, inv_pow]
  have hp : IsPrimitiveRoot ((ρ : k) ^ 16) N := by
    rw [hρ16]; exact hA.inv
  have key := aeval_chebyshev_mul_of_root ρ hN hp (P := P) (Q := Q) (R := R)
    (by rw [hρ4, hρ4', hρ8, hρ8']; exact h₁) (by rw [hρ4, hρ4', hρ8, hρ8']; exact h₂)
    (by rw [hρ4, hρ4', hρ8, hρ8']; exact h₃)
  -- `ρ^(8N) = A^(-2N) = A^(2N)`, since `A^(4N) = 1`
  have h4N : (A : k) ^ (4 * N) = 1 := by rw [pow_mul]; exact hA.pow_eq_one
  have e : (ρ : k) ^ (8 * N) = (A : k) ^ (2 * N) := by
    have h1 : (ρ : k) ^ (8 * N) = (((A⁻¹ : kˣ) : k) ^ 2) ^ N := by
      rw [← hρ8', ← zpow_natCast ((ρ : k) ^ (8 : ℤ)), ← zpow_mul, ← zpow_natCast (ρ : k)]
      congr 1
    have h2 : (A : k) ^ (2 * N) * (((A⁻¹ : kˣ) : k) ^ 2) ^ N = 1 := by
      rw [← pow_mul, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
    have h3 : (A : k) ^ (2 * N) * (A : k) ^ (2 * N) = 1 := by
      rw [← pow_add, ← h4N]; congr 1; ring
    rw [h1]
    exact mul_left_cancel₀ (pow_ne_zero _ hA0) (h2.trans h3.symm)
  rwa [e] at key

/-- **Chebyshev polynomials of a cyclic triple are transparent up to a sign**, over `ℂ`: if `P`,
`Q`, `R` satisfy the cyclic relations `ξ P Q - ξ⁻¹ Q P = (ξ² - ξ⁻²) R` and `ξ⁴` is a primitive
`N`-th root of unity, `N ≥ 1`, then `T_N(P) Q = ξ^(2N) Q T_N(P)` and
`T_N(P) R = ξ^(2N) R T_N(P)`. -/
theorem chebyshev_mul_comm_of_cyclicTriple {B : Type*} [Ring B] [Algebra ℂ B] (ξ : ℂˣ) {N : ℕ}
    (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) {P Q R : B}
    (h₁ : (ξ : ℂ) • (P * Q) - ((ξ⁻¹ : ℂˣ) : ℂ) • (Q * P) =
      ((ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • R)
    (h₂ : (ξ : ℂ) • (Q * R) - ((ξ⁻¹ : ℂˣ) : ℂ) • (R * Q) =
      ((ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • P)
    (h₃ : (ξ : ℂ) • (R * P) - ((ξ⁻¹ : ℂˣ) : ℂ) • (P * R) =
      ((ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • Q) :
    aeval P (Chebyshev.C ℂ N) * Q = (ξ : ℂ) ^ (2 * N) • (Q * aeval P (Chebyshev.C ℂ N)) ∧
      aeval P (Chebyshev.C ℂ N) * R = (ξ : ℂ) ^ (2 * N) • (R * aeval P (Chebyshev.C ℂ N)) :=
  ⟨(chebyshev_mul_comm_of_cyclic ξ hN hξ h₁ h₂ h₃).1,
    (chebyshev_mul_comm_of_cyclic ξ hN hξ h₃ h₁ h₂).2⟩

/-- Over `ℂ`, if `P`, `Q`, `R` satisfy the cyclic relations `ξ P Q - ξ⁻¹ Q P = (ξ² - ξ⁻²) R`, `ξ⁴`
is a primitive `N`-th root of unity, `N ≥ 1`, and `ξ^(2N) = 1`, then `T_N(P)` commutes with `Q`
and with `R`. -/
theorem commute_chebyshev_of_cyclicTriple {B : Type*} [Ring B] [Algebra ℂ B] (ξ : ℂˣ) {N : ℕ}
    (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) (h2N : (ξ : ℂ) ^ (2 * N) = 1) {P Q R : B}
    (h₁ : (ξ : ℂ) • (P * Q) - ((ξ⁻¹ : ℂˣ) : ℂ) • (Q * P) =
      ((ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • R)
    (h₂ : (ξ : ℂ) • (Q * R) - ((ξ⁻¹ : ℂˣ) : ℂ) • (R * Q) =
      ((ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • P)
    (h₃ : (ξ : ℂ) • (R * P) - ((ξ⁻¹ : ℂˣ) : ℂ) • (P * R) =
      ((ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • Q) :
    Commute (aeval P (Chebyshev.C ℂ N)) Q ∧ Commute (aeval P (Chebyshev.C ℂ N)) R := by
  obtain ⟨hQ, hR⟩ := chebyshev_mul_comm_of_cyclicTriple ξ hN hξ h₁ h₂ h₃
  rw [h2N, one_smul] at hQ hR
  exact ⟨hQ, hR⟩

end CyclicRelations
