/-
The Chebyshev product formula for a cyclic triple at a root of unity.
-/
import Canon.Lemmas.Algebra.CyclicRelations
import Canon.Lemmas.Skein.PuncturedTorusChebyshev
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Chebyshev polynomials of a cyclic triple at a root of unity

Let `P`, `Q`, `R` be elements of an algebra over a field which satisfy the cyclic relations
`A P Q - A⁻¹ Q P = (A² - A⁻²) R`, `A Q R - A⁻¹ R Q = (A² - A⁻²) P`,
`A R P - A⁻¹ P R = (A² - A⁻²) Q` of the skein algebra of the once-punctured torus, and let `A⁴` be
a primitive `N`-th root of unity.  Then, with `T_N` the Chebyshev polynomial
`Polynomial.Chebyshev.C _ N`,

`T_N(P) T_N(Q) = A^(N²) T_N(R) + A^(-N²) T_N(A P Q - A² R)`.

The identity is proved in a quantum torus (`Skein.CyclicTorus.aeval_smul_mul_sub`), in which the
ordered monomials of the three generators are linearly independent, and transferred to every
algebra with the relations by `CyclicRelations.aeval_eq_of_model`.

## Main results

* `CyclicRelations.aeval_chebyshev_of_root`: the identity when the parameter is given as the
  inverse of a fourth power, `A = ρ⁻⁴`.
* `CyclicRelations.chebyshev_mul_of_cyclic`: the identity over an algebraically closed field.
* `CyclicRelations.chebyshev_mul_of_cyclicTriple`: the identity over `ℂ`.
-/

open Polynomial

namespace CyclicRelations

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

/-- The Chebyshev identity `T_N(A P Q - A² R) = A^(N²) T_N(P) T_N(Q) - A^(2N²) T_N(R)` for a
cyclic triple `P`, `Q`, `R` with parameter `A = ρ⁻⁴`, when `A⁴` is a primitive `N`-th root of
unity. -/
theorem aeval_chebyshev_of_root (ρ : kˣ) {N : ℕ} (hN : 0 < N)
    (hp : IsPrimitiveRoot ((ρ : k) ^ 16) N) {P Q R : B}
    (h₁ : (ρ : k) ^ (-4 : ℤ) • (P * Q) - (ρ : k) ^ (4 : ℤ) • (Q * P) =
      ((ρ : k) ^ (-8 : ℤ) - (ρ : k) ^ (8 : ℤ)) • R)
    (h₂ : (ρ : k) ^ (-4 : ℤ) • (Q * R) - (ρ : k) ^ (4 : ℤ) • (R * Q) =
      ((ρ : k) ^ (-8 : ℤ) - (ρ : k) ^ (8 : ℤ)) • P)
    (h₃ : (ρ : k) ^ (-4 : ℤ) • (R * P) - (ρ : k) ^ (4 : ℤ) • (P * R) =
      ((ρ : k) ^ (-8 : ℤ) - (ρ : k) ^ (8 : ℤ)) • Q) :
    aeval ((ρ : k) ^ (-4 : ℤ) • (P * Q) - (ρ : k) ^ (-8 : ℤ) • R) (Chebyshev.C k N) =
      ((ρ : k) ^ (-4 : ℤ)) ^ N ^ 2 • (aeval P (Chebyshev.C k N) * aeval Q (Chebyshev.C k N)) -
        ((ρ : k) ^ (-8 : ℤ)) ^ N ^ 2 • aeval R (Chebyshev.C k N) := by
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
  have hT := Skein.CyclicTorus.aeval_smul_mul_sub hp hN
  rw [e8] at hT ⊢
  exact aeval_eq_of_model (Rules.of_cyclic hαβ r₁ r₂ r₃)
    (Skein.CyclicTorus.linearIndependent_monomials ρ) (Rules.of_cyclic hαβ h₁ h₂ h₃)
    (Chebyshev.C k N) _ _ _ hT

/-- **Chebyshev product formula for a cyclic triple.**  Over an algebraically closed field, if
`P`, `Q`, `R` satisfy the cyclic relations `A P Q - A⁻¹ Q P = (A² - A⁻²) R` and `A⁴` is a
primitive `N`-th root of unity, then
`T_N(P) T_N(Q) = A^(N²) T_N(R) + A^(-N²) T_N(A P Q - A² R)`. -/
theorem chebyshev_mul_of_cyclic [IsAlgClosed k] (A : kˣ) {N : ℕ} (hN : 0 < N)
    (hA : IsPrimitiveRoot ((A : k) ^ 4) N) {P Q R : B}
    (h₁ : (A : k) • (P * Q) - ((A⁻¹ : kˣ) : k) • (Q * P) =
      ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) • R)
    (h₂ : (A : k) • (Q * R) - ((A⁻¹ : kˣ) : k) • (R * Q) =
      ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) • P)
    (h₃ : (A : k) • (R * P) - ((A⁻¹ : kˣ) : k) • (P * R) =
      ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) • Q) :
    aeval P (Chebyshev.C k N) * aeval Q (Chebyshev.C k N) =
      (A : k) ^ ((N : ℤ) ^ 2) • aeval R (Chebyshev.C k N) +
        (A : k) ^ (-(N : ℤ) ^ 2) •
          aeval ((A : k) • (P * Q) - (A : k) ^ 2 • R) (Chebyshev.C k N) := by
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
  have key := aeval_chebyshev_of_root ρ hN hp (P := P) (Q := Q) (R := R)
    (by rw [hρ4, hρ4', hρ8, hρ8']; exact h₁) (by rw [hρ4, hρ4', hρ8, hρ8']; exact h₂)
    (by rw [hρ4, hρ4', hρ8, hρ8']; exact h₃)
  rw [hρ4', hρ8] at key
  have e1 : (A : k) ^ (-(N : ℤ) ^ 2) * (A : k) ^ N ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hA0]; simp
  have e2 : (A : k) ^ (-(N : ℤ) ^ 2) * ((A : k) ^ 2) ^ N ^ 2 = (A : k) ^ ((N : ℤ) ^ 2) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hA0]; congr 1; push_cast; ring
  rw [key, smul_sub, smul_smul, smul_smul, e1, e2, one_smul]
  abel

/-- **Chebyshev product formula for a cyclic triple** over `ℂ`: if `P`, `Q`, `R` satisfy the
cyclic relations `ξ P Q - ξ⁻¹ Q P = (ξ² - ξ⁻²) R` and `ξ⁴` is a primitive `N`-th root of unity,
then `T_N(P) T_N(Q) = ξ^(N²) T_N(R) + ξ^(-N²) T_N(ξ P Q - ξ² R)`. -/
theorem chebyshev_mul_of_cyclicTriple {B : Type*} [Ring B] [Algebra ℂ B] (ξ : ℂˣ) {N : ℕ}
    (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) {P Q R : B}
    (h₁ : (ξ : ℂ) • (P * Q) - ((ξ⁻¹ : ℂˣ) : ℂ) • (Q * P) =
      ((ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • R)
    (h₂ : (ξ : ℂ) • (Q * R) - ((ξ⁻¹ : ℂˣ) : ℂ) • (R * Q) =
      ((ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • P)
    (h₃ : (ξ : ℂ) • (R * P) - ((ξ⁻¹ : ℂˣ) : ℂ) • (P * R) =
      ((ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • Q) :
    aeval P (Chebyshev.C ℂ N) * aeval Q (Chebyshev.C ℂ N) =
      (ξ : ℂ) ^ ((N : ℤ) ^ 2) • aeval R (Chebyshev.C ℂ N) +
        (ξ : ℂ) ^ (-(N : ℤ) ^ 2) •
          aeval ((ξ : ℂ) • (P * Q) - (ξ : ℂ) ^ 2 • R) (Chebyshev.C ℂ N) :=
  chebyshev_mul_of_cyclic ξ hN hξ h₁ h₂ h₃

end CyclicRelations
