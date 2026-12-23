/-
Sums of a function of pairs of residues over lines.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.LinearCombination

/-!
# Sums over the lines in the plane modulo `N`

A function of pairs of residues modulo `N` is determined by its sums over lines, as its Fourier
transform is. This file has a version of this for the lines that avoid zero.

## Main statements

* `ComplementaryLemmas.Horocycle.sum_class_eq_zero`: if the sums over the lines that avoid zero modulo `q`
  vanish, so do the sums over the classes modulo `q`, other than that of zero.
-/

open Matrix
open scoped MatrixGroups

namespace ComplementaryLemmas.Horocycle

variable {N q : ℕ} [NeZero N] [NeZero q]

/-- A vector of integers is a multiple of a column of a matrix of determinant one. -/
theorem exists_eq_mul_column (η : Fin 2 → ℤ) :
    ∃ (g : SL(2, ℤ)) (d : ℤ), ∀ i, η i = d * g i 1 := by
  rcases eq_or_ne (Int.gcd (η 0) (η 1)) 0 with h | h
  · rw [Int.gcd_eq_zero_iff] at h
    exact ⟨1, 0, fun i => by fin_cases i <;> simp [h.1, h.2]⟩
  · obtain ⟨g, h0, h1⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr
      (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero h))).exists_SL2_col 1
    refine ⟨g, Int.gcd (η 0) (η 1), fun i => ?_⟩
    fin_cases i
    · exact (h0 ▸ (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm)
    · exact (h1 ▸ (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm)

/-- The character sum over all vectors. -/
theorem sum_stdAddChar_dotProduct (w : Fin 2 → ZMod q) :
    ∑ η : Fin 2 → ZMod q, ZMod.stdAddChar (η ⬝ᵥ w) = if w = 0 then (q : ℂ) ^ 2 else 0 := by
  have h (b : ZMod q) := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)
  rw [Fintype.sum_equiv (finTwoArrowEquiv (ZMod q)) _
    (fun x => ZMod.stdAddChar (x.1 * w 0) * ZMod.stdAddChar (x.2 * w 1)) fun η => by
      rw [← AddChar.map_add_eq_mul]
      simp [dotProduct, Fin.sum_univ_two, finTwoArrowEquiv]]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Fintype.sum_mul_sum, h, h]
  have hw : w = 0 ↔ w 0 = 0 ∧ w 1 = 0 := by
    rw [funext_iff, Fin.forall_fin_two]; rfl
  by_cases h0 : w 0 = 0 <;> by_cases h1 : w 1 = 0 <;> simp [hw, h0, h1, ZMod.card, sq]

/-- **Functions with vanishing sums over the lines that avoid zero**: let `q` divide `N` and let `f`
be a function of pairs of residues modulo `N`. If the sums of `f` over the lines `v ⬝ η = b`, for
`b` not zero modulo `q` and every column `η` of a matrix of determinant one, vanish, then so do the
sums of `f` over the classes modulo `q` other than that of zero. -/
theorem sum_class_eq_zero (hq : q ∣ N) (f : (Fin 2 → ZMod N) → ℂ)
    (hf : ∀ (g : SL(2, ℤ)) (b : ZMod N), ZMod.castHom hq (ZMod q) b ≠ 0 →
      ∑ a, f (![a, b] ᵥ* (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N))) = 0)
    {v₀ : Fin 2 → ZMod q} (h₀ : v₀ ≠ 0) :
    ∑ v with (fun i => ZMod.castHom hq (ZMod q) (v i)) = v₀, f v = 0 := by
  set c := ZMod.castHom hq (ZMod q)
  have claim (η : Fin 2 → ZMod q) :
      ∑ v, f v * ZMod.stdAddChar (η ⬝ᵥ fun i => c (v i)) = ∑ v, f v := by
    choose η' hη' using fun i => ZMod.intCast_surjective (η i)
    obtain ⟨g, d, hd⟩ := exists_eq_mul_column η'
    let A : Matrix (Fin 2) (Fin 2) (ZMod N) :=
      ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N))
    let B : Matrix (Fin 2) (Fin 2) (ZMod N) :=
      (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N))
    have hAB : A * B = 1 := by
      rw [← Matrix.map_mul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]
      simp
    have hBA : B * A = 1 := by
      rw [← Matrix.map_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel]
      simp
    let e : (Fin 2 → ZMod N) ≃ (Fin 2 → ZMod N) :=
      ⟨(· ᵥ* A), (· ᵥ* B), fun w => by simp [vecMul_vecMul, hAB],
        fun w => by simp [vecMul_vecMul, hBA]⟩
    have hu (u : Fin 2 → ZMod N) : (η ⬝ᵥ fun i => c (u i)) = (d : ZMod q) * c ((u ᵥ* B) 1) := by
      simp only [vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, ← hη', hd]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [B, Matrix.map_apply, Int.cast_mul, eq_intCast, map_intCast]
      ring
    have hη (w : Fin 2 → ZMod N) :
        (η ⬝ᵥ fun i => c ((w ᵥ* A) i)) = (d : ZMod q) * c (w 1) := by
      rw [hu, vecMul_vecMul, hAB, vecMul_one]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← e.sum_comp,
      ← (finTwoArrowEquiv (ZMod N)).symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h2 (a : ZMod N) : f (e ((finTwoArrowEquiv (ZMod N)).symm (a, b))) *
        ZMod.stdAddChar (η ⬝ᵥ fun i => c (e ((finTwoArrowEquiv (ZMod N)).symm (a, b)) i)) -
          f (e ((finTwoArrowEquiv (ZMod N)).symm (a, b))) =
        f (![a, b] ᵥ* A) * (ZMod.stdAddChar ((d : ZMod q) * c b) - 1) := by
      rw [mul_sub, mul_one]
      have := hη ![a, b]
      exact congrArg (fun x => f (![a, b] ᵥ* A) * ZMod.stdAddChar x - f (![a, b] ᵥ* A)) this
    rw [Finset.sum_congr rfl fun a _ => h2 a, ← Finset.sum_mul]
    by_cases hb : c b = 0
    · rw [hb, mul_zero, AddChar.map_zero_eq_one, sub_self, mul_zero]
    · rw [hf g⁻¹ b hb, zero_mul]
  have key : ∑ η : Fin 2 → ZMod q, ZMod.stdAddChar (-(η ⬝ᵥ v₀)) *
      ∑ v, f v * ZMod.stdAddChar (η ⬝ᵥ fun i => c (v i)) =
      (q : ℂ) ^ 2 * ∑ v with (fun i => c (v i)) = v₀, f v := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h3 (η : Fin 2 → ZMod q) : ZMod.stdAddChar (-(η ⬝ᵥ v₀)) *
        (f v * ZMod.stdAddChar (η ⬝ᵥ fun i => c (v i))) =
        f v * ZMod.stdAddChar (η ⬝ᵥ ((fun i => c (v i)) - v₀)) := by
      rw [dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun η _ => h3 η, ← Finset.mul_sum, sum_stdAddChar_dotProduct]
    simp only [sub_eq_zero]
    split_ifs <;> ring
  have h4 : ∑ η : Fin 2 → ZMod q, ZMod.stdAddChar (-(η ⬝ᵥ v₀)) = 0 := by
    simp only [← dotProduct_neg]
    rw [sum_stdAddChar_dotProduct, if_neg (neg_ne_zero.mpr h₀)]
  rw [Finset.sum_congr rfl fun η _ => by rw [claim], ← Finset.sum_mul, h4, zero_mul] at key
  exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne q)))

end ComplementaryLemmas.Horocycle
