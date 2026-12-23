/-
The generic Verma module over the formal power series in `ħ`.
-/
import Canon.Lemmas.BraidRep.GenericVerma.Action
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The generic Verma module over the formal power series

Jackson and Kerler define the generic Verma module over the ring `ℚ[λ][[ħ]]`, where `q = exp ħ`,
`s = exp (ħ λ)` and `K = exp (ħ H)`.  Over a field that contains this ring their operators are those
of `QuantumGroup.GenericVerma.rep q s`.

* `QuantumGroup.GenericVerma.exists_rep_eq_exp`.
-/

open Polynomial
open PowerSeries (exp rescale exp_mul_exp_eq_exp_add)
open scoped PowerSeries

noncomputable section

namespace QuantumGroup.GenericVerma

/-- The series `exp (ħ x)` for `x` in `ℚ[λ]`, a unit. -/
private def expHom : Multiplicative ℚ[X] →* ℚ[X]⟦X⟧ˣ where
  toFun x :=
    { val := rescale x.toAdd (exp ℚ[X])
      inv := rescale (-x.toAdd) (exp ℚ[X])
      val_inv := by rw [exp_mul_exp_eq_exp_add, add_neg_cancel]; simp
      inv_val := by rw [exp_mul_exp_eq_exp_add, neg_add_cancel]; simp }
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (exp_mul_exp_eq_exp_add x.toAdd y.toAdd).symm

/-- The quotients `sinh (ħ x) / sinh ħ` are power series. -/
private theorem exists_sinh_quotient : ∃ n : ℚ[X] → ℚ[X]⟦X⟧, ∀ x,
    (exp ℚ[X] - rescale (-1) (exp ℚ[X])) * n x =
      rescale x (exp ℚ[X]) - rescale (-x) (exp ℚ[X]) := by
  let d (x : ℚ[X]) : ℚ[X]⟦X⟧ := rescale x (exp ℚ[X]) - rescale (-x) (exp ℚ[X])
  let g (x : ℚ[X]) : ℚ[X]⟦X⟧ := .mk fun m => PowerSeries.coeff (m + 1) (d x)
  have hg (x : ℚ[X]) : PowerSeries.X * g x = d x := by
    have h : PowerSeries.constantCoeff (d x) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_rescale,
        PowerSeries.coeff_rescale, pow_zero, pow_zero, sub_self]
    conv_rhs => rw [PowerSeries.eq_X_mul_shift_add_const (d x), h, map_zero, add_zero]
  have hu : IsUnit (g 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h : PowerSeries.constantCoeff (g 1) = C 2 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_ofNat]
      simp [g, d, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_add_one_eq_two]
    rw [h]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map C
  obtain ⟨u, hu⟩ := hu
  refine ⟨fun x => g x * ↑u⁻¹, fun x => ?_⟩
  have h1 : exp ℚ[X] - rescale (-1) (exp ℚ[X]) = PowerSeries.X * (u : ℚ[X]⟦X⟧) := by
    rw [hu, hg]
    simp [d]
  rw [h1, mul_mul_mul_comm, Units.mul_inv, mul_one, hg]

/-- **The generic Verma module of Jackson and Kerler over `ℚ[λ][[ħ]]`.** In a field that contains
this ring let `q = exp ħ` and `s = exp (ħ λ)`, and let `[x]` be the series `sinh (ħ x) / sinh ħ`.
Then `K` acts by `exp (ħ H)`, where `H v_j = (λ - 2 j) v_j`, and `E v_(j+1) = v_j`, `E v_0 = 0`,
`F v_j = [j + 1] [λ - j] v_(j+1)`. -/
theorem exists_rep_eq_exp {k : Type*} [Field k] [Algebra ℚ[X]⟦X⟧ k]
    (hk : Function.Injective (algebraMap ℚ[X]⟦X⟧ k)) :
    ∃ (q s : kˣ) (n : ℚ[X] → ℚ[X]⟦X⟧), (q : k) = algebraMap _ k (exp ℚ[X]) ∧
      (s : k) = algebraMap _ k (rescale X (exp ℚ[X])) ∧
      (∀ x, (exp ℚ[X] - rescale (-1) (exp ℚ[X])) * n x =
        rescale x (exp ℚ[X]) - rescale (-x) (exp ℚ[X])) ∧
      rep q s (Uq.E k q _ 0) (Finsupp.single 0 1) = 0 ∧ ∀ j : ℕ,
        rep q s (Uq.K k q _ (Finsupp.single 0 1)) (Finsupp.single j 1) =
          algebraMap _ k (rescale (X - 2 * (j : ℚ[X])) (exp ℚ[X])) • Finsupp.single j 1 ∧
        rep q s (Uq.E k q _ 0) (Finsupp.single (j + 1) 1) = Finsupp.single j 1 ∧
        rep q s (Uq.F k q _ 0) (Finsupp.single j 1) =
          algebraMap _ k (n ((j : ℚ[X]) + 1) * n (X - (j : ℚ[X]))) • Finsupp.single (j + 1) 1 := by
  obtain ⟨n, hn⟩ := exists_sinh_quotient
  let e (x : ℚ[X]) : kˣ := Units.map (algebraMap ℚ[X]⟦X⟧ k).toMonoidHom (expHom (.ofAdd x))
  have he (x : ℚ[X]) : (e x : k) = algebraMap _ k (rescale x (exp ℚ[X])) := rfl
  have hadd (x y : ℚ[X]) : e (x + y) = e x * e y := by simp [e]
  have hpow (m : ℤ) : e 1 ^ m = e m := by
    simp only [e, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  have hone : (e 1 : k) = algebraMap _ k (exp ℚ[X]) := by rw [he]; simp
  have hinv (x : ℚ[X]) : e (-x) = (e x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel]; simp [e])
  have hD (x : ℚ[X]) : ((e 1 : k) - ((e 1)⁻¹ : kˣ)) * algebraMap _ k (n x) =
      (e x : k) - (e (-x) : k) := by
    rw [← hinv, he (-1), hone, he, he, ← map_sub, ← map_sub, ← map_mul, hn]
  have hne : (e 1 : k) - ((e 1)⁻¹ : kˣ) ≠ 0 := fun h => by
    rw [← hinv, he (-1), hone, sub_eq_zero] at h
    have h1 := congrArg (PowerSeries.coeff 1) (hk h)
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at h1
    simp [eq_neg_iff_add_eq_zero, one_add_one_eq_two] at h1
  refine ⟨e 1, e X, n, hone, he X, hn, rep_E_single_zero _ _, fun j =>
    ⟨?_, rep_E_single_succ _ _ j, ?_⟩⟩
  · rw [rep_K_single, ← he]
    congr 1
    have h : e (X - 2 * (j : ℚ[X])) = e X * (e 1)⁻¹ ^ (2 * j) := by
      rw [sub_eq_add_neg, hadd, hinv, inv_pow, ← zpow_natCast, hpow]
      simp
    rw [h, Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [rep_F_single, map_mul]
    congr 1
    have h1 : qInt (e 1) ((j : ℤ) + 1) = algebraMap _ k (n ((j : ℚ[X]) + 1)) := by
      refine mul_left_cancel₀ hne ?_
      rw [sub_inv_mul_qInt, hD, hpow, hpow]
      simp
    have h2 : (e X : k) * ((e 1 ^ (-(j : ℤ)) : kˣ) : k) -
        ((e X)⁻¹ : kˣ) * ((e 1 ^ (j : ℤ) : kˣ) : k) =
          ((e 1 : k) - ((e 1)⁻¹ : kˣ)) * algebraMap _ k (n (X - (j : ℚ[X]))) := by
      rw [hD, ← hinv, hpow, hpow, ← Units.val_mul, ← Units.val_mul, ← hadd, ← hadd, neg_sub,
        neg_add_eq_sub]
      simp [sub_eq_add_neg]
    rw [lowerCoeff, h1, h2]
    field_simp

end QuantumGroup.GenericVerma

end
