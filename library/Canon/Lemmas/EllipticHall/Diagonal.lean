/-
The elliptic Hall algebra at equal parameters.
-/
import Canon.EllipticHall.Basic
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The specialised elliptic Hall algebra

The algebra with the coefficients `[d]_s²` is the elliptic Hall algebra `E_(q,t)` at
`q = t = s⁻²`.

## Main results

* `EllipticHall.DiagonalAlgebra.exists_hallAlgebra_algEquiv`
-/

namespace EllipticHall

open Finset QuantumGroup

variable {K : Type*} [Field K]

/-- A geometric sum of the squares of a unit, balanced, is the quantum integer. -/
private theorem zpow_mul_sum (u : Kˣ) (d : ℕ) :
    ((u ^ ((d : ℤ) - 1) : Kˣ) : K) * ∑ j ∈ range d, (((u⁻¹ : Kˣ) : K) ^ 2) ^ j = qInt u d := by
  rw [qInt_natCast, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, ← zpow_natCast, ← zpow_neg,
    ← zpow_add]
  push_cast
  ring_nf

/-- **The specialised elliptic Hall algebra** is the elliptic Hall algebra at `q = t = s⁻²`,
generator to generator. -/
theorem DiagonalAlgebra.exists_hallAlgebra_algEquiv [CharZero K] (s : Kˣ) :
    ∃ e : HallAlgebra (((s⁻¹ : Kˣ) : K) ^ 2) (((s⁻¹ : Kˣ) : K) ^ 2) ≃ₐ[K] DiagonalAlgebra s,
      ∀ x, e (HallAlgebra.u _ _ x) = DiagonalAlgebra.u s x := by
  have key : ∀ T : Index → FreeAlgebra K Index, T = diagonalTerm s →
      ∃ e : RingQuot (IsHallRelation T) ≃ₐ[K] DiagonalAlgebra s,
        ∀ x, e (RingQuot.mkAlgHom K (IsHallRelation T) (gen x)) = DiagonalAlgebra.u s x := by
    rintro T rfl
    exact ⟨AlgEquiv.refl, fun _ => rfl⟩
  refine key _ (funext fun z => ?_)
  have hd : (deg (z : ℤ × ℤ) : K) ≠ 0 := Nat.cast_ne_zero.2 (deg_pos z.2).ne'
  rw [hallTerm_of_eq _ _ (by simp [alpha]), diagonalTerm]
  refine congrArg (fun c : K => c • gen z) ?_
  have h1 := zpow_mul_sum s (deg (z : ℤ × ℤ))
  have h2 := zpow_mul_sum s⁻¹ (deg (z : ℤ × ℤ))
  rw [qInt_inv, inv_inv] at h2
  have h3 : ((s ^ ((deg (z : ℤ × ℤ) : ℤ) - 1) : Kˣ) : K) *
      ((s⁻¹ ^ ((deg (z : ℤ × ℤ) : ℤ) - 1) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]
  have h4 : (((s⁻¹ : Kˣ) : K) ^ 2)⁻¹ = (s : K) ^ 2 := by simp
  have h5 : (((s⁻¹ : Kˣ) : K) ^ 2)⁻¹ * ((s⁻¹ : Kˣ) : K) ^ 2 = 1 := inv_mul_cancel₀ (by simp)
  rw [alphaRatio, h5, h4]
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [mul_div_cancel_right₀ _ hd, sq (qInt s _)]
  nth_rewrite 1 [← h1]
  rw [← h2, mul_mul_mul_comm, h3, one_mul]

end EllipticHall
