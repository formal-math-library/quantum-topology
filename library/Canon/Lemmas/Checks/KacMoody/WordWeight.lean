/-
The weight of a product of divided powers in the quantum group.
-/
import Canon.QuantumGroup.SignedSequence
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The weight of a signed sequence is that of its element

A signed sequence with divided powers stands for a product of the `E_i^(a)` and `F_i^(a)` in the
quantum group.  `QuantumGroup.Udot.wtDiv` is the weight of that product, the amount by which it
moves the weight spaces of a representation.

## Main results

* `Checks.WordWeight.K_mul_prod`: the torus element `K_μ` commutes with the product up to `q` to
  the power `⟨μ, wt⟩`.
-/

open QuantumGroup

namespace Checks.WordWeight

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k] (q : kˣ)
  (R : LatticeDatum C Λ)

/-- The divided power that a letter stands for. -/
noncomputable def letter (s : ℤˣ × I × ℕ) : Uq k q R :=
  dividedPowerB (q ^ C.d s.2.1) (if s.1 = 1 then Uq.E k q R s.2.1 else Uq.F k q R s.2.1) s.2.2

/-- The torus element `K_μ` commutes with a divided power up to a power of `q`. -/
theorem K_mul_letter (s : ℤˣ × I × ℕ) (μ : Λ) : Uq.K k q R μ * letter q R s =
    ((q ^ (((s.2.2 : ℤ) * ((s.1 : ℤˣ) : ℤ)) • R.pairing s.2.1) μ : kˣ) : k) •
      (letter q R s * Uq.K k q R μ) := by
  obtain ⟨ε, i, a⟩ := s
  obtain rfl | rfl := Int.units_eq_one_or ε
  · rw [letter, if_pos rfl, mul_dividedPower_of_mul_eq_smul _ _ (Uq.K_mul_E μ i),
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    simp [mul_comm]
  · have h : ¬(-1 : ℤˣ) = 1 := by decide
    rw [letter, if_neg h, mul_dividedPower_of_mul_eq_smul _ _ (Uq.K_mul_F μ i),
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    simp [mul_comm]

/-- **The weight of a signed sequence.**  The torus element `K_μ` commutes with the product of
divided powers that the sequence stands for, up to `q` to the power `⟨μ, wt⟩`. -/
theorem K_mul_prod (w : List (ℤˣ × I × ℕ)) (μ : Λ) : Uq.K k q R μ * (w.map (letter q R)).prod =
    ((q ^ Udot.wtDiv (fun i => R.pairing i) w μ : kˣ) : k) •
      ((w.map (letter q R)).prod * Uq.K k q R μ) := by
  induction w with
  | nil => simp [Udot.wtDiv]
  | cons s w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, K_mul_letter, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    rfl

end Checks.WordWeight
