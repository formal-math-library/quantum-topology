import Canon.AlgebraicTopology.SteenrodAlgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A module over the mod 3 Steenrod algebra with three cells

The mod 3 Steenrod algebra acts on `𝔽₃{x₀, x₄, x₈}` with `P¹x₀ = x₄`, `P¹x₄ = x₈` and `β = 0`. So
`P¹P¹` is not zero.

## Main definitions

* `ComplementaryLemmas.ReducedPowerModule.action`: the action, as a map to 3 × 3 matrices.
-/

open SteenrodAlgebra

noncomputable section

namespace ComplementaryLemmas.ReducedPowerModule

/-- `P¹` on `𝔽₃{x₀, x₄, x₈}`: `x₀ ↦ x₄ ↦ x₈ ↦ 0`. -/
def raise : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]]

/-- The operations `β` and `Pⁿ` on `𝔽₃{x₀, x₄, x₈}`. -/
def generator : Generator → Matrix (Fin 3) (Fin 3) (ZMod 3)
  | .bockstein => 0
  | .power 0 => 1
  | .power 1 => raise
  | .power 2 => -(raise * raise)
  | .power (_ + 3) => 0

theorem generator_power_of_three_le {n : ℕ} (h : 3 ≤ n) : generator (.power n) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rfl

theorem generator_mul_eq_zero {m n : ℕ} (h : 3 ≤ m + n) :
    generator (.power m) * generator (.power n) = 0 := by
  obtain hm | hm := Nat.lt_or_ge m 3
  · obtain hn | hn := Nat.lt_or_ge n 3
    · interval_cases m <;> interval_cases n <;> first | omega | (simp only [generator]; decide)
    · rw [generator_power_of_three_le hn, mul_zero]
  · rw [generator_power_of_three_le hm, zero_mul]

/-- The action of the mod 3 Steenrod algebra on `𝔽₃{x₀, x₄, x₈}`. -/
def action : SteenrodAlgebra 3 →ₐ[ZMod 3] Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  RingQuot.liftAlgHom (ZMod 3) ⟨FreeAlgebra.lift (ZMod 3) generator, fun x y h => by
    cases h with
    | power_zero => simp [generator]
    | bockstein_two h => exact absurd h (by decide)
    | adem_two _ _ h => exact absurd h (by decide)
    | bockstein_sq _ => simp [generator]
    | adem_odd a b _ ha hab =>
      simp only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
      obtain h | h := Nat.lt_or_ge (a + b) 3
      · obtain rfl : a = 1 := by omega
        obtain rfl : b = 1 := by omega
        simp only [generator]
        decide
      · rw [generator_mul_eq_zero h, eq_comm]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [generator_mul_eq_zero (by have := Nat.div_le_self a 3; omega), smul_zero]
    | adem_odd_bockstein a b _ _ _ => simp [generator]⟩

theorem action_power (n : ℕ) : action (power 3 n) = generator (.power n) := by
  simp [action, power]

/-- `P¹P¹` is not zero in the mod 3 Steenrod algebra. -/
theorem power_one_mul_power_one_ne_zero : power 3 1 * power 3 1 ≠ 0 := fun h => by
  have h' := congrArg action h
  rw [map_mul, action_power, map_zero] at h'
  exact absurd h' (by simp only [generator]; decide)

end ComplementaryLemmas.ReducedPowerModule

end
