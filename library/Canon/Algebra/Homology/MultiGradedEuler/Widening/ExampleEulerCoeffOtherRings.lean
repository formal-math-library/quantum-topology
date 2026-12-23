import Canon.Algebra.Homology.MultiGradedEuler
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition


namespace MultiGraded.Widening

theorem eulerCoeff_zmod_two_zmod_two :
    eulerCoeff (ZMod 2) (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 2 else 0) → ZMod 2) 0 =
      2 := by
  rw [eulerCoeff, finsum_eq_single _ (0 : ℤ) fun i hi => ?_]
  · rw [if_pos ⟨rfl, rfl⟩, Module.finrank_fin_fun, Int.negOnePow_zero, Units.val_one, one_mul]
    rfl
  · rw [if_neg fun h => hi h.1, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

theorem eulerCoeff_zmod_two_int :
    eulerCoeff ℤ (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 2 else 0) → ZMod 2) 0 = 0 := by
  have htors : Module.finrank ℤ (Fin 2 → ZMod 2) = 0 := by
    apply Module.finrank_eq_of_rank_eq
    rw [Nat.cast_zero, rank_eq_zero_iff]
    intro x
    refine ⟨2, two_ne_zero, ?_⟩
    funext j
    rw [Pi.smul_apply, zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul,
      Pi.zero_apply]
  rw [eulerCoeff, finsum_eq_single _ (0 : ℤ) fun i hi => ?_]
  · rw [if_pos ⟨rfl, rfl⟩, htors, Nat.cast_zero, mul_zero]
  · rw [if_neg fun h => hi h.1, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

theorem eulerCoeff_rat_third :
    eulerCoeff ℚ (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 1 / 3 then 1 else 0) → ℚ) (1 / 3) =
      1 := by
  rw [eulerCoeff, finsum_eq_single _ (0 : ℤ) fun i hi => ?_]
  · rw [if_pos ⟨rfl, rfl⟩, Module.finrank_fin_fun, Int.negOnePow_zero, Units.val_one, one_mul,
      Nat.cast_one]
  · rw [if_neg fun h => hi h.1, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

theorem eulerCoeff_finsupp :
    eulerCoeff ℤ (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 1 else 0) → (ℕ →₀ ℤ)) 0 =
      0 := by
  have hinf : Module.finrank ℤ (Fin 1 → (ℕ →₀ ℤ)) = 0 := by
    rw [(LinearEquiv.funUnique (Fin 1) ℤ (ℕ →₀ ℤ)).finrank_eq, Module.finrank,
      rank_finsupp_self', Cardinal.mk_nat, Cardinal.aleph0_toNat]
  rw [eulerCoeff, finsum_eq_single _ (0 : ℤ) fun i hi => ?_]
  · rw [if_pos ⟨rfl, rfl⟩, hinf, Nat.cast_zero, mul_zero]
  · rw [if_neg fun h => hi h.1, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end MultiGraded.Widening
