import Canon.Algebra.Homology.MultiGradedEuler
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Linarith


open AddMonoidAlgebra (single)

namespace MultiGraded.Widening

theorem finrank_rat_ite_neg {c : Prop} [Decidable c] (hc : ¬c) :
    Module.finrank ℚ (Fin (if c then 1 else 0) → ℚ) = 0 := by
  rw [if_neg hc]
  exact Module.finrank_zero_of_subsingleton

theorem finrank_rat_ite_pos {c : Prop} [Decidable c] (hc : c) :
    Module.finrank ℚ (Fin (if c then 1 else 0) → ℚ) = 1 := by
  rw [if_pos hc]
  simp

theorem third_not_mem_halfInt : ¬ ∃ n : ℤ, (n : ℚ) / 2 = 1 / 3 := by
  rintro ⟨n, hn⟩
  have h3 : ((3 * n : ℤ) : ℚ) = 2 := by push_cast; linarith
  have h3' : 3 * n = 2 := by exact_mod_cast h3
  omega

theorem eulerChar_rat_third :
    eulerChar ℚ (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 1 / 3 then 1 else 0) → ℚ) =
      single (1 / 3) 1 := by
  rw [eulerChar, finsum_eq_single _ ((0 : ℤ), (1 / 3 : ℚ))]
  · have h0 : (0 : ℤ) = 0 ∧ (1 / 3 : ℚ) = 1 / 3 := ⟨rfl, rfl⟩
    rw [finrank_rat_ite_pos h0]
    simp
  · intro p hp
    have hc : ¬(p.1 = 0 ∧ p.2 = 1 / 3) := fun h => hp (Prod.ext h.1 h.2)
    rw [finrank_rat_ite_neg hc]
    simp

theorem eulerChar_rat_third_ne_zero :
    eulerChar ℚ (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 1 / 3 then 1 else 0) → ℚ) ≠ 0 := by
  rw [eulerChar_rat_third]
  exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero

end MultiGraded.Widening
