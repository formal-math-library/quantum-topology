/-
The coefficients of the colour of a level for sl₂.
-/
import Canon.Export.Invariant.AlcoveColour
import Canon.Lemmas.Export.Invariant.PowerSubstitution
import Canon.Lemmas.RootSystem.LevelWeightsRankOne
import Canon.Lemmas.RootSystem.QuantumRatio

/-!
# The colour of a level for `sl₂`

The coefficients of `Export.alcoveColour` are quantum dimensions in which the variable `v` is
replaced by `X ^ D`.  For `sl₂` they are the quantum integers in `X ^ 2`.

## Main statements

* `Export.quantumDimension_typeA_one`: the quantum dimensions of the modules of `sl₂`.
* `Export.alcoveColour_typeA_one`: the coefficients of the colour of a level.
-/

open QuantumGroup QuantumGroup.CartanDatum WRT.Lie

noncomputable section

namespace Export

/-- The quantum dimension `[n + 1]` of the module of highest weight `n` of quantum `sl₂` is the sum
of the powers of `v` with the exponents `-n, -n + 2, …, n`. -/
theorem quantumDimension_typeA_one (n : ℕ) :
    (typeA 1).quantumDimension (fun _ => (n : ℤ)) =
      ∑ j ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℚ) ^ (2 * (j : ℤ) - n) := by
  have h1 : (typeA 1).form ![1] ((fun _ => (n : ℤ)) + (typeA 1).rho) = (n : ℤ) + 1 := by
    simp [form, rho, typeA, ofSymm]
  have h2 : (typeA 1).form ![1] (typeA 1).rho = 1 := by
    simp [form, rho, typeA, ofSymm]
  rw [quantumDimension, if_pos ⟨isSimple_typeA1, fun i => Int.natCast_nonneg n⟩,
    positiveRoots_typeA1, finprod_mem_coe_finset, Finset.prod_singleton, h1, h2,
    div_eq_iff (RatFunc.X_zpow_sub_X_zpow_neg_ne_zero one_ne_zero), Finset.sum_mul]
  have h := Finset.sum_range_sub (fun j : ℕ => (RatFunc.X : RatFunc ℚ) ^ (2 * (j : ℤ) - n - 1))
    (n + 1)
  rw [show (2 * ((n + 1 : ℕ) : ℤ) - n - 1) = (n : ℤ) + 1 by push_cast; ring,
    show (2 * ((0 : ℕ) : ℤ) - n - 1) = -((n : ℤ) + 1) by push_cast; ring] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, ← zpow_add₀ RatFunc.X_ne_zero, ← zpow_add₀ RatFunc.X_ne_zero]
  congr 2
  push_cast
  ring

/-- **The colour of a level for `sl₂`.**  The module of highest weight `n ≤ k` has in the colour of
level `k` the coefficient `[n + 1]`, a sum of even powers of `X = v ^ (1 / 2)`. -/
theorem alcoveColour_typeA_one {k n : ℕ} (hn : n ≤ k) :
    alcoveColour (typeA 1) k (fun _ => (n : ℤ)) =
      ∑ j ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℂ) ^ (2 * (2 * (j : ℤ) - n)) := by
  obtain ⟨φ, hφ, h⟩ := exists_ringHom_eval_ratParam ((typeA 1).index_pos isSimple_typeA1.1)
  rw [alcoveColour, if_pos (typeA1_mem_levelWeights_iff.2
    ⟨Int.natCast_nonneg n, by exact_mod_cast hn⟩), h, quantumDimension_typeA_one, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zpow₀, hφ, QuantumInvariant.index_typeA_one, ← zpow_mul]

end Export

end
