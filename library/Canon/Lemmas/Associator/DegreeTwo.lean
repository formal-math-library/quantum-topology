import Canon.Lemmas.Associator.PentagonHexagon.LowDegree
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# The term of degree two of a Drinfeld associator

The hexagon relation in degree two determines the first term of a Drinfeld associator after `1`.

## Main results

* `Associator.IsDrinfeldAssociator.component_two`: the term is `μ² / 24 (A B - B A)`.
-/

namespace Associator

open PowerSeries

/-- **The term of degree two of a Drinfeld associator** with the parameter `μ` is
`μ² / 24 (A B - B A)`. -/
theorem IsDrinfeldAssociator.component_two {K : Type*} [Field K] [Algebra ℚ K] {μ : K}
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))} (h : IsDrinfeldAssociator μ φ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 2 φ = (μ ^ 2 / 24) •
      (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) := by
  have := algebraRat.charZero K
  obtain ⟨γ, hγ⟩ := exists_component_two_eq h.groupLike h.component_one
  let A := FreeAlgebra.ι K (0 : Fin 2)
  let B := FreeAlgebra.ι K (1 : Fin 2)
  let c : K := (2⁻¹ : ℚ) • μ
  have e : hexagonSide φ c B (-A - B) A = expSeries c (-A) := by
    have h1 := KV.expSeries_neg_mul_expSeries c A
    have h2 : expSeries c A * hexagonSide φ c B (-A - B) A = 1 := by
      rw [← h.hexagon, hexagonSide]
      simp only [mul_assoc]
      rfl
    rw [← one_mul (hexagonSide φ c B (-A - B) A), ← h1, mul_assoc, h2, mul_one]
  have key := coeff_two_hexagonSide h.groupLike h.component_one hγ c B (-A - B)
  rw [show -B - (-A - B) = A by abel, show B + (-A - B) = -A by abel, e, left_eq_add] at key
  have hne : B * (-A - B) - (-A - B) * B ≠ 0 := fun h0 => by
    have h1 := congrFun (congrFun (congrArg (FreeAlgebra.lift K
      ![!![0, 1; 0, 0], (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) K)]) h0) 0) 0
    simp [A, B] at h1
  have hc := (smul_eq_zero.1 key).resolve_right hne
  rw [hγ, show γ = μ ^ 2 / 24 by
    simp only [c, Algebra.smul_def, map_inv₀, map_ofNat] at hc
    linear_combination hc / 3]

end Associator
