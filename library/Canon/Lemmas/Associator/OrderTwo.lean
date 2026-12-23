/-
The term of degree two of a Drinfeld associator.
-/
import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian

/-!
# The term of degree two of a Drinfeld associator

A Drinfeld associator with the parameter `1` begins with `1 + [A, B] / 24`.

## Main results

* `Associator.IsDrinfeldAssociator.coeff_two_eval`: its value on two elements of an algebra.
-/

namespace Associator.IsDrinfeldAssociator

open KV KV.Ass

/-- The term of degree two of the value `Φ(ħ a, ħ b)` of a Drinfeld associator with the parameter
`1`. -/
theorem coeff_two_eval {S : Type*} [Ring S] [Algebra ℚ S]
    {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) (a b : S) :
    PowerSeries.coeff 2 (Associator.eval Φ a b) = (24⁻¹ : ℚ) • (a * b - b * a) := by
  obtain ⟨h0, h1, h01, h10, h00, h11⟩ := KV.coeff_of_isDrinfeldAssociator_one hΦ
  have h : Φ - (1 + (24⁻¹ : ℚ) • (gen 0 * gen 1 - gen 1 * gen 0)) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart ℚ (Fin 2)) 3 := by
    rw [mem_degreeGE_iff_coeff]
    intro w hw
    match w, hw with
    | [], _ => simp [coeff_one, coeff_gen_mul, h0]
    | [z], _ => fin_cases z <;> simp [coeff_one, coeff_gen_mul, coeff_gen, h1]
    | [z, z'], _ =>
      fin_cases z <;> fin_cases z' <;>
        simp [coeff_one, coeff_gen_mul, coeff_gen, h00, h11, h10, h01]
  have h2 := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (mem_degreeGE_iff.1 h 2 (by norm_num)))
  rw [KV.coeff_eval, h2]
  change FreeAlgebra.lift ℚ ![a, b] (PowerSeries.coeff 2 (1 + (24⁻¹ : ℚ) •
    (PowerSeries.monomial 1 (FreeAlgebra.ι ℚ 0) * PowerSeries.monomial 1 (FreeAlgebra.ι ℚ 1) -
      PowerSeries.monomial 1 (FreeAlgebra.ι ℚ 1) * PowerSeries.monomial 1 (FreeAlgebra.ι ℚ 0)))) = _
  simp [PowerSeries.coeff_one, PowerSeries.monomial_mul_monomial]

end Associator.IsDrinfeldAssociator
