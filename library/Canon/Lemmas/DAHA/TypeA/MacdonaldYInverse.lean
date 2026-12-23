/-
The Macdonald operator in terms of the inverse elements `Y_i⁻¹`.
-/
import Canon.DAHA.TypeA.Macdonald
import Canon.Lemmas.DAHA.TypeA.DeltaSum

/-!
# The Macdonald operator and the inverse Dunkl elements

## Main results

* `DAHA.TypeA.macdonaldOperator_eq`: `D = v^n (Y_1⁻¹ + ⋯ + Y_N⁻¹)`.
-/

namespace DAHA.TypeA

variable {K : Type*} [Field K]

/-- The operator `δ₁` is `v^n` times the sum of the `Y_(i+1)⁻¹`. -/
theorem macdonaldOperator_eq (n : ℕ) (q v : Kˣ) :
    macdonaldOperator n q v = ((v ^ n : Kˣ) : K) •
      ∑ i ∈ Finset.range (n + 1), scaledRep n q 1 v
        (((y i)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) := by
  rw [macdonaldOperator, ← map_sum, ← map_sum]
  exact congrArg (fun a => ((v ^ n : Kˣ) : K) • scaledRep n q 1 v a) sum_deltaWord_eq

end DAHA.TypeA
