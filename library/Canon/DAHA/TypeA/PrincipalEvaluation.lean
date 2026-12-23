/-
Evaluation of Laurent polynomials at the point `(1, t, …, t^(N-1))`.
-/
import Canon.DAHA.TypeA.Operators

/-!
# The principal point

For `t = v²` the value of a Laurent polynomial in `N = n + 1` variables at `X_(j+1) = t^j`.

## Main definitions

* `DAHA.TypeA.evalPow v`: the evaluation.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- Evaluation at `X_(j+1) = t^j`, with `t = v²`: the value at `t^(-ρ)` after every variable is
multiplied by `v^n = t^((N-1)/2)`. -/
def evalPow (v : Kˣ) : Laurent K n →ₐ[K] K :=
  (evalRho v).comp (AddMonoidAlgebra.lift K (Laurent K n) (Exponent n)
    { toFun := fun a => ((v ^ ((n : ℤ) * ∑ j, a.toAdd j) : Kˣ) : K) • mon a.toAdd
      map_one' := by simp [mon, AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp [mon, mul_add, Finset.sum_add_distrib, zpow_add, smul_mul_smul_comm] })

end DAHA.TypeA

end
