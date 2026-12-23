/-
`V(λ)` over the quantum group with the torus of the dual weight lattice is integrable.
-/
import Canon.QuantumGroup.IntegrableModule
import Canon.Lemmas.QuantumGroup.IntegrableBridge

/-!
# `V(λ)` with the torus `q ^ h` is integrable

The results of `Canon.Lemmas.QuantumGroup.IntegrableBridge` on `V(λ)` over an arbitrary lattice
datum, read for `QuantumGroup.IntegrableModule W lam hlam` and the torus `q ^ h`, `h` in the dual
of the weight lattice.

## Main results

* `QuantumGroup.IntegrableModule.isTypeOne_torus`
* `QuantumGroup.IntegrableModule.exists_torus_E_pow_smul_eq_zero`,
  `QuantumGroup.IntegrableModule.exists_torus_F_pow_smul_eq_zero`
-/

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- `V(lam)` is the sum of its weight spaces at the integral weights of the torus `q ^ h`. -/
theorem isTypeOne_torus :
    IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
      (IntegrableModule W lam hlam) :=
  RootForm.isTypeOne_uqModule C (labels W lam) W.torusDatum (eval_torus_root W lam hlam)

/-- The generator `E_i` acts locally nilpotently on `V(lam)`. -/
theorem exists_torus_E_pow_smul_eq_zero (i : I) (x : IntegrableModule W lam hlam) :
    ∃ N : ℕ, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum i ^ N • x = 0 :=
  RootForm.exists_E_pow_uqModule_smul_eq_zero C (labels W lam) W.torusDatum
    (eval_torus_root W lam hlam) i x

/-- The generator `F_i` acts locally nilpotently on `V(lam)`. -/
theorem exists_torus_F_pow_smul_eq_zero (i : I) (x : IntegrableModule W lam hlam) :
    ∃ N : ℕ, Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum i ^ N • x = 0 :=
  RootForm.exists_F_pow_uqModule_smul_eq_zero C (labels W lam) W.torusDatum
    (eval_torus_root W lam hlam) i x

end IntegrableModule

end QuantumGroup
