/-
Kashiwara's operators of `V(λ)` over the quantum group with the torus of the dual weight lattice.
-/
import Canon.QuantumGroup.IntegrableModule
import Canon.Crystal.KashiwaraModule
import Canon.Lemmas.QuantumGroup.IntegrableBridge

/-!
# Kashiwara's operators of `V(λ)` do not depend on the torus

The module `QuantumGroup.IntegrableModule W lam hlam` over the quantum group with the torus
`q ^ h`, `h` in the dual of the weight lattice, and the root lattice form
`QuantumGroup.IntegrableModule.RootForm C n` with `n i = ⟨h_i, lam⟩` have the same space, and the
generators `E_i`, `F_i`, `K_i` act on it by the same operators.  Hence the two modules have the
same Kashiwara operators, and the lemmas proved for the root lattice form apply to
`QuantumGroup.IntegrableModule W lam hlam`.
-/

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- For a dominant weight `lam`, a natural number is at most the label `⟨h_i, lam⟩` of `lam`
exactly when it is at most the integer `⟨h_i, lam⟩`. -/
theorem le_labels_iff {lam : P} (hlam : W.IsDominant lam) (i : I) (k : ℕ) :
    k ≤ labels W lam i ↔ (k : ℤ) ≤ W.coroot i lam :=
  Int.le_toNat (hlam i)

/-- For a dominant weight `lam`, the label `⟨h_i, lam⟩` of `lam`, as an integer, is the value of
the simple coroot `h_i` on `lam`. -/
theorem natCast_labels {lam : P} (hlam : W.IsDominant lam) (i : I) :
    (labels W lam i : ℤ) = W.coroot i lam :=
  Int.toNat_of_nonneg (hlam i)

/-- Kashiwara's operators `f̃_i` of `V(lam)` are those of its root lattice form. -/
theorem kashiwaraF_eq :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) =
      RootForm.kashiwaraF C (labels W lam) :=
  funext fun i => RootForm.kashiwaraF_uqModule_congr C (labels W lam) W.torusDatum
    (RootDatum.rootLattice C) (eval_torus_root W lam hlam)
    (RootForm.rootWeight_root C (labels W lam)) i

/-- Kashiwara's operators `ẽ_i` of `V(lam)` are those of its root lattice form. -/
theorem kashiwaraE_eq :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) =
      RootForm.kashiwaraE C (labels W lam) :=
  funext fun i => RootForm.kashiwaraE_uqModule_congr C (labels W lam) W.torusDatum
    (RootDatum.rootLattice C) (eval_torus_root W lam hlam)
    (RootForm.rootWeight_root C (labels W lam)) i

end IntegrableModule

end QuantumGroup
