/-
The integrable highest weight modules as integrable modules over the quantum group.
-/
import Canon.Lemmas.QuantumGroup.TypeOne
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.QuantumGroup.IntegrableRep

/-!
# `V(λ)` is an integrable module over the quantum group

The module `V(λ) = QuantumGroup.IntegrableModule.RootForm C n` over the quantum group of the root lattice
datum is integrable: it is the sum of its weight spaces at the integral weights, and the
generators `E_i` and `F_i` act on it locally nilpotently.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.isTypeOne`: `V(λ)` is the sum of its weight spaces at the
  integral weights.
* `QuantumGroup.IntegrableModule.RootForm.exists_E_pow_smul_eq_zero`,
  `QuantumGroup.IntegrableModule.RootForm.exists_F_pow_smul_eq_zero`: the generators `E_i` and `F_i` act
  locally nilpotently on `V(λ)`.
* `QuantumGroup.IntegrableModule.RootForm.kashiwaraF_prod`, `QuantumGroup.IntegrableModule.RootForm.kashiwaraE_prod`:
  on a product `V(λ) × V(μ)`, an integrable module that is not a highest weight module,
  Kashiwara's operators act on each factor.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The weight `λ - ν` of the torus of the root lattice datum is integral: its value at the
simple root `α_i` is a multiple of `d_i`. -/
theorem dvd_rootWeight_sub_root (ν : I →₀ ℕ) (i : I) :
    (C.d i : ℤ) ∣ (rootWeight C n - ν.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j)
      ((RootDatum.rootLattice C).root i) := by
  rw [AddMonoidHom.sub_apply, rootWeight_root]
  refine dvd_sub (dvd_mul_right _ _) ?_
  rw [Finsupp.sum, AddMonoidHom.finsetSum_apply]
  refine Finset.dvd_sum fun j _ => ?_
  rw [AddMonoidHom.smul_apply, LatticeDatum.pairing_root, smul_eq_mul]
  exact Dvd.dvd.mul_left (dvd_mul_right _ _) _

/-- **`V(λ)` is a weight module of type one**: it is the sum of its weight spaces, for the torus
of the root lattice datum, at the integral weights. -/
theorem isTypeOne :
    IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
      (IntegrableModule.RootForm C n) := by
  refine (isTypeOne_iff_iSup _ _ _).2 ?_
  rw [eq_top_iff, ← iSup_weightSpace C n]
  exact iSup_le fun ν => le_trans
    (weightSpace_le_uq_weightSpace C n (RootDatum.rootLattice C) (rootWeight_root C n) ν)
    (le_iSup₂_of_le
      (rootWeight C n - ν.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j)
      (dvd_rootWeight_sub_root C n ν) le_rfl)

/-- The generator `E_i` of the quantum group acts locally nilpotently on `V(λ)`. -/
theorem exists_E_pow_smul_eq_zero (i : I) (x : IntegrableModule.RootForm C n) :
    ∃ N : ℕ, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) i ^ N • x = 0 := by
  obtain ⟨N, hN⟩ := exists_opE_pow_eq_zero C n i x
  refine ⟨N, ?_⟩
  rwa [← toEnd_E, Uq.toEnd_pow_apply] at hN

/-- The generator `F_i` of the quantum group acts locally nilpotently on `V(λ)`. -/
theorem exists_F_pow_smul_eq_zero (i : I) (x : IntegrableModule.RootForm C n) :
    ∃ N : ℕ, Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) i ^ N • x = 0 := by
  obtain ⟨N, hN⟩ := exists_opF_pow_eq_zero C n i x
  refine ⟨N, ?_⟩
  rwa [← toEnd_F, Uq.toEnd_pow_apply] at hN

/-! ### The product of two integrable highest weight modules -/

/-- The product `V(λ) × V(μ)` of two integrable highest weight modules is the sum of its weight
spaces at the integral weights. -/
theorem isTypeOne_prod (m : I → ℕ) :
    IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
      (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) :=
  (isTypeOne C n).prod (isTypeOne C m)

/-- On the product `V(λ) × V(μ)` of two integrable highest weight modules Kashiwara's operator
`f̃_i` acts on each factor. -/
theorem kashiwaraF_prod (m : I → ℕ) (i : I) (x : IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i x =
      (kashiwaraF C n i x.1, kashiwaraF C m i x.2) :=
  Uq.kashiwaraF_prod i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) (isTypeOne C n)
    (exists_E_pow_smul_eq_zero C n i) (exists_F_pow_smul_eq_zero C n i) (isTypeOne C m)
    (exists_E_pow_smul_eq_zero C m i) (exists_F_pow_smul_eq_zero C m i) x

/-- On the product `V(λ) × V(μ)` of two integrable highest weight modules Kashiwara's operator
`ẽ_i` acts on each factor. -/
theorem kashiwaraE_prod (m : I → ℕ) (i : I) (x : IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i x =
      (kashiwaraE C n i x.1, kashiwaraE C m i x.2) :=
  Uq.kashiwaraE_prod i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) (isTypeOne C n)
    (exists_E_pow_smul_eq_zero C n i) (exists_F_pow_smul_eq_zero C n i) (isTypeOne C m)
    (exists_E_pow_smul_eq_zero C m i) (exists_F_pow_smul_eq_zero C m i) x

end IntegrableModule.RootForm

end QuantumGroup
