/-
The exponent of the highest weight in the Verma modules of the quantum group `U_q(𝔤)`.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The exponent of the highest weight

Etingof, Gelaki, Nikshych and Ostrik (page 121) print the relation `K_i v = q ^ (λ, α_i^∨) v` for
the generator of the Verma module of `λ`.  With the relations of their Definition 5.7.1, where
`K_i E_j = q_i ^ (a_ij) E_j K_i` and `q_i = q ^ d_i`, the base has to be `q_i`, as it is in
`QuantumGroup.VermaModuleB` at the weight `CartanDatum.weight`.  This file proves it: on a module
of finite dimension the eigenvalue of `K_i` at a highest weight vector is `q_i ^ m` with `m ≥ 0`,
so in type `B₂` the printed exponents give no module of finite dimension for `λ = ρ`.

## Main results

* `Checks.QuantumVerma.exists_eq_mul`: the highest weights of the modules of finite dimension.
* `Checks.QuantumVerma.finite_simpleModule_typeB2`: the simple modules of the highest weight `ρ`
  for the two readings of the exponent, one of finite dimension and one not.
-/

namespace Checks.QuantumVerma

open QuantumGroup

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- On a module of finite dimension, for a Cartan datum of finite type and `q` not a root of unity,
the element `K_i` multiplies a highest weight vector by `q_i ^ m = q ^ (d i * m)` for a natural
number `m`. -/
theorem exists_eq_mul (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V] [FiniteDimensional k V]
    {wt : (I →₀ ℤ) →+ ℤ} {v : V}
    (hv : IsHighestWeightVector q (RootDatum.rootLattice C) V wt v) (i : I) :
    ∃ m : ℕ, wt (Finsupp.single i 1) = C.d i * m := by
  classical
  obtain ⟨w, hw, hw0, -, c, m, hK, hsq⟩ := Words.exists_primitive hC hq
    (Uq.isPreRep_rep q (RootDatum.rootLattice C) V) (W := Submodule.span k {v})
    (by simpa using hv.1)
    (fun i w hw => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, Uq.rep_apply, hv.2.2 i, smul_zero]
      exact Submodule.zero_mem _)
    (fun i w hw => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, Uq.rep_apply, hv.2.1]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine ⟨m i, ?_⟩
  have h1 := hK i
  rw [map_smul, Uq.rep_apply, hv.2.1, smul_comm] at h1
  have h2 := hsq i
  rw [← smul_left_injective k hw0 h1, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul] at h2
  have h3 := zpow_injective_of_not_root hq (Units.ext h2)
  rw [LatticeDatum.rootLattice_root] at h3
  push_cast at h3
  linarith

/-- In type `B₂`, for `q` not a root of unity, the simple highest weight module on whose generator
both `K_i` act by `q_i`, which is the module `L(ρ)`, has finite dimension, and the one on whose
generator both act by `q` itself has not. -/
theorem finite_simpleModule_typeB2 (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Module.Finite k (SimpleModule q (RootDatum.rootLattice CartanDatum.typeB2)
        (CartanDatum.typeB2.weight 1)) ∧
      ∀ wt : (Fin 2 →₀ ℤ) →+ ℤ, (∀ i, wt (Finsupp.single i 1) = 1) →
        ¬ Module.Finite k (SimpleModule q (RootDatum.rootLattice CartanDatum.typeB2) wt) := by
  have hC := CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
  refine ⟨finiteDimensional_simpleModule hC hq fun _ => zero_le_one, fun wt h hfin => ?_⟩
  obtain ⟨m, hm⟩ := exists_eq_mul hC hq (isHighestWeightVector_simpleVac (q := q)
    (R := RootDatum.rootLattice CartanDatum.typeB2) (wt := wt)) 1
  rw [h 1, show CartanDatum.typeB2.d 1 = 2 by decide] at hm
  omega

end Checks.QuantumVerma
