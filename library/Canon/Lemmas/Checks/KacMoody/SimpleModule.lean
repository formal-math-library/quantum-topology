/-
The integrable highest weight module is the simple module of its highest weight.
-/
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice

/-!
# The module `V(λ)` as the simple module of highest weight `λ`

Kashiwara and Saito introduce `V(λ)` in words, as the simple module of highest weight `λ`, and
`u_λ` as its highest weight vector.  `QuantumGroup.IntegrableModule` is a quotient of the negative
part instead, and `QuantumGroup.IntegrableModule.vector` is the class of `1`.  The words determine
the pair up to a unique isomorphism, and the quotient with the class of `1` is such a pair.

## Main results

* `Checks.SimpleModule.isSimpleModule_and_isHighestWeightVector_iff`: a module is simple with the
  highest weight vector `v` of weight `λ` exactly when one and only one isomorphism from `V(λ)`
  takes `u_λ` to `v`.
-/

open QuantumGroup

namespace Checks.SimpleModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {lam : P} (hlam : W.IsDominant lam) {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum) V]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum) V]

/-- A module `V` over the quantum group is simple and has `v` as a highest weight vector of weight
`λ` exactly when there is one and only one isomorphism from `V(λ)` to `V` that takes `u_λ` to
`v`. -/
theorem isSimpleModule_and_isHighestWeightVector_iff (v : V) :
    IsSimpleModule (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          W.torusDatum) V ∧
        IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum V
          (AddMonoidHom.eval lam) v ↔
      ∃! e : IntegrableModule W lam hlam ≃ₗ[Uq (RatFunc ℚ)
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum] V,
        e (IntegrableModule.vector W lam hlam) = v := by
  have hvec : IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum (IntegrableModule W lam hlam) (AddMonoidHom.eval lam)
      (IntegrableModule.vector W lam hlam) :=
    IntegrableModule.isHighestWeightVector_vector C (IntegrableModule.labels W lam) W.torusDatum
      (IntegrableModule.eval_torus_root W lam hlam)
  have hspan : Submodule.span (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum) {IntegrableModule.vector W lam hlam} = ⊤ :=
    IntegrableModule.span_uq_vector C (IntegrableModule.labels W lam) W.torusDatum
      (IntegrableModule.eval_torus_root W lam hlam)
  constructor
  · rintro ⟨hV, hv⟩
    have := W.free
    obtain ⟨e⟩ := IntegrableModule.nonempty_equiv_of_isHighestWeightVector_torus W lam hlam hv
    obtain ⟨a, ha⟩ : ∃ a : RatFunc ℚ, e.symm v = a • IntegrableModule.vector W lam hlam :=
      ⟨_, IntegrableModule.eq_smul_vector_of_uqModule_E_smul_eq_zero C
        (IntegrableModule.labels W lam) W.torusDatum (IntegrableModule.eval_torus_root W lam hlam)
        (e.symm v) fun i => (e.symm.map_smul _ _).symm.trans
          ((congrArg e.symm (hv.2.2 i)).trans (map_zero e.symm))⟩
    have h0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact hv.1 (e.symm.map_eq_zero_iff.1 ha)
    refine ⟨(DistribMulAction.toLinearEquiv (Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum)
      (IntegrableModule W lam hlam) (Units.mk0 a h0)).trans e, ?_, fun e' he' => ?_⟩
    · exact (congrArg e ha.symm).trans (e.apply_symm_apply v)
    · refine LinearEquiv.toLinearMap_injective (LinearMap.ext_on hspan ?_)
      rintro _ rfl
      exact he'.trans ((congrArg e ha.symm).trans (e.apply_symm_apply v)).symm
  · rintro ⟨e, rfl, -⟩
    have : IsSimpleModule (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        W.torusDatum) (IntegrableModule W lam hlam) :=
      IntegrableModule.RootForm.isSimpleModule_uqModule C (IntegrableModule.labels W lam)
        W.torusDatum (IntegrableModule.eval_torus_root W lam hlam)
    refine ⟨IsSimpleModule.congr e.symm, e.map_ne_zero_iff.2 hvec.1, fun h => ?_, fun i => ?_⟩
    · rw [← e.map_smul, hvec.2.1 h]
      exact e.toLinearMap.map_smul_of_tower _ _
    · rw [← e.map_smul, hvec.2.2 i, map_zero]

end Checks.SimpleModule
