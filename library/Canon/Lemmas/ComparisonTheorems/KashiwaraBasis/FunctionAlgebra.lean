/-
Kashiwara's quantized coordinate ring of `SL₂` and the quantum function algebra of type `A₁`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.TypeOne
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumGroup.FunctionAlgebra
import Canon.QuantumGroup.OqSL2.KashiwaraRing

/-!
# Kashiwara's coordinate ring as a quantum function algebra

The quantum group `QuantumGroup.Uq` of type `A₁` at the parameter `v⁻¹`, with the coproduct
`Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, is the quantum group of `sl₂` at the parameter `v`
with Kashiwara's coproduct, by the isomorphism with `e ↦ E`, `f ↦ F` and `t ↦ K⁻¹`. So Kashiwara's
quantized coordinate ring is the quantum function algebra `QuantumGroup.functionAlgebra` of type
`A₁` at the parameter `v⁻¹`.
-/

noncomputable section

open CategoryTheory QuantumGroup QuantumSlTwo WithConv

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

section Conv

variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Bialgebra k A] [Bialgebra k B]

/-- An isomorphism of bialgebras `A ≃ B` gives an isomorphism from the convolution algebra of the
linear forms on `B` to the one of the linear forms on `A`. -/
def convCongr (θ : A ≃ₐc[k] B) : WithConv (B →ₗ[k] k) ≃ₐ[k] WithConv (A →ₗ[k] k) :=
  AlgEquiv.ofLinearEquiv
    ((WithConv.linearEquiv k (B →ₗ[k] k)).trans
      ((LinearEquiv.dualMap (θ : A ≃ₗ[k] B)).trans (WithConv.linearEquiv k (A →ₗ[k] k)).symm))
    (WithConv.ext (LinearMap.ext fun x => congrArg (algebraMap k k)
      (CoalgHomClass.counit_comp_apply θ x)))
    (fun f g => WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib f g (θ : A →ₗc[k] B)))

end Conv

/-- The representation of `U` on the space of a representation of the quantum group of type `A₁` at
`v⁻¹`, through `algEquivUq`. -/
def pullback (M : Hopf.FDRep (RatFunc ℚ) UqInv) : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo where
  V := M.V
  ρ := M.ρ.comp algEquivUq.toAlgHom

/-- A representation of the quantum group of type `A₁` at `v⁻¹` is of type 1 if and only if it is
integrable as a representation of `U`. -/
theorem isIntegrable_pullback_iff (M : Hopf.FDRep (RatFunc ℚ) UqInv) :
    integrableReps (pullback M) ↔
      functionAlgebra.isTypeOne (CartanDatum.typeA 1) (genericParameter ℚ)⁻¹ M := by
  refine isIntegrable_iff.trans ?_
  rw [← iSup_eigenspace_eq_span]
  exact iSup_eigenspace_eq_top_iff (ρ := M.ρ)

/-- The Cartan datum of type `A₁` is of finite type. -/
theorem fact_isFiniteType_typeA_one : Fact (CartanDatum.typeA 1).IsFiniteType :=
  ⟨CartanDatum.isFiniteType_typeA 1⟩

/-- The inverse of the indeterminate of `ℚ(v)` is not a root of unity. -/
theorem fact_genericParameter_inv_pow_ne_one :
    Fact (∀ n : ℕ, n ≠ 0 → (genericParameter ℚ)⁻¹ ^ n ≠ 1) :=
  ⟨fun n hn h => genericParameter_pow_ne_one n hn (by rwa [inv_pow, inv_eq_one] at h)⟩

attribute [local instance] fact_isFiniteType_typeA_one fact_genericParameter_inv_pow_ne_one

/-- The linear forms in the quantum function algebra of type `A₁` at `v⁻¹`, read as linear forms on
`U`, are the ones in Kashiwara's coordinate ring. -/
theorem map_subalgebra :
    (functionAlgebra.subalgebra (CartanDatum.typeA 1) (genericParameter ℚ)⁻¹).map
      (convCongr bialgEquivUq).toAlgHom = coordinateSubalgebra := by
  refine Subalgebra.toSubmodule_injective ?_
  refine (Submodule.map_span (convCongr bialgEquivUq).toLinearMap _).trans
    (congrArg (Submodule.span (RatFunc ℚ)) (Set.ext fun f => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨M, hM, w, ξ, rfl⟩, rfl⟩
    exact ⟨pullback M, (isIntegrable_pullback_iff M).2 hM, w, ξ, rfl⟩
  · rintro ⟨M, hM, w, ξ, rfl⟩
    let N : Hopf.FDRep (RatFunc ℚ) UqInv := { V := M.V, ρ := M.ρ.comp algEquivUq.symm.toAlgHom }
    have hρ : N.ρ.comp algEquivUq.toAlgHom = M.ρ :=
      AlgHom.ext fun x => congrArg M.ρ (algEquivUq.symm_apply_apply x)
    have hN : pullback N = M :=
      congrArg (fun ρ => ({ V := M.V, ρ := ρ } : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo)) hρ
    exact ⟨_, ⟨N, (isIntegrable_pullback_iff N).1 (hN ▸ hM), w, ξ, rfl⟩,
      WithConv.ext (LinearMap.ext fun x =>
        congrArg (fun ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) M.V => ξ (ρ x w)) hρ)⟩

/-- Kashiwara's quantized coordinate ring is the quantum function algebra of type `A₁` at the
parameter `v⁻¹`: there is an isomorphism `θ` of the quantum groups with `e ↦ E`, `f ↦ F` and
`t ↦ K⁻¹`, and `φ ↦ φ ∘ θ` is an isomorphism of the algebras of linear forms. -/
theorem exists_algEquiv_functionAlgebra :
    ∃ (θ : QuantumSlTwo (genericParameter ℚ) ≃ₐ[RatFunc ℚ] UqInv)
      (Θ : functionAlgebra (CartanDatum.typeA 1) (genericParameter ℚ)⁻¹ ≃ₐ[RatFunc ℚ]
        kashiwaraRing),
      θ (E (genericParameter ℚ)) = Uq.E _ _ _ 0 ∧ θ (F (genericParameter ℚ)) = Uq.F _ _ _ 0 ∧
        θ (K (genericParameter ℚ)) = Uq.K _ _ _ (-Finsupp.single 0 1) ∧
        ∀ φ x, Θ φ x = φ.1 (θ x) :=
  ⟨equivUqInv (genericParameter ℚ),
    ((convCongr bialgEquivUq).subalgebraMap _).trans (Subalgebra.equivOfEq _ _ map_subalgebra),
    lift_E .., lift_F .., lift_K .., fun _ _ => rfl⟩

end ComparisonTheorems.KashiwaraBasis
