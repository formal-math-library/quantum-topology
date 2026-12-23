/-
Algebra maps out of the coordinate ring of a connected reductive group.
-/
import Canon.ChainFactorization.ClassicalFunctions
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.CoeffLift

/-!
# Algebra maps out of `O(G)`

* `ChainFactorization.isGroupRep_sub`, `ChainFactorization.isGroupRep_prod`: representations of
  `G` are closed under stable subspaces and products.
* `ChainFactorization.exists_algHom_classicalFunctions`: a natural family of elements of an
  algebra, multiplicative for tensor products, comes from an algebra map out of `O(G)`.
-/

open WithConv CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra
open scoped TensorProduct

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- A stable subspace of a representation of `G` is one. -/
theorem isGroupRep_sub (M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) (hM : isGroupRep G M)
    (W : Submodule ℂ M.V) (hW : M.IsStable W) : isGroupRep G (Hopf.FDRep.sub M W hW) := by
  refine eq_top_iff.2 fun w _ => ?_
  change w ∈ ⨆ x, weightSpace G ℂ (Hopf.FDRep.subRep M W hW) x
  have h : (W : Submodule ℂ M.V) ≤
      (⨆ x, weightSpace G ℂ (Hopf.FDRep.subRep M W hW) x).map W.subtype := by
    refine (le_iSup_inf_weightSpace M.ρ hM W fun μ => hW _).trans (iSup_le fun x z hz => ?_)
    refine ⟨⟨z, hz.1⟩, Submodule.mem_iSup_of_mem x (mem_weightSpace.2 fun μ => Subtype.ext ?_), rfl⟩
    exact mem_weightSpace.1 hz.2 μ
  obtain ⟨z, hz, hzw⟩ := h w.2
  rwa [← Subtype.ext (a1 := z) (a2 := w) hzw]

/-- A product of representations of `G` is one. -/
theorem isGroupRep_prod (M N : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) (hM : isGroupRep G M)
    (hN : isGroupRep G N) : isGroupRep G (coeffProd M N) := by
  refine eq_top_iff.2 fun p _ => ?_
  change p ∈ ⨆ x, weightSpace G ℂ (Hopf.prodRep M.ρ N.ρ) x
  have hv : ∀ v : M.V, ((v, 0) : M.V × N.V) ∈
      ⨆ x, weightSpace G ℂ (Hopf.prodRep M.ρ N.ρ) x := fun v => by
    have h : v ∈ ⨆ x, weightSpace G ℂ M.ρ x := hM.symm ▸ Submodule.mem_top
    induction h using Submodule.iSup_induction' with
    | mem x v hv =>
      refine Submodule.mem_iSup_of_mem x (mem_weightSpace.2 fun μ => ?_)
      simp [Hopf.prodRep_apply, mem_weightSpace.1 hv μ, Prod.smul_mk]
    | zero => exact zero_mem _
    | add v v' _ _ h h' => simpa using add_mem h h'
  have hw : ∀ w : N.V, ((0, w) : M.V × N.V) ∈
      ⨆ x, weightSpace G ℂ (Hopf.prodRep M.ρ N.ρ) x := fun w => by
    have h : w ∈ ⨆ x, weightSpace G ℂ N.ρ x := hN.symm ▸ Submodule.mem_top
    induction h using Submodule.iSup_induction' with
    | mem x w hw =>
      refine Submodule.mem_iSup_of_mem x (mem_weightSpace.2 fun μ => ?_)
      simp [Hopf.prodRep_apply, mem_weightSpace.1 hw μ, Prod.smul_mk]
    | zero => exact zero_mem _
    | add w w' _ _ h h' => simpa using add_mem h h'
  obtain ⟨v, w⟩ := p
  simpa using add_mem (hv v) (hw w)

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- **A natural family, multiplicative for tensor products, comes from an algebra map out of
`O(G)`.** -/
theorem exists_algHom_classicalFunctions
    (e : ∀ M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ), isGroupRep G M →
      M.V →ₗ[ℂ] Module.Dual ℂ M.V →ₗ[ℂ] B)
    (hnat : ∀ M N (hM : isGroupRep G M) (hN : isGroupRep G N) (f : M ⟶ N) (v : M.V)
      (φ : Module.Dual ℂ N.V), e N hN (f.1 v) φ = e M hM v (φ ∘ₗ f.1))
    (hone : e (𝟙_ (Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)))
      ((isGroupRep G).prop_unit) (1 : ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = 1)
    (hmul : ∀ M N (hM : isGroupRep G M) (hN : isGroupRep G N) (v : M.V)
      (φ : Module.Dual ℂ M.V) (w : N.V) (ψ : Module.Dual ℂ N.V),
      e (M ⊗ N) (ObjectProperty.prop_tensor hM hN) (v ⊗ₜ[ℂ] w)
        (TensorProduct.dualDistrib ℂ M.V N.V (φ ⊗ₜ[ℂ] ψ)) = e M hM v φ * e N hN w ψ) :
    ∃ L : ClassicalFunctions G →ₐ[ℂ] B,
      ∀ M (hM : isGroupRep G M) (v : M.V) (φ : Module.Dual ℂ M.V),
        L ⟨toConv (M.coeff v φ), Hopf.FDRep.toConv_coeff_mem_coeffSpan hM v φ⟩ = e M hM v φ :=
  exists_algHom_coeff e (fun M hM W hW => isGroupRep_sub G M hM W hW)
    (isGroupRep_prod G) hnat hone hmul

end ChainFactorization

end
