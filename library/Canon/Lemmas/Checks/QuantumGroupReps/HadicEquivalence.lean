/-
The category of weight representations of the h-adic quantum group of a reductive group is the
category of representations of Lusztig's integral form over formal power series.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.LusztigToHadic
import Canon.QuantumGroup.HadicWeightRepBraiding

/-!
# The equivalence with `Rep_ħ^fd(G)`

Let `G` be a connected reductive group, given by its root datum, and `B` a form with the values of
its symmetrised Cartan matrix.  The weight representations of the h-adic quantum group, given by
the Drinfeld–Jimbo generators, are the same category as the objects of `Rep_q(G)` over `ℂ⟦ħ⟧` at
`q = exp ħ` that are free of finite rank.

* `Checks.QuantumGroupReps.toFormal G B`: the functor, which keeps the module.
* `Checks.QuantumGroupReps.isEquivalence_toFormal`: it is an equivalence of categories.
-/

open CategoryTheory MonoidalCategory PowerSeries TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace Checks.QuantumGroupReps

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)
  (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))) [IsRootForm G B] [DecidableEq I]

section Hom

variable {G B} {M N : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G)}

/-- A morphism of weight representations is a morphism of `Rep_q(G)`. -/
theorem comp_action (f : M ⟶ N) (a : RestrictedUq G.latticeDatum ℂ⟦X⟧ formalParameter) :
    f.hom ∘ₗ action M a = action N a ∘ₗ f.hom := by
  refine comp_eq_comp_of_isUnit isUnit_qFactorial (fun i => ?_) (fun i => ?_) (fun μ => ?_) a
  · rw [action_E, action_E, f.comm_E]
  · rw [action_F, action_F, f.comm_F]
  · refine ext_weightForm M fun x v hv => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, action_K_apply M μ x v hv, map_smul,
      action_K_apply N μ x _ (f.map_mem_weightSpace hv)]

end Hom

/-- The functor from the weight representations of the h-adic quantum group to `Rep_q(G)`. -/
def toLusztigFunctor : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G) ⥤
    LusztigRep G ℂ⟦X⟧ formalParameter where
  obj M := toLusztig M
  map f := ⟨f.hom, comp_action f, fun _ _ hv => f.map_mem_weightSpace hv⟩

/-- The functor from the weight representations of the h-adic quantum group to the objects of
`Rep_q(G)` that are free of finite rank. -/
def toFormal : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G) ⥤ FormalLusztigRep G :=
  ObjectProperty.lift _ (toLusztigFunctor G B) fun M => ⟨M.instFinite, M.instFree⟩

instance faithful_toFormal : (toFormal G B).Faithful where
  map_injective h := Hom.ext (congrArg (fun k => k.hom.1) h)

instance full_toFormal : (toFormal G B).Full where
  map_surjective {M N} g := by
    let f : M.M →ₗ[ℂ⟦X⟧] N.M := g.hom.1
    refine ⟨⟨f, fun h => ?_, fun i => ?_, fun i => ?_⟩, rfl⟩
    · refine ext_weightForm M fun x v hv => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_weightSpace.mp hv h, map_smul]
      exact (mem_weightSpace.mp (g.hom.2.2 x v hv) h).symm
    · rw [← action_E, ← action_E]
      exact g.hom.2.1 (RestrictedUq.E _ _ _ i 1)
    · rw [← action_F, ← action_F]
      exact g.hom.2.1 (RestrictedUq.F _ _ _ i 1)

instance essSurj_toFormal : (toFormal G B).EssSurj where
  mem_essImage V := by
    refine ⟨ofLusztig V.obj B, ⟨ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv
      (LinearEquiv.refl ℂ⟦X⟧ V.obj.V) (fun a => ?_) (fun x v hv => ?_) fun x v hv => ?_)⟩⟩
    · exact congrArg (fun ρ => ρ a) (action_ofLusztig V.obj B)
    · exact (weightSpace_weightForm V.obj x).le hv
    · exact (weightSpace_weightForm V.obj x).ge hv

/-- **The weight representations of the h-adic quantum group are `Rep_ħ^fd(G)`.** -/
instance isEquivalence_toFormal : (toFormal G B).IsEquivalence where

end Checks.QuantumGroupReps

end
