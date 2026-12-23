import Canon.Lemmas.Checks.QuantumGroup.YangianContours
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModuleTensor

/-!
# The action on the deformed Drinfeld tensor product

The integrals of `QuantumGroup.Yangian.IsDrinfeldTensor` are the action of the Yangian on the space
`V ⊗ W` itself, for all finite-dimensional `V` and `W` and every shift at which their poles are
disjoint.

## Main results

* `Checks.YangianTensorAction.existsUnique_action`
-/

open scoped ModuleCat TensorProduct
open QuantumGroup QuantumGroup.Yangian QuantumGroup.GTL

namespace Checks.YangianTensorAction

universe v

variable {I : Type*} [Finite I] {C : CartanDatum I} {ħ s : ℂ}
  {V W : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
  [Module (Yangian C ħ) W] [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]

/-- **The tensor product `V ⊗_s W` exists and is unique.**  When the poles of `V` moved by `s` are
disjoint from those of `W`, exactly one action of the Yangian on the space `V ⊗ W` is the one given
by the integrals: a module is `V ⊗_s W` by `e` exactly when `e` carries this action to its own. -/
theorem existsUnique_action (hħ : ħ ≠ 0)
    (hd : Disjoint ((· + s) '' poleSet C ħ V) (poleSet C ħ W)) :
    ∃! ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W),
      ∀ (U : ModuleCat.{v} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
        IsDrinfeldTensor C ħ s e ↔ ∀ a t, a • e t = e (ρ a t) := by
  have := Fintype.ofFinite I
  obtain ⟨P, K, hV, hP⟩ := exists_isPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _)
  obtain ⟨Q, L, hW, hQ⟩ := exists_isPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _)
  replace hV := hV.mono (fun i => subset_rfl) (le_max_left K L)
  replace hW := hW.mono (fun i => subset_rfl) (le_max_right K L)
  have hs : IsGenericShift P Q s := fun i j p hp hq => by
    rw [← Finset.mem_coe, hP, Set.mem_iUnion] at hp
    rw [← Finset.mem_coe, hQ, Set.mem_iUnion] at hq
    obtain ⟨ε, hp⟩ := hp
    obtain ⟨η, hq⟩ := hq
    exact Set.disjoint_left.1 hd ⟨p, YangianContours.poles_xOp_subset hħ ε i hp, rfl⟩
      (YangianContours.poles_xOp_subset hħ η j hq)
  have key (U : ModuleCat.{v} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) :
      IsDrinfeldTensor C ħ s e ↔ ∀ a t, a • e t = e (tensorAction hħ hV hW hs a t) :=
    (isDrinfeldTensor_iff hħ hV hW hs e).trans (and_iff_right hd)
  refine ⟨tensorAction hħ hV hW hs, key, fun ρ hρ => AlgHom.ext fun a => LinearMap.ext fun t => ?_⟩
  exact (key _ (yangianTwistEquiv ρ)).1 ((hρ _ _).2 fun _ _ => rfl) a t

end Checks.YangianTensorAction
