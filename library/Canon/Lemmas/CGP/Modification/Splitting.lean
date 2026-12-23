/-
A projective weight module of one degree splits through a typical module.
-/
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.QuantumGroup.UnrolledBraiding

/-!
# Splitting a projective colour through a typical module

* `QuantumGroup.UnrolledSl2.WeightModuleB.exists_splitting_typicalModule`: a projective weight
  module `P` homogeneous of degree `d` is a retract of `V_α ⊗ W`, for every `α`, with `W`
  homogeneous of degree `d - (α + r - 1)`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-- A projective weight module `P`, homogeneous of degree `d`, splits through `V_α`: there are a
module `W`, homogeneous of degree `d - (α + r - 1)`, and morphisms `f : P → V_α ⊗ W` and
`g : V_α ⊗ W → P` with `g ∘ f = Id_P`.  One may take `W = V_α^* ⊗ P`. -/
theorem exists_splitting_typicalModule (α : ℂ) {P : WeightModuleB r} (hP : Projective P)
    {d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hd : hasDegree r d P) :
    ∃ (W : WeightModuleB r) (f : P ⟶ typicalModule r α ⊗ W) (g : typicalModule r α ⊗ W ⟶ P),
      f ≫ g = 𝟙 P ∧
        hasDegree r (d - ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W := by
  set V := typicalModule r α
  let e : ((Vᘁ : WeightModuleB r) ⊗ V) ⊗ P ⟶ P :=
    ε_ V (Vᘁ : WeightModuleB r) ▷ P ≫ (λ_ P).hom
  have hsurj : Function.Surjective e.hom.1 := by
    intro p
    have hr := NeZero.pos r
    refine ⟨((LinearMap.proj ⟨0, hr⟩ : Module.Dual ℂ (Fin r → ℂ)) ⊗ₜ[ℂ]
      (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) ⊗ₜ[ℂ] p, ?_⟩
    have h1 : e.hom.1 (((LinearMap.proj ⟨0, hr⟩ : Module.Dual ℂ (Fin r → ℂ)) ⊗ₜ[ℂ]
          (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) ⊗ₜ[ℂ] p) =
        ((LinearMap.proj ⟨0, hr⟩ : Module.Dual ℂ (Fin r → ℂ))
          (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) • p := rfl
    rw [h1, LinearMap.proj_apply, Pi.single_eq_same, one_smul]
  have := epi_of_surjective e hsurj
  let g : V ⊗ ((Vᘁ : WeightModuleB r) ⊗ P) ⟶ P :=
    (α_ V (Vᘁ : WeightModuleB r) P).inv ≫ (β_ V (Vᘁ : WeightModuleB r)).hom ▷ P ≫ e
  have : Epi g := epi_comp _ _
  have : Projective P := hP
  refine ⟨(Vᘁ : WeightModuleB r) ⊗ P, Projective.factorThru (𝟙 P) g, g,
    Projective.factorThru_comp _ _, ?_⟩
  have h := hasDegree_tensor (hasDegree_dual ((hasDegree_typicalModule_iff r α _).2 rfl)) hd
  rwa [sub_eq_neg_add]

end WeightModuleB

end UnrolledSl2

end QuantumGroup
