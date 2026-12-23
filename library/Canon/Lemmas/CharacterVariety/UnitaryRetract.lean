/-
Density of the unitary representations of a group passes to its retracts.
-/
import Canon.Lemmas.CharacterVariety.UnitaryDensity

/-!
# Unitary density and retracts

`CharacterVariety.unitaryRestriction Γ` restricts the complex functions on the representations
of a group `Γ` in `SL₂(ℂ)` to the representations with values in `SU(2)`.  When it is injective
on the trace-function algebra of a group `Γ'`, it is injective on that of every retract `Γ` of
`Γ'`: a trace function of `Γ` pulls back along the inclusion `i : Γ →* Γ'` to a trace function
of `Γ'`, and every representation of `Γ` is the restriction of one of `Γ'`, namely of its
composite with the retraction.

* `CharacterVariety.comp_mem_traceAlgebra`: the pull-back of a trace function along a
  homomorphism of groups is a trace function.
* `CharacterVariety.injOn_unitaryRestriction_traceAlgebra_of_retract`.
-/

open Matrix

namespace CharacterVariety

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- The pull-back along a homomorphism of groups `e : Γ' →* Γ` of an element of the
trace-function algebra of `Γ'` is an element of the trace-function algebra of `Γ`. -/
theorem comp_mem_traceAlgebra (e : Γ' →* Γ)
    {f : (Γ' →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ') :
    (fun ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ => f (ρ.comp e)) ∈
      traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨γ, rfl⟩ := hf
    exact Algebra.subset_adjoin ⟨e γ, rfl⟩
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add f₁ f₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul f₁ f₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂

/-- Density of the unitary representations passes to retracts. -/
theorem injOn_unitaryRestriction_traceAlgebra_of_retract {Γ Γ' : Type*} [Group Γ] [Group Γ']
    (i : Γ →* Γ') (r : Γ' →* Γ) (hri : ∀ a, r (i a) = a)
    (h : Set.InjOn (unitaryRestriction Γ')
      (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ')) :
    Set.InjOn (unitaryRestriction Γ)
      (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ) := by
  intro f hf g hg hfg
  have key := h (comp_mem_traceAlgebra i hf) (comp_mem_traceAlgebra i hg) (by
    funext ρ
    simpa only [unitaryRestriction_apply, MonoidHom.comp_assoc] using congrFun hfg (ρ.comp i))
  funext ρ
  have hρ : (ρ.comp r).comp i = ρ := MonoidHom.ext fun a => by simp [hri]
  simpa only [hρ] using congrFun key (ρ.comp r)

end CharacterVariety
