/-
Unitaries that read the vacuum sector of a net as a standard space, and the elements that move them.
-/
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.IdentityCells

/-!
# Turned vacuum sectors

Quasi-identities read the vacuum sector of a net as the standard space over which sectors are fused
and move the fused sector by unitary elements of the net. The gap units chosen for the identity cells
are such readings, and the elements that move the chosen twists are unitary.

## Main results

* `AdditionalLemmas.ConformalNets.isTurnedVacuum_of_turn`: the quarter turn followed by a canonical
  unitary reads the vacuum sector.
* `AdditionalLemmas.ConformalNets.mem_unitary_of_map_mem`: elements whose images are unitary are.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets
open Supplements.ConformalNets

noncomputable section

namespace AdditionalLemmas.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- An element that an injective map of algebras carries to a unitary is unitary. -/
theorem mem_unitary_of_map_mem {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (h : IsOrientedHom p φ) (hφ : Function.Injective φ)
    {m : M.Elements} (hm : φ m ∈ unitary N.Elements) : m ∈ unitary M.Elements := by
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 hm
  rw [← h.map_star] at h₁ h₂
  by_cases hp : p
  · rw [← h.map_mul hp, ← h.map_one] at h₁ h₂
    exact Unitary.mem_iff.2 ⟨hφ h₁, hφ h₂⟩
  · rw [← h.map_mul_rev hp, ← h.map_one] at h₁ h₂
    exact Unitary.mem_iff.2 ⟨hφ h₂, hφ h₁⟩

/-- **The quarter turn followed by a canonical unitary** reads the vacuum sector of a net as the
standard space over which sectors are fused. -/
theorem isTurnedVacuum_of_turn {O : FieldTheoryResults.ConformalNets.Operations} {A : FiniteNet}
    {U : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
    (h : ∃ (T : (O.middle A).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity A)).space)
      (τ : NormalStarAlgHom ((Defect.identity A).net.alg standard).alg
        ((Defect.identity A).net.alg standard).alg)
      (G : (O.standard (Defect.identity A)).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity A)).space),
      IsQuarterRotation (O.middle A) (O.standard (Defect.identity A)) T ∧
        Function.Bijective τ.toStarAlgHom ∧ IsCanonicalUnitary (O.standard (Defect.identity A))
          (O.standard (Defect.identity A)) τ G ∧
            ∀ v, (O.vacuumIso (Defect.identity A)).symm (U v) = G (T v)) :
    IsTurnedVacuum O U := by
  obtain ⟨T, τ, G, hT, hτ, hG, hU⟩ := h
  let w := O.vacuumIso (Defect.identity A)
  let t : (O.vacuum (Defect.identity A)).sector.space →L[ℂ]
    (O.vacuum (Defect.identity A)).sector.space := (w.symm.trans G).trans w
  have ht : ∀ v, t (w v) = w (G v) := fun v => congrArg (fun z => w (G z)) (w.symm_apply_apply v)
  exact ⟨T, τ, t, hT,
    ⟨hτ, O.isBimoduleUnitary_vacuumIso _, O.isBimoduleUnitary_vacuumIso _, G, hG, ht⟩,
    fun v => (w.apply_symm_apply (U v)).symm.trans ((congrArg w (hU v)).trans (ht _).symm)⟩

end AdditionalLemmas.ConformalNets

end
