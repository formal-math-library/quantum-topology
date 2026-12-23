/-
Isomorphisms of homologies given by relations between cycles.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact

/-!
# Isomorphisms given by relations

An isomorphism of homologies need not be induced by a map of the complexes.  It is enough to have a
linear relation between the cycles, in which boundaries belong to boundaries only, and in which all
classes of both sides take part.

## Main results

* `FloerAnalysis.PolynomialHomology.nonempty_equiv_of_relation`
-/

open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

namespace FloerAnalysis.PolynomialHomology

variable {R : Type*} [CommRing R]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {U δ : Module.End R M} {U' δ' : Module.End R N}

/-- **A relation between the cycles** of two complexes gives an isomorphism of their homologies, if
it is compatible with the actions, if the boundaries of each side are related to boundaries only,
and if all classes of each side have members that are related to cycles of the other side. -/
theorem nonempty_equiv_of_relation (h : Commute U δ) (h' : Commute U' δ') (Γ : Submodule R (M × N))
    (hδ : ∀ p ∈ Γ, δ p.1 = 0) (hδ' : ∀ p ∈ Γ, δ' p.2 = 0)
    (hΓ : ∀ p ∈ Γ, p.1 ∈ LinearMap.range δ ↔ p.2 ∈ LinearMap.range δ')
    (hU : ∀ p ∈ Γ, (U p.1, U' p.2) ∈ Γ)
    (h₁ : ∀ v, δ v = 0 → ∃ p ∈ Γ, p.1 - v ∈ LinearMap.range δ)
    (h₂ : ∀ w, δ' w = 0 → ∃ p ∈ Γ, p.2 - w ∈ LinearMap.range δ') :
    Nonempty (polynomialHomology U δ ≃ₗ[R[X]] polynomialHomology U' δ') := by
  let V : Module.End R Γ := (U.prodMap U').restrict hU
  have h0 : Commute V 0 := Commute.zero_right V
  obtain ⟨Φ, hΦ⟩ := exists_map h0 h (LinearMap.fst R M N ∘ₗ Γ.subtype) (fun p _ => hδ p p.2)
    (fun p => by simp) (fun p _ => ⟨0, (map_zero _).trans (sub_self _).symm⟩)
  obtain ⟨Ψ, hΨ⟩ := exists_map h0 h' (LinearMap.snd R M N ∘ₗ Γ.subtype) (fun p _ => hδ' p p.2)
    (fun p => by simp) (fun p _ => ⟨0, (map_zero _).trans (sub_self _).symm⟩)
  have hΦ' : Function.Surjective Φ := fun c => by
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h c
    obtain ⟨p, hp, hpv⟩ := h₁ v hv
    exact ⟨cycleClass h0 ⟨p, hp⟩ rfl, (hΦ _ rfl).trans (cycleClass_eq h hpv)⟩
  have hΨ' : Function.Surjective Ψ := fun c => by
    obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq h' c
    obtain ⟨p, hp, hpw⟩ := h₂ w hw
    exact ⟨cycleClass h0 ⟨p, hp⟩ rfl, (hΨ _ rfl).trans (cycleClass_eq h' hpw)⟩
  have hker : LinearMap.ker Φ = LinearMap.ker Ψ := by
    ext c
    obtain ⟨p, hp, rfl⟩ := exists_cycleClass_eq h0 c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hΦ, hΨ]
    exact (cycleClass_eq_zero h).trans ((hΓ p p.2).trans (cycleClass_eq_zero h').symm)
  have e := Φ.quotKerEquivOfSurjective hΦ'
  rw [hker] at e
  exact ⟨e.symm.trans (Ψ.quotKerEquivOfSurjective hΨ')⟩

end FloerAnalysis.PolynomialHomology
