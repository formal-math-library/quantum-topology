/-
Positive representations of an isomorphic group.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive.Proofs.Component
import Canon.FockGoncharov.HigherTeichmuller.Positive.Proofs.Surface
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Limit
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.Openness
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.PositiveMap

/-!
# Positive representations of an isomorphic group

Positivity is invariant under an isomorphism of the groups.  So complete coordinates on the
positive representations of one model of the group of a closed surface give the component of the
positive representations of the group itself, with respect to any hyperbolic structure.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isClopen_setOf_isPositiveRep`
* `GarsideBaxter.HigherTeichmuller.connectedComponent_isPositiveRep_of_mulEquiv`
-/

open FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

/-- Positivity is invariant under an isomorphism of the groups. -/
theorem isPositiveRep_comp_mulEquiv {Γ Γ' : Type*} [Group Γ] [Group Γ'] {m : ℕ} (e : Γ' ≃* Γ)
    (ρ₀ : Γ →* PSL(2, ℝ)) (ρ : Γ →* RealPGL m) :
    IsPositiveRep (ρ₀.comp e.toMonoidHom) (ρ.comp e.toMonoidHom) ↔ IsPositiveRep ρ₀ ρ := by
  have hG : geodesicEndpoints (ρ₀.comp e.toMonoidHom) = geodesicEndpoints ρ₀ := by
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨γ, hγ, h⟩
      exact ⟨e γ, fun h1 => hγ ((e.map_eq_one_iff).1 h1), h⟩
    · rintro ⟨γ, hγ, h⟩
      refine ⟨e.symm γ, fun h1 => hγ ((e.symm.map_eq_one_iff).1 h1), ?_⟩
      simpa using h
  rw [isPositiveRep_iff, isPositiveRep_iff]
  refine exists_congr fun Ψ => ?_
  rw [IsPositiveMapOf, IsPositiveMapOf, hG]
  refine and_congr_left fun _ => ⟨fun h γ M A hM hA => h (e.symm γ) M A (by simpa using hM)
    (by simpa using hA), fun h γ M A hM hA => h (e γ) M A hM hA⟩

/-- The positive representations of the group of a closed surface are open and closed among all
homomorphisms. -/
theorem isClopen_setOf_isPositiveRep {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x₀ : S) {m : ℕ}
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) :
    IsClopen {f : RepSubspace (fun _ : FundamentalGroup S x₀ →* RealPGL m => True) |
      ∃ ρ, IsPositiveRep ρ₀ ρ ∧ ⇑ρ = f.1} := by
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_fundamentalGroup hS hg x₀ h₀
  exact ⟨isClosed_setOf_isPositiveRep h₀ hC hcov, isOpen_setOf_isPositiveRep h₀ hC hcov⟩

/-- **The component of positive representations of a closed surface**, from complete coordinates
on the positive representations of a model of its group. -/
theorem connectedComponent_isPositiveRep_of_mulEquiv {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x₀ : S) {m : ℕ} {Γ : Type*} [Group Γ]
    (e : FundamentalGroup S x₀ ≃* Γ) {ρ₁ : Γ →* PSL(2, ℝ)} (h₁ : IsDiscreteFaithful ρ₁)
    {E : Type*} [TopologicalSpace E] [ConnectedSpace E] (Φ : E → (Γ →* RealPGL m))
    (hΦ : Continuous fun c => (⇑(Φ c) : Γ → RealPGL m))
    (coord : RepSubspace (IsPositiveRep (m := m) ρ₁) → E) (hcoord : Continuous coord)
    (hinv : ∀ f f' : RepSubspace (IsPositiveRep (m := m) ρ₁),
      (∃ g : RealPGL m, ∀ γ, f'.1 γ = g * f.1 γ * g⁻¹) → coord f' = coord f)
    (hright : ∀ f : RepSubspace (IsPositiveRep (m := m) ρ₁),
      ∃ g : RealPGL m, ∀ γ, f.1 γ = g * Φ (coord f) γ * g⁻¹)
    (hleft : ∀ c (h : IsPositiveRep ρ₁ (Φ c)), coord ⟨Φ c, Φ c, h, rfl⟩ = c)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {P : (FundamentalGroup S x₀ →* RealPGL m) → Prop}
    (hP : ∀ ρ, IsPositiveRep ρ₀ ρ → P ρ)
    (ρ : FundamentalGroup S x₀ →* RealPGL m) (hρ : IsPositiveRep ρ₀ ρ) :
    (∀ σ (h : P σ), conjClass σ h ∈ connectedComponent (conjClass (P := P) ρ (hP ρ hρ)) ↔
        IsPositiveRep ρ₀ σ) ∧
      Nonempty (connectedComponent (conjClass (P := P) ρ (hP ρ hρ)) ≃ₜ E) := by
  have h₁' := isDiscreteFaithful_comp_mulEquiv h₁ e
  have hiff := fun σ : FundamentalGroup S x₀ →* RealPGL m =>
    isPositiveRep_iff_of_isDiscreteFaithful hS hg x₀ h₀ h₁' σ
  let pull : RepSubspace (IsPositiveRep (m := m) (ρ₁.comp e.toMonoidHom)) →
      RepSubspace (IsPositiveRep (m := m) ρ₁) := fun f => ⟨f.1 ∘ e.symm, by
    obtain ⟨σ, hσ, hf⟩ := f.2
    refine ⟨σ.comp e.symm.toMonoidHom, ?_, funext fun γ => by rw [← hf]; rfl⟩
    rw [← isPositiveRep_comp_mulEquiv e]
    convert hσ using 1
    exact MonoidHom.ext fun γ => by simp⟩
  have hpull : Continuous pull := continuous_induced_rng.2 (continuous_pi fun γ =>
    (continuous_apply (e.symm γ)).comp continuous_subtype_val)
  obtain ⟨hmem, hhom⟩ := connectedComponent_isPositiveRep (ρ₁ := ρ₁.comp e.toMonoidHom)
    (isClopen_setOf_isPositiveRep hS hg x₀ h₁') (fun c => (Φ c).comp e.toMonoidHom)
    (continuous_pi fun γ => (continuous_apply (e γ)).comp hΦ) (fun f => coord (pull f))
    (hcoord.comp hpull)
    (fun f f' ⟨a, ha⟩ => hinv (pull f) (pull f') ⟨a, fun γ => ha (e.symm γ)⟩)
    (fun f => (hright (pull f)).imp fun a ha γ => by
      simpa [pull] using ha (e γ))
    (fun c h => by
      refine Eq.trans (congrArg coord (Subtype.ext (funext fun γ => ?_)))
        (hleft c ((isPositiveRep_comp_mulEquiv e ρ₁ (Φ c)).1 h))
      simp [pull])
    (P := P) (fun σ h => hP σ ((hiff σ).2 h)) ρ ((hiff ρ).1 hρ)
  exact ⟨fun σ h => (hmem σ h).trans (hiff σ).symm, hhom⟩

end GarsideBaxter.HigherTeichmuller
