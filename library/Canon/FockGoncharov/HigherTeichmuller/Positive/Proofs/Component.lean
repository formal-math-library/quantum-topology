/-
The component of the positive representations.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.ConjClass
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Veronese

/-!
# The component of the positive representations

If the positive representations are open and closed among all homomorphisms, and have continuous
complete coordinates in a connected space in which every point is attained by some homomorphism,
then in any space of conjugacy classes that contains them their classes form one component,
homeomorphic to the space of coordinates.

## Main statements

* `GarsideBaxter.HigherTeichmuller.connectedComponent_isPositiveRep`
-/

open FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

/-- **The component of positive representations.** -/
theorem connectedComponent_isPositiveRep {Γ : Type*} [Group Γ] {m : ℕ} {ρ₁ : Γ →* PSL(2, ℝ)}
    {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    (hclopen : IsClopen {f : RepSubspace (fun _ : Γ →* RealPGL m => True) |
      ∃ ρ, IsPositiveRep ρ₁ ρ ∧ ⇑ρ = f.1})
    (Φ : E → (Γ →* RealPGL m)) (hΦ : Continuous fun c => (⇑(Φ c) : Γ → RealPGL m))
    (coord : RepSubspace (IsPositiveRep (m := m) ρ₁) → E) (hcoord : Continuous coord)
    (hinv : ∀ f f' : RepSubspace (IsPositiveRep (m := m) ρ₁),
      (∃ g : RealPGL m, ∀ γ, f'.1 γ = g * f.1 γ * g⁻¹) → coord f' = coord f)
    (hright : ∀ f : RepSubspace (IsPositiveRep (m := m) ρ₁),
      ∃ g : RealPGL m, ∀ γ, f.1 γ = g * Φ (coord f) γ * g⁻¹)
    (hleft : ∀ c (h : IsPositiveRep ρ₁ (Φ c)), coord ⟨Φ c, Φ c, h, rfl⟩ = c)
    {P : (Γ →* RealPGL m) → Prop} (hP : ∀ ρ, IsPositiveRep ρ₁ ρ → P ρ)
    (ρ : Γ →* RealPGL m) (hρ : IsPositiveRep ρ₁ ρ) :
    (∀ σ (h : P σ), conjClass σ h ∈ connectedComponent (conjClass (P := P) ρ (hP ρ hρ)) ↔
        IsPositiveRep ρ₁ σ) ∧
      Nonempty (connectedComponent (conjClass (P := P) ρ (hP ρ hρ)) ≃ₜ E) := by
  have hconj : ∀ (σ τ : Γ →* RealPGL m) (g : RealPGL m), (∀ γ, τ γ = g * σ γ * g⁻¹) →
      IsPositiveRep ρ₁ σ → IsPositiveRep ρ₁ τ := fun σ τ g hg hσ => by
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    exact IsPositiveRep.conj hσ A hg
  have hΦR : ∀ c, IsPositiveRep ρ₁ (Φ c) := by
    obtain ⟨g, hg⟩ := hright ⟨ρ, ρ, hρ, rfl⟩
    refine forall_of_isClopen hclopen Φ hΦ (c₀ := coord ⟨ρ, ρ, hρ, rfl⟩) ?_
    refine hconj ρ _ g⁻¹ (fun γ => ?_) hρ
    rw [show ρ γ = g * Φ (coord ⟨ρ, ρ, hρ, rfl⟩) γ * g⁻¹ from hg γ]
    simp [mul_assoc]
  exact connectedComponent_conjClass hclopen hconj hP Φ hΦ hΦR coord hcoord
    (fun c => hleft c (hΦR c)) hinv hright ρ hρ

end GarsideBaxter.HigherTeichmuller
