/-
The bordism with p₁-structure beneath a spin bordism with p₁-structure.
-/
import Canon.Bordism.SpinP1Bordism

/-!
# Forgetting the spin structure

A surface or a bordism with a spin structure and a p₁-structure has one with p₁-structure beneath
it, and gluing and equivalence of the former are those of the latter together with those of the spin
bordisms.
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace BordismB

/-- The surface with p₁-structure, the spin structure forgotten. -/
abbrev SpinP1Surface.toP1Surface (S : SpinP1Surface) : P1Surface :=
  ⟨S.manifold, S.p1Structure⟩

namespace SpinP1Bordism

variable {S S' S'' T : SpinP1Surface}

/-- The bordism with p₁-structure, the spin structure forgotten. -/
abbrev toP1Cobordism (W : SpinP1Bordism S T) : P1Cobordism S.toP1Surface T.toP1Surface :=
  ⟨W.bordism, W.p1Structure, W.p1_inCollar, W.p1_outCollar⟩

/-- A gluing is one of spin bordisms and one of bordisms with p₁-structure. -/
theorem isGluing_iff {W₁ : SpinP1Bordism S S'} {W₂ : SpinP1Bordism S' S''}
    {X : SpinP1Bordism S S''} {j₁ : W₁.bordism.carrier → X.bordism.carrier}
    {j₂ : W₂.bordism.carrier → X.bordism.carrier} :
    W₁.IsGluing W₂ X j₁ j₂ ↔ W₁.toP1Cobordism.IsGluing W₂.toP1Cobordism X.toP1Cobordism j₁ j₂ ∧
      W₁.toSpinBordism.IsGluing W₂.toSpinBordism X.toSpinBordism j₁ j₂ := by
  constructor
  · rintro ⟨h, β, hβ, h₁, h₂⟩
    exact ⟨⟨h.1, β, hβ, fun w u => (h₁ w u).symm, fun w u => (h₂ w u).symm⟩, h⟩
  · rintro ⟨⟨-, β, hβ, h₁, h₂⟩, h⟩
    exact ⟨h, β, hβ, fun w u => (h₁ w u).symm, fun w u => (h₂ w u).symm⟩

/-- Spin bordisms with p₁-structure that represent the same morphism do so without their spin
structures. -/
theorem Equiv.toP1Cobordism {W W' : SpinP1Bordism S T} (h : W.Equiv W') :
    W.toP1Cobordism.Equiv W'.toP1Cobordism := by
  obtain ⟨ψ, hψ, hin, hout, -, β, hβ, h⟩ := h
  exact ⟨ψ, hψ, hin, hout, β, h, hβ⟩

end SpinP1Bordism

end BordismB
