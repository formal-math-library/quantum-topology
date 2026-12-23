/-
Functors that commute with composition, on scalars.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Scalars

If functors of categories of 1-morphisms commute with composition, and the endomorphisms of the
image of the identity of the base are scalars, they multiply scalars by one function.

* `FusionFieldTheory.Handles.exists_map_smul_eq`: **scalars.**
-/

open CategoryTheory Bicategory

universe w v u w' v' u' w₀

namespace FusionFieldTheory.Handles

variable {k : Type w₀} [Field k] {T : Type u} [Bicategory.{w, v} T] {T' : Type u'}
  [Bicategory.{w', v'} T'] {q o : T} {q₂ o₂ : T'} [∀ a b : T, Preadditive (a ⟶ b)]
  [∀ a b : T, Linear k (a ⟶ b)] [∀ a b : T', Preadditive (a ⟶ b)]
  [∀ a b : T', Linear k (a ⟶ b)]
  (Nb : (q ⟶ o) ⥤ (q₂ ⟶ o₂)) (No : (o ⟶ o) ⥤ (o₂ ⟶ o₂))
  (ι₂ : ∀ (b : q ⟶ o) (u : o ⟶ o), Nb.obj b ≫ No.obj u ≅ Nb.obj (b ≫ u))

/-- Scalars are multiplied by one function. -/
theorem exists_map_smul_eq [∀ b : q ⟶ o, (precomp o b).Linear k]
    [∀ b : q₂ ⟶ o₂, (precomp o₂ b).Linear k]
    (hι : ∀ (b : q ⟶ o) {u u' : o ⟶ o} (φ : u ⟶ u'),
      Nb.obj b ◁ No.map φ ≫ (ι₂ b u').hom = (ι₂ b u).hom ≫ Nb.map (b ◁ φ))
    (hscalar : ∀ φ : No.obj (𝟙 o) ⟶ No.obj (𝟙 o), ∃ a : k, φ = a • 𝟙 _) :
    ∃ σ : k → k, ∀ {b b' : q ⟶ o} (c : k) (γ : b ⟶ b'),
      Nb.map (c • γ) = σ c • Nb.map γ := by
  choose σ hσ using fun c : k => hscalar (No.map (c • 𝟙 (𝟙 o)))
  refine ⟨σ, fun {b b'} c γ => ?_⟩
  have h₁ : c • γ = γ ≫ (ρ_ b').inv ≫ b' ◁ (c • 𝟙 (𝟙 o)) ≫ (ρ_ b').hom := by
    rw [show b' ◁ (c • 𝟙 (𝟙 o)) = c • b' ◁ 𝟙 (𝟙 o) from (precomp o b').map_smul (R := k) _ _]
    simp
  have h₂ : Nb.map (b' ◁ (c • 𝟙 (𝟙 o))) = σ c • 𝟙 _ := by
    rw [← cancel_epi (ι₂ b' (𝟙 o)).hom, ← hι, hσ,
      show Nb.obj b' ◁ (σ c • 𝟙 (No.obj (𝟙 o))) = σ c • Nb.obj b' ◁ 𝟙 (No.obj (𝟙 o)) from
        (precomp o₂ (Nb.obj b')).map_smul (R := k) _ _]
    simp
  rw [h₁, Functor.map_comp, Functor.map_comp, Functor.map_comp, h₂]
  simp [← Functor.map_comp]

end FusionFieldTheory.Handles
