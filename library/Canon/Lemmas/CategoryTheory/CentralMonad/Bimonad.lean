/-
The central monad of a rigid category is a bimonad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Monad

/-!
# The bimonad of a centralizer

* `CategoryTheory.Centralizer.Structure.isBimonad`: the monad of a centralizer of a rigid
  category, with `(Z₂, Z₀)`, is a bimonad.
-/

open CategoryTheory MonoidalCategory CentralMonad

universe v u

namespace CategoryTheory.Centralizer.Structure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The monad of every structure is a bimonad. -/
theorem isBimonad : s.toMonad.IsBimonad where
  unit_δ X Y := by
    show s.η.app _ ≫ s.δ X Y = s.η.app X ⊗ₘ s.η.app Y
    rw [η_app, η_app, η_app, δ_eq]
    exact ι_comul Z.conjCoend X Y
  unit_counit := by
    show s.η.app _ ≫ s.ε = _
    rw [η_app, ε_eq]
    exact ι_comulUnit Z.conjCoend
  mul_δ X Y := by
    show s.μ.app _ ≫ s.δ X Y = Z.map (s.δ X Y) ≫ s.δ _ _ ≫ (s.μ.app X ⊗ₘ s.μ.app Y)
    rw [μ_app, μ_app, μ_app, δ_eq, δ_eq, map_eq]
    exact mu_comul Z.conjCoend X Y
  mul_counit := by
    show s.μ.app _ ≫ s.ε = Z.map s.ε ≫ s.ε
    rw [μ_app, ε_eq, map_eq]
    exact mu_comulUnit Z.conjCoend

end CategoryTheory.Centralizer.Structure
