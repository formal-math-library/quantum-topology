/-
A left linear structure on a functor is determined by its lineator.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Left linear structures with equal lineators

`RefAgreement.leftLinear_ext_of_δₗ`: two left linear structures on a functor between categories
with actions of a monoidal category are equal when their lineators `δₗ` are. The three
categories may live in unrelated universes.
-/

namespace RefAgreement

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- Two left linear structures on a functor with the same lineators are equal: the inverse of
the lineator is determined by it. -/
theorem leftLinear_ext_of_δₗ {F : M ⥤ N} (a b : F.LeftLinear C)
    (h : ∀ c m, a.toOplaxLeftLinear.δₗ c m = b.toOplaxLeftLinear.δₗ c m) : a = b := by
  have hμ : a.toLaxLeftLinear.μₗ = b.toLaxLeftLinear.μₗ := by
    funext c m
    calc a.toLaxLeftLinear.μₗ c m
        = (b.toLaxLeftLinear.μₗ c m ≫ b.toOplaxLeftLinear.δₗ c m) ≫
            a.toLaxLeftLinear.μₗ c m := by rw [b.μₗ_comp_δₗ, Category.id_comp]
      _ = b.toLaxLeftLinear.μₗ c m := by
        rw [Category.assoc, ← h, a.δₗ_comp_μₗ, Category.comp_id]
  have hδ : a.toOplaxLeftLinear.δₗ = b.toOplaxLeftLinear.δₗ := funext₂ h
  obtain @⟨l, o, _, _⟩ := a
  obtain @⟨l', o', _, _⟩ := b
  obtain ⟨μ, _, _, _, _⟩ := l
  obtain ⟨μ', _, _, _, _⟩ := l'
  obtain ⟨δ, _, _, _, _⟩ := o
  obtain ⟨δ', _, _, _, _⟩ := o'
  cases hμ
  cases hδ
  rfl

end RefAgreement
