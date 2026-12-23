/-
Equivalences of right module categories are those of left module categories over the opposite.
-/
import Canon.Lemmas.Checks.ModuleCategory
import Canon.TensorCat.RightModuleCategory

/-!
# Equivalent right module categories

Etingof, Gelaki, Nikshych and Ostrik define module functors and their equivalences (Definition
7.2.1) for left module categories, and a right module category as a left one over the category with
the opposite tensor product.

* `Checks.RightModuleEquivalence.isRightModuleEquivalent_iff_isModuleEquivalent`: equivalent right
  module categories in the sense of the library are equivalent left module categories over the
  category with the opposite tensor product.
* `Checks.RightModuleEquivalence.isRightModuleEquivalent_iff`: the definition of the source, for
  right module categories: an equivalence with natural isomorphisms `F (m ⊙ c) ≅ F m ⊙ c` that are
  compatible with the associativity constraints.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

namespace Checks.RightModuleEquivalence

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction TensorCat

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalRightAction C N]

/-- Two right module categories over `C` are equivalent exactly when they are equivalent as left
module categories over `C` with the opposite tensor product. -/
theorem isRightModuleEquivalent_iff_isModuleEquivalent :
    IsRightModuleEquivalent k C M N ↔ IsModuleEquivalent k Cᴹᵒᵖ M N := by
  constructor
  · rintro ⟨F, hF, hA, hL, hE⟩
    exact ⟨F,
      { μₗ c m := hF.μᵣ m (unmop c)
        δₗ c m := hF.δᵣ m (unmop c)
        μₗ_naturality_left f m := hF.μᵣ_naturality_right m f.unmop
        μₗ_naturality_right c _ _ f := hF.μᵣ_naturality_left f (unmop c)
        μₗ_associativity c c' m := hF.μᵣ_associativity m (unmop c') (unmop c)
        μₗ_unitality m := hF.μᵣ_unitality m
        δₗ_naturality_left f m := hF.δᵣ_naturality_right m f.unmop
        δₗ_naturality_right c _ _ f := hF.δᵣ_naturality_left f (unmop c)
        δₗ_associativity c c' m := hF.δᵣ_associativity m (unmop c') (unmop c)
        δₗ_unitality_inv m := hF.δᵣ_unitality_inv m
        μₗ_comp_δₗ c m := hF.μᵣ_comp_δᵣ m (unmop c)
        δₗ_comp_μₗ c m := hF.δᵣ_comp_μᵣ m (unmop c) }, hA, hL, hE⟩
  · rintro ⟨F, hF, hA, hL, hE⟩
    exact ⟨F,
      { μᵣ m c := hF.μₗ (mop c) m
        δᵣ m c := hF.δₗ (mop c) m
        μᵣ_naturality_left f c := hF.μₗ_naturality_right (mop c) f
        μᵣ_naturality_right m _ _ f := hF.μₗ_naturality_left f.mop m
        μᵣ_associativity m c c' := hF.μₗ_associativity (mop c') (mop c) m
        μᵣ_unitality m := hF.μₗ_unitality m
        δᵣ_naturality_left f c := hF.δₗ_naturality_right (mop c) f
        δᵣ_naturality_right m _ _ f := hF.δₗ_naturality_left f.mop m
        δᵣ_associativity m c c' := hF.δₗ_associativity (mop c') (mop c) m
        δᵣ_unitality_inv m := hF.δₗ_unitality_inv m
        μᵣ_comp_δᵣ m c := hF.μₗ_comp_δₗ (mop c) m
        δᵣ_comp_μᵣ m c := hF.δₗ_comp_μₗ (mop c) m }, hA, hL, hE⟩

/-- Two right module categories are equivalent exactly when there is a linear equivalence with
natural isomorphisms `F (m ⊙ c) ≅ F m ⊙ c` compatible with the associativity constraints. -/
theorem isRightModuleEquivalent_iff :
    IsRightModuleEquivalent k C M N ↔
      ∃ (F : M ⥤ N) (s : ∀ (m : M) (c : C), F.obj (m ⊙ᵣ c) ≅ F.obj m ⊙ᵣ c),
        F.IsEquivalence ∧ F.Additive ∧ F.Linear k ∧
        (∀ {m m' : M} {c c' : C} (g : m ⟶ m') (f : c ⟶ c'),
          F.map (g ⊙ᵣₘ f) ≫ (s m' c').hom = (s m c).hom ≫ (F.map g ⊙ᵣₘ f)) ∧
        ∀ (m : M) (c c' : C), F.map (αᵣ m c c').hom ≫ (s (m ⊙ᵣ c) c').hom ≫ (s m c).hom ⊵ᵣ c' =
          (s m (c ⊗ c')).hom ≫ (αᵣ (F.obj m) c c').hom := by
  rw [isRightModuleEquivalent_iff_isModuleEquivalent, ModuleCategory.isModuleEquivalent_iff]
  constructor
  · rintro ⟨F, s, hE, hA, hL, natural, assoc⟩
    exact ⟨F, fun m c ↦ s (mop c) m, hE, hA, hL, fun g f ↦ natural f.mop g,
      fun m c c' ↦ assoc (mop c') (mop c) m⟩
  · rintro ⟨F, s, hE, hA, hL, natural, assoc⟩
    exact ⟨F, fun c m ↦ s m (unmop c), hE, hA, hL, fun f g ↦ natural g f.unmop,
      fun c c' m ↦ assoc m (unmop c') (unmop c)⟩

end Checks.RightModuleEquivalence
