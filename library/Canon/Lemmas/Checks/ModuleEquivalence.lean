/-
Module functors between linear module categories are linear.
-/
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.ModuleEquivalent

/-!
# Equivalences of linear module categories

The scalars of a linear monoidal category `C` are endomorphisms of its unit object, so a module
functor between linear module categories over `C` commutes with them. Hence the linearity in
`TensorCat.IsModuleEquivalent` is automatic for the module categories of the sources.

## Main results

* `Checks.linear_of_leftLinear`: a module functor is linear.
* `Checks.isModuleEquivalent_iff_exists_isEquivalence`: two linear module categories are equivalent
  exactly when some module functor between them is an equivalence of categories.
-/

open CategoryTheory Limits MonoidalCategory TensorCat MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

universe w v₁ u₁ v₂ u₂ v₃ u₃

namespace Checks

variable (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] {N : Type u₃} [Category.{v₃} N] [Preadditive N]
  [Linear k N] [MonoidalLeftAction C N] [ActionLinear k C N]

/-- A module functor between linear module categories is linear: the scalar `r` on an object
`m ≅ 𝟙_ C ⊙ₗ m` is the action of the scalar `r` on `𝟙_ C`. -/
theorem linear_of_leftLinear (F : M ⥤ N) [F.LeftLinear C] : F.Linear k := by
  have h (m : M) (r : k) : F.map (r • 𝟙 m) = r • 𝟙 (F.obj m) := by
    have h1 : r • 𝟙 m = (λₗ[C] m).inv ≫ (r • 𝟙 (𝟙_ C)) ⊵ₗ m ≫ (λₗ[C] m).hom := by
      simp [ActionLinear.smul_actionHomLeft]
    have h2 : F.map ((r • 𝟙 (𝟙_ C)) ⊵ₗ m) = r • 𝟙 (F.obj (𝟙_ C ⊙ₗ m)) := by
      have e := congrArg (δₗ F (𝟙_ C) m ≫ ·) (μₗ_naturality_left F (r • 𝟙 (𝟙_ C)) m)
      simpa [ActionLinear.smul_actionHomLeft] using e.symm
    rw [h1, F.map_comp, F.map_comp, h2, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      ← F.map_comp, Iso.inv_hom_id, F.map_id]
  refine ⟨fun {m _} f r ↦ ?_⟩
  rw [← Category.id_comp f, ← Linear.smul_comp, F.map_comp, h, Linear.smul_comp, Category.id_comp,
    Category.id_comp]

/-- Two linear module categories with finite direct sums are equivalent exactly when some module
functor between them is an equivalence of categories. -/
theorem isModuleEquivalent_iff_exists_isEquivalence [HasBinaryBiproducts M] :
    IsModuleEquivalent k C M N ↔ ∃ (F : M ⥤ N) (_ : F.LeftLinear C), F.IsEquivalence := by
  refine ⟨fun ⟨F, hl, _, _, he⟩ ↦ ⟨F, hl, he⟩, fun ⟨F, hl, he⟩ ↦ ?_⟩
  have ha : F.Additive := F.additive_of_preserves_binary_products
  exact ⟨F, hl, ha, linear_of_leftLinear k C F, he⟩

end Checks
