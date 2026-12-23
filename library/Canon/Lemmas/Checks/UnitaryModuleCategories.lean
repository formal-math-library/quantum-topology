/-
Unitary module categories by the axioms of the literature on modular extensions.
-/
import Canon.Lemmas.Checks.FiniteAbelian
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.UnitaryModuleDagger

/-!
# Unitary module categories

A module category over a fusion category is often defined as a semisimple category, the category of
modules over a semisimple algebra of finite dimension, with an action that is linear and right exact
in each variable. It is unitary when it has a positive `*`-structure which the action preserves.
`TensorCat.IsUnitaryModuleCategory` lists intrinsic properties of the category instead, and asks for
exactness in the acting variable on both sides. The two definitions agree.

## Main results

* `Checks.UnitaryModuleCategories.isFiniteAbelian_and_isSemisimple_iff`: semisimple categories;
* `Checks.UnitaryModuleCategories.isUnitaryModuleCategory_iff`: unitary module categories.
-/

namespace Checks.UnitaryModuleCategories

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
  DaggerCategory

universe w v₁ u₁ v₂ u₂

/-- A linear category is finite and semisimple exactly when it is equivalent to the category of
finitely generated modules over a semisimple algebra of finite dimension. -/
theorem isFiniteAbelian_and_isSemisimple_iff (k : Type w) [Field k] (M : Type u₂)
    [Category.{v₂} M] [Preadditive M] [Linear k M] :
    IsFiniteAbelian k M ∧ IsSemisimple M ↔
      ∃ (A : Type v₂) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A)
        (_ : IsSemisimpleRing A) (e : M ≌ FGModuleCat.{v₂} A),
          e.functor.Additive ∧ e.functor.Linear k := by
  rw [isFiniteAbelian_iff_exists_equivalence]
  constructor
  · rintro ⟨⟨A, _, _, _, e, h⟩, _⟩
    have := IsNoetherianRing.of_finite k A
    exact ⟨A, _, _, inferInstance, FiniteModules.isSemisimple_iff_isSemisimpleRing.1
      (IsSemisimple.of_isEquivalence e.functor), e, h⟩
  · rintro ⟨A, _, _, _, _, e, h⟩
    have := IsNoetherianRing.of_finite k A
    have : IsSemisimple (FGModuleCat.{v₂} A) :=
      FiniteModules.isSemisimple_iff_isSemisimpleRing.2 inferInstance
    exact ⟨⟨A, _, _, inferInstance, e, h⟩, IsSemisimple.of_isEquivalence e.inverse⟩

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] (M : Type u₂) [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [DaggerCategory M] [MonoidalLeftAction C M]

/-- **The source's definition.** An action of a unitary fusion category `C` on a category `M` with a
dagger makes it a unitary module category exactly when `M` is the category of modules over a
semisimple algebra of finite dimension, the action functor `C × M ⥤ M` is linear, right exact and
compatible with the daggers in each variable, the dagger of `M` is positive (`f ∘ f† = 0` only for
`f = 0`, and every `f† ∘ f` is `g† ∘ g` for an endomorphism `g`) and the constraints of the action
are unitary. -/
theorem isUnitaryModuleCategory_iff :
    IsUnitaryModuleCategory C M ↔
      (∃ (A : Type v₂) (_ : Ring A) (_ : Algebra ℂ A) (_ : Module.Finite ℂ A)
        (_ : IsSemisimpleRing A) (e : M ≌ FGModuleCat.{v₂} A),
          e.functor.Additive ∧ e.functor.Linear ℂ) ∧
      (∀ c : C, IsDaggerFunctor (actionLeft M c) ∧ PreservesFiniteColimits (actionLeft M c) ∧
        ∃ _ : (actionLeft M c).Additive, (actionLeft M c).Linear ℂ) ∧
      (∀ m : M, IsDaggerFunctor (actionRight C m) ∧ PreservesFiniteColimits (actionRight C m) ∧
        ∃ _ : (actionRight C m).Additive, (actionRight C m).Linear ℂ) ∧
      (∀ {m m' : M} (f : m ⟶ m'), (dagger f ≫ f = 0 → f = 0) ∧
        ∃ g : m ⟶ m, f ≫ dagger f = g ≫ dagger g) ∧
      (∀ (c c' : C) (m : M), dagger (αₗ c c' m).hom = (αₗ c c' m).inv) ∧
        ∀ m : M, dagger (λₗ[C] m).hom = (λₗ[C] m).inv := by
  rw [← isFiniteAbelian_and_isSemisimple_iff]
  constructor
  · intro h
    obtain ⟨hA, hS⟩ := h.finite_semisimple
    have hL : ∀ c : C, (actionLeft M c).Additive := fun c =>
      ⟨fun {_ _ f g} => h.toIsModuleCategory.actionHomRight_add c f g⟩
    have hR : ∀ m : M, (actionRight C m).Additive := fun m =>
      ⟨fun {_ _ f g} => h.toIsModuleCategory.add_actionHomLeft f g m⟩
    exact ⟨⟨hA, hS⟩, fun c => ⟨fun _ _ f =>
      (IsUnitaryModuleCategory.dagger_actionHomRight c f).symm,
        preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _, hL c,
          ⟨fun f r => h.toIsModuleCategory.actionHomRight_smul r c f⟩⟩, fun m => ⟨fun _ _ f =>
      (IsUnitaryModuleCategory.dagger_actionHomLeft f m).symm,
        preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _, hR m,
          ⟨fun f r => h.toIsModuleCategory.smul_actionHomLeft r f m⟩⟩,
      fun f => ⟨h.eq_zero_of_dagger_comp_self f, h.cstarPositive f⟩, h.dagger_actionAssocIso,
      h.dagger_actionUnitIso⟩
  · rintro ⟨⟨hA, hS⟩, hl, hr, hp, ha, hu⟩
    have : ActionLinear ℂ C M :=
      { add_actionHomLeft := fun f g m => (hr m).2.2.1.map_add
        actionHomRight_add := fun c _ _ f g => (hl c).2.2.1.map_add
        smul_actionHomLeft := fun r _ _ f m => (hr m).2.2.2.map_smul f r
        actionHomRight_smul := fun r c _ _ f => (hl c).2.2.2.map_smul f r }
    have := isExactModuleCategory_of_isSemisimple ℂ C M
    exact
      { toIsModuleCategory := this.toIsModuleCategory
        finite_semisimple := ⟨hA, hS⟩
        eq_zero_of_dagger_comp_self := fun f h => (hp f).1 h
        cstarPositive := fun _ _ f => (hp f).2
        dagger_actionHom := fun {c c' m m'} f g => by
          have h1 : dagger (f ⊵ₗ m) = dagger f ⊵ₗ m := ((hr m).1 f).symm
          have h2 : dagger (c' ⊴ₗ g) = c' ⊴ₗ dagger g := ((hl c').1 g).symm
          rw [actionHom_def, dagger_comp, h1, h2, actionHom_def']
        dagger_actionAssocIso := ha
        dagger_actionUnitIso := hu }

end Checks.UnitaryModuleCategories
