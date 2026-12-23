/-
Module endofunctors of a bimodule category that is free of rank one on both sides.
-/
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Identity
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Small
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Yoneda

/-!
# Bimodule categories with a two-sided generator

Let `g` be an object of a `C`-`D`-bimodule category `M` such that `c ↦ c ⊙ₗ g` and `d ↦ g ⊙ᵣ d`
are equivalences. Then right action identifies `D` with the module endofunctors of `M` over `C`,
and the unit of `C` is a value of a module functor from `M` to `C`.

* `BraidedDualizability.LevelOne.isEquivalence_actionRight_idObj`: the identification.
* `BraidedDualizability.LevelOne.exists_retract_unit`: the unit object as a value.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace BraidedDualizability.LevelOne

open Canon Canon.CocontinuousModuleFunctor

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (hM : ∀ m : M, Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m : C ⥤ M))
  (g : M) [(MonoidalLeftAction.actionRight C g : C ⥤ M).IsEquivalence]

/-- Acting on a generator is left adjoint to its inverse. -/
noncomputable def generatorAdjunction :
    (MonoidalLeftAction.actionRight C g : C ⥤ M) ⊣
      (MonoidalLeftAction.actionRight C g : C ⥤ M).inv :=
  (MonoidalLeftAction.actionRight C g : C ⥤ M).asEquivalence.toAdjunction

omit [Preadditive C] [Linear k C] [Preadditive M] [Linear k M] in
/-- For a free module category the lineators of the inverse of the action on the generator are
invertible. -/
theorem isIso_tau_inv (c : C) (m : M) :
    IsIso (InternalEnd.tau (generatorAdjunction (C := C) g) c m) := by
  let adj := generatorAdjunction (C := C) g
  have hev : ∀ n, IsIso (InternalEnd.ev adj n) := fun n =>
    inferInstanceAs (IsIso ((MonoidalLeftAction.actionRight C g).asEquivalence.counit.app n))
  have := hev m
  have := hev (c ⊙ₗ m)
  have h : IsIso (InternalEnd.tau adj c m ⊵ₗ g ≫ InternalEnd.ev adj (c ⊙ₗ m)) := by
    rw [InternalEnd.tau_ev]
    infer_instance
  have : IsIso ((MonoidalLeftAction.actionRight C g).map (InternalEnd.tau adj c m)) :=
    IsIso.of_isIso_comp_right (InternalEnd.tau adj c m ⊵ₗ g) (InternalEnd.ev adj (c ⊙ₗ m))
  exact isIso_of_reflects_iso _ (MonoidalLeftAction.actionRight C g)

section Inverse

include hM g in
/-- The inverse of the action on the generator is cocontinuous and linear. -/
theorem isCocontinuousLinear_inv_action :
    Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionRight C g).inv := by
  obtain ⟨ha, hl, -⟩ := hM g
  have : (MonoidalLeftAction.actionRight C g).asEquivalence.functor.Additive := ha
  have : (MonoidalLeftAction.actionRight C g).asEquivalence.functor.Linear k := hl
  exact ⟨inferInstanceAs (MonoidalLeftAction.actionRight C g).asEquivalence.inverse.Additive,
    inferInstanceAs ((MonoidalLeftAction.actionRight C g).asEquivalence.inverse.Linear k),
    inferInstance⟩

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [MonoidalRightAction D M] [Canon.BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [(MonoidalRightAction.actionLeft D g : D ⥤ M).IsEquivalence]

include hM g in
/-- If a bimodule category is free of rank one on both sides on one generator, right action
identifies the right category with the module endofunctors over the left one. -/
theorem isEquivalence_actionRight_idObj :
    (MonoidalLeftAction.actionRight D (idObj k C M) :
      D ⥤ CocontinuousModuleFunctor k C M M).IsEquivalence := by
  let adj := generatorAdjunction (C := C) g
  have htau := isIso_tau_inv (C := C) g
  have hev : ∀ n, IsIso (InternalEnd.ev adj n) := fun n =>
    inferInstanceAs (IsIso ((MonoidalLeftAction.actionRight C g).asEquivalence.counit.app n))
  have hsplit : ∀ m, ∃ s, s ≫ InternalEnd.ev adj m = 𝟙 m := fun m =>
    have := hev m
    ⟨inv (InternalEnd.ev adj m), IsIso.inv_hom_id _⟩
  have hU := isCocontinuousLinear_inv_action hM g
  let R : D ⥤ M := MonoidalRightAction.actionLeft D g
  let S : D ⥤ CocontinuousModuleFunctor k C M M :=
    MonoidalLeftAction.actionRight D (idObj k C M)
  have : S.Faithful := ⟨fun {d d'} f f' h => R.map_injective (congrArg (fun t => app t g) h)⟩
  have : S.Full := ⟨fun {d d'} α => by
    obtain ⟨f, hf⟩ := R.map_surjective (app α g)
    exact ⟨f, hom_ext_of_split adj hsplit hf⟩⟩
  -- a module functor is the free one on its value at the generator
  have hfree : ∀ (F : CocontinuousModuleFunctor k C M M) {x : M} (e : x ≅ F.obj.functor.obj g),
      Nonempty (free adj hU hM x ≅ F) := fun F x e => by
    have : ∀ m, IsIso (app (freeDesc adj hU hM e.hom) m) := fun m => by
      have := hev m
      have : IsIso (μₗ F.obj.functor
          ((MonoidalLeftAction.actionRight C g).inv.obj m) g) :=
        ⟨Functor.OplaxLeftLinear.δₗ F.obj.functor _ g, Functor.LeftLinear.μₗ_comp_δₗ _ _ _,
          Functor.LeftLinear.δₗ_comp_μₗ _ _ _⟩
      exact inferInstanceAs (IsIso (_ ⊴ₗ e.hom ≫ μₗ F.obj.functor _ g ≫
        F.obj.functor.map (InternalEnd.ev adj m)))
    have := isIso_of_isIso_app _ this
    exact ⟨asIso (freeDesc adj hU hM e.hom)⟩
  have : S.EssSurj := ⟨fun F => by
    let d := R.objPreimage (F.obj.functor.obj g)
    obtain ⟨e₁⟩ := hfree (S.obj d) (Iso.refl _)
    obtain ⟨e₂⟩ := hfree F (x := g ⊙ᵣ d) (R.objObjPreimageIso (F.obj.functor.obj g))
    exact ⟨d, ⟨e₁.symm ≪≫ e₂⟩⟩⟩
  exact { faithful := ‹S.Faithful›, full := ‹S.Full›, essSurj := ‹S.EssSurj› }

end Inverse

variable (hC : ∀ c : C, Canon.IsCocontinuousLinear k
  (MonoidalLeftAction.actionRight C c : C ⥤ C))

include hM hC g in
/-- For a free module category the unit object is a summand of a value of a module functor. -/
theorem exists_retract_unit :
    ∃ (φ : CocontinuousModuleFunctor k C M C) (m : M),
      Nonempty (Retract (𝟙_ C) (φ.obj.functor.obj m)) := by
  let E := (MonoidalLeftAction.actionRight C g : C ⥤ M).asEquivalence
  have := isIso_tau_inv (C := C) g
  refine ⟨free (generatorAdjunction g) (isCocontinuousLinear_inv_action hM g) hC (𝟙_ C),
    𝟙_ C ⊙ₗ g, ⟨Retract.ofIso ?_⟩⟩
  exact E.unitIso.app (𝟙_ C) ≪≫ (ρ_ (E.inverse.obj (𝟙_ C ⊙ₗ g))).symm

end BraidedDualizability.LevelOne
