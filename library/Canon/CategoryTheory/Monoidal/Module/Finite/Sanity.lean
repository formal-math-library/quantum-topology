import Canon.CategoryTheory.Monoidal.Module.Finite
import Canon.Models.RepZModTwoRat
import Canon.Lemmas.CategoryTheory.FiniteAbelianFGModuleCat
import Canon.Lemmas.CategoryTheory.Monoidal.AutTwist
import Canon.Lemmas.CategoryTheory.PolynomialUnitAction
import Canon.Lemmas.CategoryTheory.PolynomialUnitRightAction
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.FiniteModules.Universal
import Canon.Lemmas.TensorCat.UnitReduced
import Canon.TensorCat.BimoduleFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for module functors, module transformations and finite module categories

* Left, right and bimodule functors: the constructors, the pentagon, triangle and middle
  compatibility in the source's direction (structure morphisms `F (c ⊙ m) ⟶ c ⊙ F m`), the
  functors `− ⊗ V` and `V ⊗ −` on vector spaces with the associator and the symmetry as structure
  isomorphisms, the value `F c ≅ c ⊗ F 𝟙` on the regular module, and functors on
  `Rep_ℚ(ℤ/2)` that carry no module structure.
* The bimodule functors of this file against `TensorCat.BimoduleFunctor`.
* Module transformations and finite module categories: the source's form of the condition,
  examples and non-examples, among them a finite module category whose action is not exact and an
  exact action that is not linear.
* A linear functor with a module structure that is not right exact; module transformations of
  `− ⊗ V` and `V ⊗ −`; a left and a right module structure on one functor that are not compatible.
-/

namespace CategoryTheory.ModuleFunctorSanity

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v u

open Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
open Canon.Models.RepZModTwoRat

/-! ### Left and right module functors -/

section General

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- A right exact linear functor with a lineator is a left module functor with that underlying
functor. -/
theorem leftModuleFunctor_mk_functor [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (F : M ⥤ N) [F.LeftLinear C] (h : F.IsRightExactLinear k) :
    (LeftModuleFunctor.mk (C := C) F h).functor = F :=
  rfl

/-- The source's pentagon for the structure morphism `f_{c,m} = δₗ F c m : F (c ⊙ m) ⟶ c ⊙ F m`
of a left module functor: `f_{c ⊗ d, m}` followed by the associator of `N` is `F` of the associator
of `M`, then `f_{c, d ⊙ m}`, then `c ⊙ f_{d,m}`. -/
theorem leftModuleFunctor_pentagon [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (F : LeftModuleFunctor k C M N) (c d : C) (m : M) :
    δₗ F.functor (c ⊗ d) m ≫ (αₗ c d (F.functor.obj m)).hom =
      F.functor.map (αₗ c d m).hom ≫ δₗ F.functor c (d ⊙ₗ m) ≫ c ⊴ₗ δₗ F.functor d m :=
  δₗ_associativity F.functor c d m

/-- The source's triangle for a left module functor: `f_{𝟙,m}` followed by the unit isomorphism
of `N` is `F` of the unit isomorphism of `M`. -/
theorem leftModuleFunctor_triangle [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (F : LeftModuleFunctor k C M N) (m : M) :
    δₗ F.functor (𝟙_ C) m ≫ (λₗ (F.functor.obj m)).hom = F.functor.map (λₗ m).hom :=
  δₗ_unitality_hom F.functor m

/-- The structure morphism of a left module functor is an isomorphism. -/
theorem leftModuleFunctor_isIso_δₗ [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (F : LeftModuleFunctor k C M N) (c : C) (m : M) : IsIso (δₗ F.functor c m) :=
  inferInstance

/-- The underlying functor of a left module functor is additive, `k`-linear and right exact. -/
theorem leftModuleFunctor_rightExact [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (F : LeftModuleFunctor k C M N) :
    F.functor.Additive ∧ F.functor.Linear k ∧ PreservesFiniteColimits F.functor := by
  obtain ⟨h₁, h₂, h₃⟩ := F.isRightExactLinear
  exact ⟨h₁, h₂, h₃⟩

/-- A left module endofunctor of the regular module is determined on objects by its value at the
unit: `F c ≅ c ⊗ F 𝟙`. -/
theorem leftModuleFunctor_obj_iso [Preadditive C] [Linear k C] (F : LeftModuleFunctor k C C C)
    (c : C) : Nonempty (F.functor.obj c ≅ c ⊗ F.functor.obj (𝟙_ C)) :=
  ⟨F.functor.mapIso (ρ_ c).symm ≪≫ (Functor.LeftLinear.μₗIso F.functor c (𝟙_ C)).symm⟩

/-- A right exact linear functor with a right lineator is a right module functor with that
underlying functor. -/
theorem rightModuleFunctor_mk_functor [MonoidalRightAction C M] [MonoidalRightAction C N]
    (F : M ⥤ N) [F.RightLinear C] (h : F.IsRightExactLinear k) :
    (RightModuleFunctor.mk (C := C) F h).functor = F :=
  rfl

/-- The pentagon for the structure morphism `δᵣ F m c : F (m ⊙ c) ⟶ F m ⊙ c` of a right module
functor. -/
theorem rightModuleFunctor_pentagon [MonoidalRightAction C M] [MonoidalRightAction C N]
    (F : RightModuleFunctor k C M N) (m : M) (c d : C) :
    δᵣ F.functor m (c ⊗ d) ≫ (αᵣ (F.functor.obj m) c d).hom =
      F.functor.map (αᵣ m c d).hom ≫ δᵣ F.functor (m ⊙ᵣ c) d ≫ δᵣ F.functor m c ⊵ᵣ d :=
  δᵣ_associativity F.functor m c d

/-- The triangle for a right module functor. -/
theorem rightModuleFunctor_triangle [MonoidalRightAction C M] [MonoidalRightAction C N]
    (F : RightModuleFunctor k C M N) (m : M) :
    δᵣ F.functor m (𝟙_ C) ≫ (ρᵣ (F.functor.obj m)).hom = F.functor.map (ρᵣ m).hom :=
  δᵣ_unitality_hom F.functor m

/-- The underlying functor of a right module functor is additive, `k`-linear and right exact. -/
theorem rightModuleFunctor_rightExact [MonoidalRightAction C M] [MonoidalRightAction C N]
    (F : RightModuleFunctor k C M N) :
    F.functor.Additive ∧ F.functor.Linear k ∧ PreservesFiniteColimits F.functor := by
  obtain ⟨h₁, h₂, h₃⟩ := F.isRightExactLinear
  exact ⟨h₁, h₂, h₃⟩

/-- A right module endofunctor of the regular right module has `F c ≅ F 𝟙 ⊗ c`. -/
theorem rightModuleFunctor_obj_iso [Preadditive C] [Linear k C] (F : RightModuleFunctor k C C C)
    (c : C) : Nonempty (F.functor.obj c ≅ F.functor.obj (𝟙_ C) ⊗ c) :=
  ⟨F.functor.mapIso (λ_ c).symm ≪≫ (Functor.RightLinear.μᵣIso F.functor (𝟙_ C) c).symm⟩

end General

section Vect

variable (k : Type u) [Field k]

/-- `− ⊗ V` on `k`-vector spaces, as a left module functor of the regular module: its structure
isomorphism is the associator `(c ⊗ m) ⊗ V ≅ c ⊗ (m ⊗ V)`. -/
noncomputable def tensorRightLeftModuleFunctor (V : ModuleCat.{u} k) :
    LeftModuleFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) where
  functor := tensorRight V
  leftLinear :=
    { μₗ := fun c m => (α_ c m V).inv
      δₗ := fun c m => (α_ c m V).hom
      μₗ_naturality_left := by intros; simp
      μₗ_naturality_right := by intros; simp
      μₗ_associativity := by intros; simp
      μₗ_unitality := by intros; simp
      δₗ_naturality_left := by intros; simp
      δₗ_naturality_right := by intros; simp
      δₗ_associativity := by intros; simp
      δₗ_unitality_inv := by intros; simp
      μₗ_comp_δₗ := by intros; simp
      δₗ_comp_μₗ := by intros; simp }
  isRightExactLinear := ⟨inferInstance, inferInstance,
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)⟩

theorem tensorRightLeftModuleFunctor_functor (V : ModuleCat.{u} k) :
    (tensorRightLeftModuleFunctor k V).functor = tensorRight V :=
  rfl

theorem tensorRightLeftModuleFunctor_δₗ (V c m : ModuleCat.{u} k) :
    δₗ (tensorRightLeftModuleFunctor k V).functor c m = (α_ c m V).hom :=
  rfl

/-- `V ⊗ −` on `k`-vector spaces, as a right module functor of the regular module: its structure
isomorphism is the associator `V ⊗ (m ⊗ c) ≅ (V ⊗ m) ⊗ c`. -/
noncomputable def tensorLeftRightModuleFunctor (V : ModuleCat.{u} k) :
    RightModuleFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) where
  functor := tensorLeft V
  rightLinear :=
    { μᵣ := fun m c => (α_ V m c).hom
      δᵣ := fun m c => (α_ V m c).inv
      μᵣ_naturality_right := by intros; simp
      μᵣ_naturality_left := by intros; simp
      μᵣ_associativity := by intros; simp
      μᵣ_unitality := by intros; simp
      δᵣ_naturality_right := by intros; simp
      δᵣ_naturality_left := by intros; simp
      δᵣ_associativity := by intros; simp
      δᵣ_unitality_inv := by intros; simp
      μᵣ_comp_δᵣ := by intros; simp
      δᵣ_comp_μᵣ := by intros; simp }
  isRightExactLinear := ⟨inferInstance, inferInstance,
    (inferInstance : PreservesFiniteColimits (tensorLeft V))⟩

theorem tensorLeftRightModuleFunctor_functor (V : ModuleCat.{u} k) :
    (tensorLeftRightModuleFunctor k V).functor = tensorLeft V :=
  rfl

theorem tensorLeftRightModuleFunctor_δᵣ (V m c : ModuleCat.{u} k) :
    δᵣ (tensorLeftRightModuleFunctor k V).functor m c = (α_ V m c).inv :=
  rfl

end Vect

section Rep

/-- A left module endofunctor `F` of the regular module `Rep_ℚ(ℤ/2)` has `F sign ≅ sign ⊗ F 𝟙`.
So none sends both the unit and the sign representation to the unit: the right exact linear
functor that forgets the action and puts the trivial one carries no left module structure. -/
theorem not_exists_leftModuleFunctor_sign_unit :
    ¬ ∃ F : LeftModuleFunctor ℚ (FDRep ℚ G2) (FDRep ℚ G2) (FDRep ℚ G2),
      Nonempty (F.functor.obj (𝟙_ (FDRep ℚ G2)) ≅ 𝟙_ (FDRep ℚ G2)) ∧
        Nonempty (F.functor.obj sign ≅ 𝟙_ (FDRep ℚ G2)) := by
  rintro ⟨F, ⟨e₁⟩, ⟨e₂⟩⟩
  refine not_nonempty_iso_sign_unit ⟨?_⟩
  exact (ρ_ sign).symm ≪≫ whiskerLeftIso sign e₁.symm ≪≫
    Functor.LeftLinear.μₗIso F.functor sign (𝟙_ (FDRep ℚ G2)) ≪≫
    F.functor.mapIso (ρ_ sign) ≪≫ e₂

/-- The mirror statement for right module endofunctors of the regular right module. -/
theorem not_exists_rightModuleFunctor_sign_unit :
    ¬ ∃ F : RightModuleFunctor ℚ (FDRep ℚ G2) (FDRep ℚ G2) (FDRep ℚ G2),
      Nonempty (F.functor.obj (𝟙_ (FDRep ℚ G2)) ≅ 𝟙_ (FDRep ℚ G2)) ∧
        Nonempty (F.functor.obj sign ≅ 𝟙_ (FDRep ℚ G2)) := by
  rintro ⟨F, ⟨e₁⟩, ⟨e₂⟩⟩
  refine not_nonempty_iso_sign_unit ⟨?_⟩
  exact (λ_ sign).symm ≪≫ whiskerRightIso e₁.symm sign ≪≫
    Functor.RightLinear.μᵣIso F.functor (𝟙_ (FDRep ℚ G2)) sign ≪≫
    F.functor.mapIso (λ_ sign) ≪≫ e₂

end Rep

/-! ### Bimodule functors -/

section Bimodule

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleAction C D N]

/-- A left module functor with a right lineator compatible with the middle associativity
isomorphisms is a bimodule functor with the same underlying functor. -/
theorem bimoduleFunctor_mk_functor (F : LeftModuleFunctor k C M N) [F.functor.RightLinear D]
    (h : ∀ (c : C) (m : M) (d : D),
      μₗ F.functor c m ⊵ᵣ d ≫ μᵣ F.functor (c ⊙ₗ m) d ≫
          F.functor.map (BimoduleAction.middleAssoc c m d).hom =
        (BimoduleAction.middleAssoc (B := D) c (F.functor.obj m) d).hom ≫
          c ⊴ₗ μᵣ F.functor m d ≫ μₗ F.functor c (m ⊙ᵣ d)) :
    (BimoduleFunctor.mk F h).functor = F.functor :=
  rfl

/-- The source's compatibility for a bimodule functor, in terms of the structure morphisms
`δₗ F c m : F (c ⊙ m) ⟶ c ⊙ F m` and `δᵣ F m d : F (m ⊙ d) ⟶ F m ⊙ d`: the two morphisms from
`F ((c ⊙ m) ⊙ d)` to `c ⊙ (F m ⊙ d)` agree. -/
theorem bimoduleFunctor_middle (F : BimoduleFunctor k C M N D) (c : C) (m : M) (d : D) :
    F.functor.map (BimoduleAction.middleAssoc c m d).hom ≫ δₗ F.functor c (m ⊙ᵣ d) ≫
        c ⊴ₗ δᵣ F.functor m d =
      δᵣ F.functor (c ⊙ₗ m) d ≫ δₗ F.functor c m ⊵ᵣ d ≫
        (BimoduleAction.middleAssoc (B := D) c (F.functor.obj m) d).hom := by
  have h := F.μ_middleAssoc c m d
  rw [← cancel_epi (μₗ F.functor c m ⊵ᵣ d ≫ μᵣ F.functor (c ⊙ₗ m) d),
    ← cancel_mono (c ⊴ₗ μᵣ F.functor m d ≫ μₗ F.functor c (m ⊙ᵣ d))]
  simp only [Category.assoc]
  rw [reassoc_of% h]
  rw [Functor.LeftLinear.μₗ_comp_δₗ_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    Functor.RightLinear.μᵣ_comp_δᵣ, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
    Functor.RightLinear.μᵣ_comp_δᵣ_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    Functor.LeftLinear.μₗ_comp_δₗ, MonoidalRightAction.id_actionHomLeft, Category.id_comp]

/-- A bimodule functor is in particular a right module functor. -/
theorem bimoduleFunctor_rightModuleFunctor (F : BimoduleFunctor k C M N D) :
    ∃ G : RightModuleFunctor k D M N, G.functor = F.functor :=
  ⟨⟨F.functor, F.isRightExactLinear⟩, rfl⟩

end Bimodule

section Regular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoidal category is a bimodule over itself: both actions are the tensor product and the
middle associativity isomorphism is the associator. -/
@[reducible] def regularBimoduleAction (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    BimoduleAction C C C where
  middleAssoc c m d := α_ c m d
  middleAssoc_naturality_left f m d := by simp
  middleAssoc_naturality_mid c _ _ g d := by simp
  middleAssoc_naturality_right c m _ _ h := by simp
  pentagon_left a a' m b := by simp
  pentagon_right a m b b' := by simp
  triangle_left m b := by simp
  triangle_right a m := by simp

variable [BraidedCategory C]

/-- In a braided monoidal category, `V ⊗ −` commutes with the regular left action through the
braiding: `c ⊗ (V ⊗ m) ≅ V ⊗ (c ⊗ m)`. -/
@[reducible] def tensorLeftLeftLinear (V : C) : (tensorLeft V).LeftLinear C where
  μₗ c m := (α_ c V m).inv ≫ (β_ c V).hom ▷ m ≫ (α_ V c m).hom
  δₗ c m := (α_ V c m).inv ≫ (β_ c V).inv ▷ m ≫ (α_ c V m).hom
  μₗ_naturality_left := by
    intro c c' f m
    dsimp
    simp only [Category.assoc, associator_inv_naturality_left_assoc]
    rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
      comp_whiskerRight_assoc, associator_naturality_middle]
  μₗ_naturality_right := by
    intro c m m' f
    dsimp
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
  μₗ_associativity := by
    intro c c' m
    dsimp
    simp
  μₗ_unitality := by
    intro m
    dsimp
    simp
  δₗ_naturality_left := by
    intro c c' f m
    dsimp
    simp only [Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_inv_naturality_right, comp_whiskerRight_assoc,
      associator_naturality_left]
  δₗ_naturality_right := by
    intro c m m' f
    dsimp
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
  δₗ_associativity := by
    intro c c' m
    dsimp
    simp
  δₗ_unitality_inv := by
    intro m
    dsimp
    simp
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

/-- `V ⊗ −` commutes with the regular right action through the associator:
`(V ⊗ m) ⊗ c ≅ V ⊗ (m ⊗ c)`. -/
@[reducible] def tensorLeftRightLinear (V : C) : (tensorLeft V).RightLinear C where
  μᵣ m c := (α_ V m c).hom
  δᵣ m c := (α_ V m c).inv
  μᵣ_naturality_right := by intros; simp
  μᵣ_naturality_left := by intros; simp
  μᵣ_associativity := by intros; simp
  μᵣ_unitality := by intros; simp
  δᵣ_naturality_right := by intros; simp
  δᵣ_naturality_left := by intros; simp
  δᵣ_associativity := by intros; simp
  δᵣ_unitality_inv := by intros; simp
  μᵣ_comp_δᵣ := by intros; simp
  δᵣ_comp_μᵣ := by intros; simp

end Regular

section VectBimodule

attribute [local instance] regularBimoduleAction

variable (k : Type u) [Field k]

/-- `V ⊗ −` on `k`-vector spaces as a bimodule functor of the regular bimodule: the left structure
isomorphism is the symmetry, the right one the associator. -/
noncomputable def tensorLeftBimoduleFunctor (V : ModuleCat.{u} k) :
    BimoduleFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) where
  functor := tensorLeft V
  leftLinear := tensorLeftLeftLinear V
  rightLinear := tensorLeftRightLinear V
  isRightExactLinear := ⟨inferInstance, inferInstance,
    (inferInstance : PreservesFiniteColimits (tensorLeft V))⟩
  μ_middleAssoc c m d := by
    change ((α_ c V m).inv ≫ (β_ c V).hom ▷ m ≫ (α_ V c m).hom) ▷ d ≫ (α_ V (c ⊗ m) d).hom ≫
        V ◁ (α_ c m d).hom =
      (α_ c (V ⊗ m) d).hom ≫ c ◁ (α_ V m d).hom ≫ (α_ c V (m ⊗ d)).inv ≫
        (β_ c V).hom ▷ (m ⊗ d) ≫ (α_ V c (m ⊗ d)).hom
    monoidal

theorem tensorLeftBimoduleFunctor_functor (V : ModuleCat.{u} k) :
    (tensorLeftBimoduleFunctor k V).functor = tensorLeft V :=
  rfl

/-- The left structure isomorphism `V ⊗ (c ⊗ m) ≅ c ⊗ (V ⊗ m)` is the symmetry. -/
theorem tensorLeftBimoduleFunctor_δₗ (V c m : ModuleCat.{u} k) :
    δₗ (tensorLeftBimoduleFunctor k V).functor c m =
      (α_ V c m).inv ≫ (β_ c V).inv ▷ m ≫ (α_ c V m).hom :=
  rfl

/-- The right structure isomorphism `V ⊗ (m ⊗ d) ≅ (V ⊗ m) ⊗ d` is the associator. -/
theorem tensorLeftBimoduleFunctor_δᵣ (V m d : ModuleCat.{u} k) :
    δᵣ (tensorLeftBimoduleFunctor k V).functor m d = (α_ V m d).inv :=
  rfl

/-- The identity functor of the regular bimodule of vector spaces is a bimodule functor. -/
theorem exists_bimoduleFunctor_id :
    ∃ F : BimoduleFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)
        (ModuleCat.{u} k),
      F.functor = 𝟭 (ModuleCat.{u} k) :=
  ⟨{ functor := 𝟭 (ModuleCat.{u} k)
     isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
     μ_middleAssoc := fun c m d => by
       change (𝟙 _ ⊵ᵣ d) ≫ 𝟙 _ ≫ _ = _ ≫ (c ⊴ₗ 𝟙 _) ≫ 𝟙 _
       simp }, rfl⟩

end VectBimodule

/-! ### The bimodule functors of `TensorCat.BimoduleFunctor` -/

section Link

variable {k : Type w} [Field k] {C D : Type u} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D]
  {M N : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleAction C D N]

/-- A bimodule action of this library is a bimodule category in the sense of
`TensorCat.BimoduleCategory`, with the same middle associator. -/
@[reducible] def tensorCatBimoduleCategory (C D M : Type u) [Category.{v} C] [MonoidalCategory C]
    [Category.{v} D] [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleAction C D M] : TensorCat.BimoduleCategory C D M where
  middleAssocIso c m d := BimoduleAction.middleAssoc c m d
  middleAssocIso_hom_naturality {c c' m m' d d'} f g h := by
    simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [BimoduleAction.middleAssoc_naturality_right,
      reassoc_of% (BimoduleAction.middleAssoc_naturality_mid (B := D) c' g d),
      reassoc_of% (BimoduleAction.middleAssoc_naturality_left (B := D) f m d)]
  pentagon_left c c' m d := (BimoduleAction.pentagon_left c c' m d).symm
  pentagon_right c m d d' := BimoduleAction.pentagon_right c m d d'
  triangle_left m d := BimoduleAction.triangle_left m d
  triangle_right c m := BimoduleAction.triangle_right c m

attribute [local instance] tensorCatBimoduleCategory

/-- A bimodule functor of this file, as a bimodule functor of `TensorCat.BimoduleFunctor`: the
same functor and the same two lineators. -/
def toTensorCat (F : BimoduleFunctor k C M N D) : TensorCat.BimoduleFunctor k C D M N where
  toFunctor := F.functor
  leftLinear := F.leftLinear
  rightLinear := F.rightLinear
  isRightExactLinear := by
    obtain ⟨h₁, h₂, h₃⟩ := F.isRightExactLinear
    exact ⟨h₁, h₂, h₃⟩
  middle c m d := bimoduleFunctor_middle F c m d

/-- A bimodule functor of `TensorCat.BimoduleFunctor`, as a bimodule functor of this file. -/
def ofTensorCat (G : TensorCat.BimoduleFunctor k C D M N) : BimoduleFunctor k C M N D where
  functor := G.toFunctor
  leftLinear := G.leftLinear
  rightLinear := G.rightLinear
  isRightExactLinear :=
    ⟨G.isRightExactLinear.1, G.isRightExactLinear.2.1, G.isRightExactLinear.2.2⟩
  μ_middleAssoc c m d := by
    have h := G.middle c m d
    rw [← cancel_mono (δₗ G.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ G.toFunctor m d),
      ← cancel_epi (δᵣ G.toFunctor (c ⊙ₗ m) d ≫ δₗ G.toFunctor c m ⊵ᵣ d)]
    simp only [Category.assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, Functor.LeftLinear.δₗ_comp_μₗ,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      Functor.RightLinear.δᵣ_comp_μᵣ_assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    exact h

/-- The bimodule functors of this file and those of `TensorCat.BimoduleFunctor` are the same:
the two passages are inverse to each other. -/
def equivTensorCat : BimoduleFunctor k C M N D ≃ TensorCat.BimoduleFunctor k C D M N where
  toFun := toTensorCat
  invFun := ofTensorCat
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection with `TensorCat.BimoduleFunctor` keeps the underlying functor. -/
theorem equivTensorCat_toFunctor (F : BimoduleFunctor k C M N D) :
    (equivTensorCat F).toFunctor = F.functor :=
  rfl

end Link

/-! ### Module transformations -/

section Transformation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]

/-- A left module transformation in the source's form: `f_{c,m} ≫ (c ⊙ η_m) = η_{c ⊙ m} ≫ g_{c,m}`
for the structure morphisms `f = δₗ F`, `g = δₗ G`. -/
theorem isLeftLinear_iff_δₗ {F G : M ⥤ N} [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [F.LeftLinear C] [G.LeftLinear C] (η : F ⟶ G) :
    NatTrans.IsLeftLinear C η ↔
      ∀ (c : C) (m : M), δₗ F c m ≫ c ⊴ₗ η.app m = η.app (c ⊙ₗ m) ≫ δₗ G c m := by
  refine forall_congr' fun c => forall_congr' fun m => ⟨fun h => ?_, fun h => ?_⟩
  · calc δₗ F c m ≫ c ⊴ₗ η.app m
          = δₗ F c m ≫ (c ⊴ₗ η.app m ≫ μₗ G c m) ≫ δₗ G c m := by
            rw [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]
      _ = δₗ F c m ≫ (μₗ F c m ≫ η.app (c ⊙ₗ m)) ≫ δₗ G c m := by rw [h]
      _ = η.app (c ⊙ₗ m) ≫ δₗ G c m := by
            rw [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc]
  · calc c ⊴ₗ η.app m ≫ μₗ G c m
          = μₗ F c m ≫ (δₗ F c m ≫ c ⊴ₗ η.app m) ≫ μₗ G c m := by
            rw [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc]
      _ = μₗ F c m ≫ (η.app (c ⊙ₗ m) ≫ δₗ G c m) ≫ μₗ G c m := by rw [h]
      _ = μₗ F c m ≫ η.app (c ⊙ₗ m) := by
            rw [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]

/-- A right module transformation in the source's form. -/
theorem isRightLinear_iff_δᵣ {F G : M ⥤ N} [MonoidalRightAction C M] [MonoidalRightAction C N]
    [F.RightLinear C] [G.RightLinear C] (η : F ⟶ G) :
    NatTrans.IsRightLinear C η ↔
      ∀ (m : M) (c : C), δᵣ F m c ≫ η.app m ⊵ᵣ c = η.app (m ⊙ᵣ c) ≫ δᵣ G m c := by
  refine forall_congr' fun m => forall_congr' fun c => ⟨fun h => ?_, fun h => ?_⟩
  · calc δᵣ F m c ≫ η.app m ⊵ᵣ c
          = δᵣ F m c ≫ (η.app m ⊵ᵣ c ≫ μᵣ G m c) ≫ δᵣ G m c := by
            rw [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ, Category.comp_id]
      _ = δᵣ F m c ≫ (μᵣ F m c ≫ η.app (m ⊙ᵣ c)) ≫ δᵣ G m c := by rw [h]
      _ = η.app (m ⊙ᵣ c) ≫ δᵣ G m c := by
            rw [Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]
  · calc η.app m ⊵ᵣ c ≫ μᵣ G m c
          = μᵣ F m c ≫ (δᵣ F m c ≫ η.app m ⊵ᵣ c) ≫ μᵣ G m c := by
            rw [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ_assoc]
      _ = μᵣ F m c ≫ (η.app (m ⊙ᵣ c) ≫ δᵣ G m c) ≫ μᵣ G m c := by rw [h]
      _ = μᵣ F m c ≫ η.app (m ⊙ᵣ c) := by
            rw [Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]

/-- The identity transformation of a lax left linear functor is a left module transformation. -/
theorem isLeftLinear_id [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : M ⥤ N)
    [F.LaxLeftLinear C] : NatTrans.IsLeftLinear C (𝟙 F) := fun c m => by
  simp only [NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
    Category.comp_id]

/-- Left module transformations compose. -/
theorem isLeftLinear_comp [MonoidalLeftAction C M] [MonoidalLeftAction C N] {F G H : M ⥤ N}
    [F.LaxLeftLinear C] [G.LaxLeftLinear C] [H.LaxLeftLinear C] {α : F ⟶ G} {β : G ⟶ H}
    (hα : NatTrans.IsLeftLinear C α) (hβ : NatTrans.IsLeftLinear C β) :
    NatTrans.IsLeftLinear C (α ≫ β) := fun c m => by
  rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, hβ c m, reassoc_of% (hα c m)]

/-- The identity transformation of a lax right linear functor is a right module transformation. -/
theorem isRightLinear_id [MonoidalRightAction C M] [MonoidalRightAction C N] (F : M ⥤ N)
    [F.LaxRightLinear C] : NatTrans.IsRightLinear C (𝟙 F) := fun m c => by
  simp only [NatTrans.id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
    Category.comp_id]

/-- Right module transformations compose. -/
theorem isRightLinear_comp [MonoidalRightAction C M] [MonoidalRightAction C N] {F G H : M ⥤ N}
    [F.LaxRightLinear C] [G.LaxRightLinear C] [H.LaxRightLinear C] {α : F ⟶ G} {β : G ⟶ H}
    (hα : NatTrans.IsRightLinear C α) (hβ : NatTrans.IsRightLinear C β) :
    NatTrans.IsRightLinear C (α ≫ β) := fun m c => by
  rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, hβ m c, reassoc_of% (hα m c)]

end Transformation

/-! ### Finite module categories -/

section FiniteModule

/-- In a braided right rigid monoidal category, `c ⊗ −` preserves finite colimits: through the
braiding `c` has a left dual, and `c ⊗ −` is a left adjoint. -/
theorem preservesFiniteColimits_tensorLeft (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (c : C) :
    PreservesFiniteColimits (tensorLeft c) := by
  let _ : HasLeftDual c := BraidedCategory.hasLeftDualOfHasRightDual
  have := (tensorLeftAdjunction (ᘁc) c).leftAdjoint_preservesColimits
  infer_instance

/-- A braided right rigid `k`-linear monoidal category whose underlying category is finite
abelian is a finite left module category over itself. -/
theorem isFiniteLeftModuleCategory_self (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] (h : IsFiniteAbelian k C) :
    IsFiniteLeftModuleCategory k C C :=
  { toIsFiniteAbelian := h
    add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
    smul_actionHomLeft := by intro c _ _ f m; exact MonoidalLinear.smul_whiskerRight c f m
    actionHomRight_add := by intro _ _ _ f g; exact MonoidalPreadditive.whiskerLeft_add f g
    actionHomRight_smul := by intro c a _ _ f; exact MonoidalLinear.whiskerLeft_smul a c f
    preservesFiniteColimits_actionLeft := fun c => preservesFiniteColimits_tensorLeft C c
    preservesFiniteColimits_actionRight := fun m =>
      have := preservesFiniteColimits_tensorLeft C m
      preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight m) }

/-- A braided right rigid `k`-linear monoidal category whose underlying category is finite
abelian is a finite right module category over itself. -/
theorem isFiniteRightModuleCategory_self (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] (h : IsFiniteAbelian k C) :
    IsFiniteRightModuleCategory k C C :=
  { toIsFiniteAbelian := h
    add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
    smul_actionHomLeft := by intro c _ _ f a; exact MonoidalLinear.smul_whiskerRight c f a
    actionHomRight_add := by intro _ _ _ f g; exact MonoidalPreadditive.whiskerLeft_add f g
    actionHomRight_smul := by intro c m _ _ f; exact MonoidalLinear.whiskerLeft_smul m c f
    preservesFiniteColimits_actionRight := fun c =>
      have := preservesFiniteColimits_tensorLeft C c
      preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c)
    preservesFiniteColimits_actionLeft := fun m => preservesFiniteColimits_tensorLeft C m }

/-- `Rep_ℚ(ℤ/2)` is a finite left module category over itself. -/
theorem isFiniteLeftModuleCategory_repRat :
    IsFiniteLeftModuleCategory ℚ (FDRep ℚ G2) (FDRep ℚ G2) :=
  isFiniteLeftModuleCategory_self ℚ (FDRep ℚ G2) isFiniteAbelian

/-- `Rep_ℚ(ℤ/2)` is a finite right module category over itself. -/
theorem isFiniteRightModuleCategory_repRat :
    IsFiniteRightModuleCategory ℚ (FDRep ℚ G2) (FDRep ℚ G2) :=
  isFiniteRightModuleCategory_self ℚ (FDRep ℚ G2) isFiniteAbelian

/-- `Rep_{𝔽₂}(ℤ/2)`, which is not semisimple, is a finite left module category over itself. -/
theorem isFiniteLeftModuleCategory_repTwo :
    IsFiniteLeftModuleCategory (ZMod 2) (FDRep (ZMod 2) G2) (FDRep (ZMod 2) G2) :=
  isFiniteLeftModuleCategory_self (ZMod 2) (FDRep (ZMod 2) G2) isFiniteAbelian_two

/-- `Rep_{𝔽₂}(ℤ/2)` is a finite right module category over itself. -/
theorem isFiniteRightModuleCategory_repTwo :
    IsFiniteRightModuleCategory (ZMod 2) (FDRep (ZMod 2) G2) (FDRep (ZMod 2) G2) :=
  isFiniteRightModuleCategory_self (ZMod 2) (FDRep (ZMod 2) G2) isFiniteAbelian_two

/-- The source's example: the finite-dimensional rational vector spaces, acting on themselves
by the tensor product, are a finite left module category, the regular left module. -/
theorem isFiniteLeftModuleCategory_fgModuleCat :
    IsFiniteLeftModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  isFiniteLeftModuleCategory_self ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.isFiniteAbelian ℚ)

/-- The source's example: the finite-dimensional rational vector spaces, acting on themselves
on the right by the tensor product, are a finite right module category. -/
theorem isFiniteRightModuleCategory_fgModuleCat :
    IsFiniteRightModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  isFiniteRightModuleCategory_self ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.isFiniteAbelian ℚ)

/-- The category of all vector spaces over `k` is not finite: a morphism space can have infinite
dimension. -/
theorem not_isFiniteAbelian_moduleCat (k : Type u) [Field k] :
    ¬ IsFiniteAbelian k (ModuleCat.{u} k) := by
  intro h
  have := h.finiteDimensional_hom (ModuleCat.of k k) (ModuleCat.of k (ℕ →₀ k))
  have e : (ModuleCat.of k k ⟶ ModuleCat.of k (ℕ →₀ k)) ≃ₗ[k] (ℕ →₀ k) :=
    (ModuleCat.homLinearEquiv (S := k)).trans (LinearMap.ringLmapEquivSelf k k (ℕ →₀ k))
  have : FiniteDimensional k (ℕ →₀ k) := LinearEquiv.finiteDimensional e
  have h2 := Module.rank_lt_aleph0 k (ℕ →₀ k)
  simp at h2

/-- All vector spaces over `k`, acted on by themselves, are not a finite left module category:
the underlying category is not finite. -/
theorem not_isFiniteLeftModuleCategory_moduleCat (k : Type u) [Field k] :
    ¬ IsFiniteLeftModuleCategory k (ModuleCat.{u} k) (ModuleCat.{u} k) := fun h =>
  not_isFiniteAbelian_moduleCat k h.toIsFiniteAbelian

/-- All vector spaces over `k` are not a finite right module category over themselves. -/
theorem not_isFiniteRightModuleCategory_moduleCat (k : Type u) [Field k] :
    ¬ IsFiniteRightModuleCategory k (ModuleCat.{u} k) (ModuleCat.{u} k) := fun h =>
  not_isFiniteAbelian_moduleCat k h.toIsFiniteAbelian

/-- Let the scalars act on the morphisms of a linear category with duals through a field
endomorphism `σ` that moves the scalar `a`. The tensor product is then an action of the new linear
category on the old one, from either side, that is right exact in both variables but not linear. -/
theorem exists_exact_action (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] (h₀ : 𝟙 (𝟙_ C) ≠ 0) (σ : k →+* k) (a : k)
    (ha : σ a ≠ a) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : MonoidalCategory D) (_ : Preadditive D)
      (_ : Linear k D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D)
      (_ : MonoidalLeftAction D C) (_ : MonoidalRightAction D C),
      ((∀ d : D, PreservesFiniteColimits (MonoidalLeftAction.actionLeft C d)) ∧
        (∀ c : C, PreservesFiniteColimits (MonoidalLeftAction.actionRight D c)) ∧
          ¬ IsFiniteLeftModuleCategory k D C) ∧
      (∀ d : D, PreservesFiniteColimits (MonoidalRightAction.actionRight C d)) ∧
        (∀ c : C, PreservesFiniteColimits (MonoidalRightAction.actionLeft D c)) ∧
          ¬ IsFiniteRightModuleCategory k D C := by
  have hr (c : C) : PreservesFiniteColimits (tensorRight c) :=
    have := preservesFiniteColimits_tensorLeft C c
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c)
  have h₁ : σ a • 𝟙 (𝟙_ C ⊗ 𝟙_ C) ≠ a • 𝟙 (𝟙_ C ⊗ 𝟙_ C) := fun h => by
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right (sub_ne_zero.2 ha)] at h
    refine h₀ ?_
    rw [← cancel_epi (λ_ (𝟙_ C)).hom, Category.comp_id, comp_zero, ← Category.id_comp (λ_ _).hom, h,
      zero_comp]
  refine ⟨C, inferInstance, inferInstance, inferInstance,
    { homModule := fun X Y => Module.compHom (X ⟶ Y) σ
      smul_comp := fun X Y Z a f g => Linear.smul_comp X Y Z (σ a) f g
      comp_smul := fun X Y Z f a g => Linear.comp_smul X Y Z f (σ a) g }, inferInstance,
    @MonoidalLinear.mk k _ C _ _ (_) _ _
      (fun X _ _ a f => MonoidalLinear.whiskerLeft_smul X (σ a) f)
      (fun a _ _ f X => MonoidalLinear.smul_whiskerRight (σ a) f X),
    inferInstance, inferInstance,
    ⟨preservesFiniteColimits_tensorLeft C, hr, fun h => h₁ ?_⟩,
    hr, preservesFiniteColimits_tensorLeft C, fun h => h₁ ?_⟩
  · have h₂ : (σ a • 𝟙 (𝟙_ C)) ▷ 𝟙_ C = a • (𝟙 (𝟙_ C) ▷ 𝟙_ C) :=
      h.toIsLinearLeftAction.smul_actionHomLeft a (𝟙 (𝟙_ C)) (𝟙_ C)
    rwa [MonoidalLinear.smul_whiskerRight, id_whiskerRight] at h₂
  · have h₂ : 𝟙_ C ◁ (σ a • 𝟙 (𝟙_ C)) = a • (𝟙_ C ◁ 𝟙 (𝟙_ C)) :=
      h.toIsLinearRightAction.actionHomRight_smul a (𝟙_ C) (𝟙 (𝟙_ C))
    rwa [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id] at h₂

/-- Let the complex numbers act on the linear maps through complex conjugation. The tensor product
is then an action on the finite-dimensional complex vector spaces that is right exact in both
variables, but these are no finite module category: the action is not linear. -/
theorem exists_exact_not_isFiniteModuleCategory :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : MonoidalCategory D) (_ : Preadditive D)
      (_ : Linear ℂ D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : MonoidalLeftAction D (FGModuleCat.{0} ℂ))
      (_ : MonoidalRightAction D (FGModuleCat.{0} ℂ)),
      ((∀ d : D, PreservesFiniteColimits
          (MonoidalLeftAction.actionLeft (FGModuleCat.{0} ℂ) d)) ∧
        (∀ c : FGModuleCat.{0} ℂ, PreservesFiniteColimits (MonoidalLeftAction.actionRight D c)) ∧
          ¬ IsFiniteLeftModuleCategory ℂ D (FGModuleCat.{0} ℂ)) ∧
      (∀ d : D, PreservesFiniteColimits
          (MonoidalRightAction.actionRight (FGModuleCat.{0} ℂ) d)) ∧
        (∀ c : FGModuleCat.{0} ℂ, PreservesFiniteColimits (MonoidalRightAction.actionLeft D c)) ∧
          ¬ IsFiniteRightModuleCategory ℂ D (FGModuleCat.{0} ℂ) :=
  exists_exact_action ℂ (FGModuleCat.{0} ℂ)
    (fun h => one_ne_zero (α := ℂ) (congrArg (fun f => f.hom.hom (1 : ℂ)) h))
    (starRingEnd ℂ) Complex.I (by norm_num [Complex.ext_iff])

section Fields

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M]

/-- In a finite left module category the action is right exact in the module variable. -/
theorem isFiniteLeftModuleCategory_mk_actionLeft [MonoidalLeftAction C M] [IsFiniteAbelian k M]
    [IsLinearLeftAction k C M]
    (h₁ : ∀ c : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c))
    (h₂ : ∀ m : M, PreservesFiniteColimits (MonoidalLeftAction.actionRight C m)) (c : C) :
    (IsFiniteLeftModuleCategory.mk (k := k) h₁ h₂).preservesFiniteColimits_actionLeft c = h₁ c :=
  rfl

/-- In a finite right module category the action is right exact in the module variable. -/
theorem isFiniteRightModuleCategory_mk_actionRight [MonoidalRightAction C M]
    [IsFiniteAbelian k M] [IsLinearRightAction k C M]
    (h₁ : ∀ c : C, PreservesFiniteColimits (MonoidalRightAction.actionRight M c))
    (h₂ : ∀ m : M, PreservesFiniteColimits (MonoidalRightAction.actionLeft C m)) (c : C) :
    (IsFiniteRightModuleCategory.mk (k := k) h₁ h₂).preservesFiniteColimits_actionRight c = h₁ c :=
  rfl

end Fields

/-- In the regular left module `Rep_ℚ(ℤ/2)` the sign representation moves the unit to an object
not isomorphic to it. -/
theorem not_nonempty_iso_sign_actLeft_unit :
    ¬ Nonempty ((sign ⊙ₗ 𝟙_ (FDRep ℚ G2)) ≅ 𝟙_ (FDRep ℚ G2)) := fun ⟨e⟩ =>
  not_nonempty_iso_sign_unit ⟨(ρ_ sign).symm ≪≫ e⟩

/-- In the regular right module `Rep_ℚ(ℤ/2)` the sign representation moves the unit to an object
not isomorphic to it. -/
theorem not_nonempty_iso_unit_actRight_sign :
    ¬ Nonempty ((𝟙_ (FDRep ℚ G2) ⊙ᵣ sign) ≅ 𝟙_ (FDRep ℚ G2)) := fun ⟨e⟩ =>
  not_nonempty_iso_sign_unit ⟨(λ_ sign).symm ≪≫ e⟩

/-- The regular action of `Rep_{𝔽₂}(ℤ/2)` is right exact where this is not automatic: `c ⊙ₗ −`
sends the non-split epimorphism from the free cover of the unit to an epimorphism. -/
theorem epi_actionLeft_coverπ_unit (c : FDRep (ZMod 2) G2) :
    Epi ((MonoidalLeftAction.actionLeft (FDRep (ZMod 2) G2) c).map
        (coverπ (𝟙_ (FDRep (ZMod 2) G2)))) ∧
      ¬ ∃ s, s ≫ coverπ (𝟙_ (FDRep (ZMod 2) G2)) = 𝟙 _ := by
  have := epi_coverπ (𝟙_ (FDRep (ZMod 2) G2))
  have := isFiniteLeftModuleCategory_repTwo.preservesFiniteColimits_actionLeft c
  refine ⟨inferInstance, fun ⟨s, hs⟩ => not_projective_unit_two ?_⟩
  have := projective_cover (𝟙_ (FDRep (ZMod 2) G2))
  exact ⟨fun f e _ => ⟨s ≫ Projective.factorThru (coverπ _ ≫ f) e, by
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hs, Category.id_comp]⟩⟩

end FiniteModule

/-! ### A finite module category whose action is not exact -/

section DualNumber

variable (k : Type u) [Field k]

/-- The dual numbers over a field are a Noetherian ring. -/
theorem isNoetherianRing_dualNumber : IsNoetherianRing (DualNumber k) :=
  have := TensorCat.FiniteModules.finite_dualNumber k
  IsNoetherianRing.of_finite k (DualNumber k)

/-- The tensor product of finitely generated modules over a commutative `k`-algebra is `k`-linear
on morphisms. -/
theorem monoidalLinear_fgModuleCat (A : Type u) [CommRing A] [Algebra k A] :
    MonoidalLinear k (FGModuleCat.{u} A) where
  whiskerLeft_smul X _ _ r f :=
    MonoidalLinear.whiskerLeft_smul (R := A) X (algebraMap k A r) f
  smul_whiskerRight r _ _ f X :=
    MonoidalLinear.smul_whiskerRight (R := A) (algebraMap k A r) f X

attribute [local instance] isNoetherianRing_dualNumber monoidalLinear_fgModuleCat

/-- The finitely generated modules over the dual numbers are a finite abelian category. -/
theorem isFiniteAbelian_dualNumber :
    IsFiniteAbelian k (FGModuleCat.{u} (DualNumber k)) := by
  classical
  have h := TensorCat.FiniteModules.isFiniteAbelian_dualNumber k
  obtain ⟨n, S, -, hS⟩ := h.finite_simples
  exact
    { finiteDimensional_hom := h.finite_hom
      isFiniteLengthObject := fun X =>
        have hX := (TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
          (h.hasFiniteLength X)
        ⟨hX.1, hX.2⟩
      enoughProjectives := h.enoughProjectives
      exists_finset_simple := ⟨Finset.univ.image S, fun X hX => by
        obtain ⟨i, hi⟩ := hS X hX
        exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩⟩ }

/-- Tensoring finitely generated modules over a commutative ring preserves finite colimits. -/
theorem preservesFiniteColimits_tensorLeft_fgModuleCat (A : Type u) [CommRing A]
    (X : FGModuleCat.{u} A) : PreservesFiniteColimits (tensorLeft X) := by
  let F := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft (F.obj X)) :=
    (ihom.adjunction (F.obj X)).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (tensorLeft (F.obj X)) := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteColimits (tensorLeft X ⋙ F) :=
    comp_preservesFiniteColimits F (tensorLeft (F.obj X))
  exact preservesFiniteColimits_of_reflects_of_preserves _ F

/-- The finitely generated modules over the dual numbers `k[ε]`, acting on themselves by the tensor
product over `k[ε]` from either side, are a finite left and a finite right module category. -/
theorem isFiniteModuleCategory_dualNumber :
    IsFiniteLeftModuleCategory k (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k)) ∧
      IsFiniteRightModuleCategory k (FGModuleCat.{u} (DualNumber k))
        (FGModuleCat.{u} (DualNumber k)) := by
  have hl := preservesFiniteColimits_tensorLeft_fgModuleCat (DualNumber k)
  have hr (c : FGModuleCat.{u} (DualNumber k)) : PreservesFiniteColimits (tensorRight c) :=
    have := hl c
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c)
  exact ⟨
    { toIsFiniteAbelian := isFiniteAbelian_dualNumber k
      add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
      smul_actionHomLeft := by intro c _ _ f m; exact MonoidalLinear.smul_whiskerRight c f m
      actionHomRight_add := by intro _ _ _ f g; exact MonoidalPreadditive.whiskerLeft_add f g
      actionHomRight_smul := by intro c a _ _ f; exact MonoidalLinear.whiskerLeft_smul a c f
      preservesFiniteColimits_actionLeft := hl
      preservesFiniteColimits_actionRight := hr },
    { toIsFiniteAbelian := isFiniteAbelian_dualNumber k
      add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
      smul_actionHomLeft := by intro c _ _ f a; exact MonoidalLinear.smul_whiskerRight c f a
      actionHomRight_add := by intro _ _ _ f g; exact MonoidalPreadditive.whiskerLeft_add f g
      actionHomRight_smul := by intro c m _ _ f; exact MonoidalLinear.whiskerLeft_smul m c f
      preservesFiniteColimits_actionRight := hr
      preservesFiniteColimits_actionLeft := hl }⟩

/-- The action of the previous example is right exact in each variable, as the notion asks, and not
exact: tensoring with some finitely generated module over `k[ε]`, on the left or on the right, does
not preserve finite limits. -/
theorem exists_not_preservesFiniteLimits_dualNumber :
    ∃ c : FGModuleCat.{u} (DualNumber k),
      ¬ PreservesFiniteLimits (MonoidalLeftAction.actionLeft (FGModuleCat.{u} (DualNumber k)) c) ∧
      ¬ PreservesFiniteLimits
        (MonoidalRightAction.actionRight (FGModuleCat.{u} (DualNumber k)) c) := by
  have hl := preservesFiniteColimits_tensorLeft_fgModuleCat (DualNumber k)
  have hr (c : FGModuleCat.{u} (DualNumber k)) : PreservesFiniteColimits (tensorRight c) :=
    have := hl c
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c)
  suffices h : ∃ c : FGModuleCat.{u} (DualNumber k), ¬ PreservesFiniteLimits (tensorRight c) by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, fun h => hc ?_, hc⟩
    have : PreservesFiniteLimits (tensorLeft c) := h
    exact preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c)
  by_contra! h
  have hm (X : FGModuleCat.{u} (DualNumber k)) : (tensorRight X).PreservesMonomorphisms :=
    have := h X
    preservesMonomorphisms_of_preservesLimitsOfShape (tensorRight X)
  have h0 : TensorCat.FiniteModules.mulRight (DualNumber.eps : DualNumber k) = 0 :=
    TensorCat.eq_zero_of_comp_self_eq_zero_unit hl hr hm _
      ((TensorCat.FiniteModules.mulRight_mul _ _).symm.trans (by
        rw [DualNumber.eps_mul_eps, TensorCat.FiniteModules.mulRight_zero]))
  have h1 := congrArg (fun f : FGModuleCat.of (DualNumber k) (DualNumber k) ⟶
    FGModuleCat.of (DualNumber k) (DualNumber k) => f.hom.hom (1 : DualNumber k)) h0
  have h2 : (DualNumber.eps : DualNumber k) = 0 := (one_smul _ _).symm.trans h1
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h2 : (1 : k) = 0)

/-- A module functor need not be exact: on the finitely generated modules over the dual numbers,
tensoring with a suitable module is a left and a right module functor, right exact and not left
exact. -/
theorem exists_moduleFunctor_not_preservesFiniteLimits :
    ∃ c : FGModuleCat.{u} (DualNumber k), ¬ PreservesFiniteLimits (tensorLeft c) ∧
      (∃ F : LeftModuleFunctor k (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k))
          (FGModuleCat.{u} (DualNumber k)), F.functor = tensorLeft c) ∧
        ∃ F : RightModuleFunctor k (FGModuleCat.{u} (DualNumber k))
            (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k)),
          F.functor = tensorLeft c := by
  obtain ⟨c, hc, -⟩ := exists_not_preservesFiniteLimits_dualNumber k
  have h : (tensorLeft c).IsRightExactLinear k :=
    ⟨⟨fun {_ _ f g} => MonoidalPreadditive.whiskerLeft_add f g⟩,
      ⟨fun f a => MonoidalLinear.whiskerLeft_smul c a f⟩,
      preservesFiniteColimits_tensorLeft_fgModuleCat (DualNumber k) c⟩
  exact ⟨c, hc, ⟨@LeftModuleFunctor.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tensorLeftLeftLinear c) h,
    rfl⟩, ⟨@RightModuleFunctor.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tensorLeftRightLinear c) h, rfl⟩⟩

end DualNumber

/-! ### A linear functor with a module structure that is not right exact -/

section PolyUnit

open Polynomial

/-- The variable `X` is an epimorphism of the one-object category `PolyUnit` whose endomorphisms
are the rational polynomials. -/
theorem epi_varX : Epi PolyUnit.varX :=
  ⟨fun g h e => mul_left_cancel₀ (M₀ := ℚ[X]) X_ne_zero
    (show X * PolyUnit.toPoly g = X * PolyUnit.toPoly h from e)⟩

/-- `PolyUnit` acts on itself and on rational vector spaces, a polynomial `p` acting as the scalar
`p(0)`. The functor `p ↦ p(0)` from `PolyUnit` to vector spaces is linear and commutes with the
two actions, but it sends the epimorphism `X` to zero: it is not right exact, and no left module
functor has it as underlying functor. -/
theorem not_exists_leftModuleFunctor_actionRight_polyUnit :
    ¬ ∃ F : LeftModuleFunctor ℚ PolyUnit PolyUnit (ModuleCat.{0} ℚ),
      F.functor = actionRight PolyUnit (𝟙_ (ModuleCat.{0} ℚ)) := by
  rintro ⟨F, hF⟩
  obtain ⟨_, _, h⟩ := F.isRightExactLinear
  have h' : PreservesFiniteColimits (actionRight PolyUnit (𝟙_ (ModuleCat.{0} ℚ))) := hF ▸ h
  have : (actionRight PolyUnit (𝟙_ (ModuleCat.{0} ℚ))).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have hepi : Epi ((actionRight PolyUnit (𝟙_ (ModuleCat.{0} ℚ))).map PolyUnit.varX) := by
    have := epi_varX
    infer_instance
  have h0 : (actionRight PolyUnit (𝟙_ (ModuleCat.{0} ℚ))).map PolyUnit.varX = 0 :=
    PolyUnit.actionHomLeft_varX _ _
  rw [h0] at hepi
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).1 hepi (1 : ℚ)
  simp at hx
  exact zero_ne_one (α := ℚ) hx

/-- The mirror statement for the right actions of `PolyUnit`: the linear functor `p ↦ p(0)` commutes
with them, it sends the epimorphism `X` to zero, and no right module functor has it as underlying
functor. -/
theorem not_exists_rightModuleFunctor_actionLeft_polyUnit :
    ¬ ∃ F : RightModuleFunctor ℚ PolyUnit PolyUnit (ModuleCat.{0} ℚ),
      F.functor = MonoidalRightAction.actionLeft PolyUnit (𝟙_ (ModuleCat.{0} ℚ)) := by
  rintro ⟨F, hF⟩
  obtain ⟨_, _, h⟩ := F.isRightExactLinear
  have h' : PreservesFiniteColimits
      (MonoidalRightAction.actionLeft PolyUnit (𝟙_ (ModuleCat.{0} ℚ))) := hF ▸ h
  have : (MonoidalRightAction.actionLeft PolyUnit
      (𝟙_ (ModuleCat.{0} ℚ))).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have hepi : Epi ((MonoidalRightAction.actionLeft PolyUnit (𝟙_ (ModuleCat.{0} ℚ))).map
      PolyUnit.varX) := by
    have := epi_varX
    infer_instance
  have h0 : (MonoidalRightAction.actionLeft PolyUnit (𝟙_ (ModuleCat.{0} ℚ))).map
      PolyUnit.varX = 0 :=
    PolyUnit.actionHomRight_varX _ _
  rw [h0] at hepi
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).1 hepi (1 : ℚ)
  simp at hx
  exact zero_ne_one (α := ℚ) hx

/-- The action of `PolyUnit` on the finite-dimensional rational vector spaces, a polynomial `p`
acting as the scalar `p(0)`, has every property of a finite left module category but one: the
vector spaces are a finite category, the action is bilinear, and it is right exact in the vector
space. -/
theorem polyUnit_leftAction_fgModuleCat :
    IsFiniteAbelian ℚ (FGModuleCat.{0} ℚ) ∧ IsLinearLeftAction ℚ PolyUnit (FGModuleCat.{0} ℚ) ∧
      ∀ c : PolyUnit,
        PreservesFiniteColimits (MonoidalLeftAction.actionLeft (FGModuleCat.{0} ℚ) c) :=
  ⟨FGModuleCat.isFiniteAbelian ℚ, inferInstance, fun _ => inferInstance⟩

/-- The action of `PolyUnit` on the finite-dimensional rational vector spaces is not right exact
in the variable from `PolyUnit`: the epimorphism `X` acts as zero on the line. So the vector
spaces are not a finite left module category over `PolyUnit`, although the action is right exact
in the other variable. -/
theorem not_isFiniteLeftModuleCategory_polyUnit :
    ¬ IsFiniteLeftModuleCategory ℚ PolyUnit (FGModuleCat.{0} ℚ) := by
  intro h
  have h' := h.preservesFiniteColimits_actionRight (𝟙_ (FGModuleCat.{0} ℚ))
  have : (MonoidalLeftAction.actionRight PolyUnit
      (𝟙_ (FGModuleCat.{0} ℚ))).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have hepi : Epi ((MonoidalLeftAction.actionRight PolyUnit (𝟙_ (FGModuleCat.{0} ℚ))).map
      PolyUnit.varX) := by
    have := epi_varX
    infer_instance
  have h0 : (MonoidalLeftAction.actionRight PolyUnit (𝟙_ (FGModuleCat.{0} ℚ))).map
      PolyUnit.varX = 0 :=
    PolyUnit.actionHomLeft_varX _ _
  rw [h0] at hepi
  have hepi' : Epi (0 : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) := hepi
  have h1 : 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = 0 :=
    (IsZero.of_epi_zero (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))).eq_of_src _ _
  have h2 := congrArg (fun f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) =>
    f.hom.hom (1 : ℚ)) h1
  exact one_ne_zero (α := ℚ) h2

/-- The right action of `PolyUnit` on the finite-dimensional rational vector spaces through the
scalars `p(0)` is bilinear and right exact in the vector space, on a finite category. -/
theorem polyUnit_rightAction_fgModuleCat :
    IsFiniteAbelian ℚ (FGModuleCat.{0} ℚ) ∧ IsLinearRightAction ℚ PolyUnit (FGModuleCat.{0} ℚ) ∧
      ∀ c : PolyUnit,
        PreservesFiniteColimits (MonoidalRightAction.actionRight (FGModuleCat.{0} ℚ) c) :=
  ⟨FGModuleCat.isFiniteAbelian ℚ, inferInstance, fun _ => inferInstance⟩

/-- The right action of `PolyUnit` on the finite-dimensional rational vector spaces is not right
exact in the variable from `PolyUnit`: the vector spaces are not a finite right module category
over `PolyUnit`. -/
theorem not_isFiniteRightModuleCategory_polyUnit :
    ¬ IsFiniteRightModuleCategory ℚ PolyUnit (FGModuleCat.{0} ℚ) := by
  intro h
  have h' := h.preservesFiniteColimits_actionLeft (𝟙_ (FGModuleCat.{0} ℚ))
  have : (MonoidalRightAction.actionLeft PolyUnit
      (𝟙_ (FGModuleCat.{0} ℚ))).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have hepi : Epi ((MonoidalRightAction.actionLeft PolyUnit (𝟙_ (FGModuleCat.{0} ℚ))).map
      PolyUnit.varX) := by
    have := epi_varX
    infer_instance
  have h0 : (MonoidalRightAction.actionLeft PolyUnit (𝟙_ (FGModuleCat.{0} ℚ))).map
      PolyUnit.varX = 0 :=
    PolyUnit.actionHomRight_varX _ _
  rw [h0] at hepi
  have hepi' : Epi (0 : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) := hepi
  have h1 : 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = 0 :=
    (IsZero.of_epi_zero (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))).eq_of_src _ _
  have h2 := congrArg (fun f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) =>
    f.hom.hom (1 : ℚ)) h1
  exact one_ne_zero (α := ℚ) h2

end PolyUnit

/-! ### Module transformations: examples and non-examples -/

section VectTransformation

variable (k : Type u) [Field k]

/-- The transformation `− ⊗ f` between the left module functors `− ⊗ V` and `− ⊗ W` of the
regular module of vector spaces, for a linear map `f : V ⟶ W`. -/
noncomputable def tensorRightMap {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    (tensorRightLeftModuleFunctor k V).functor ⟶ (tensorRightLeftModuleFunctor k W).functor :=
  (tensoringRight (ModuleCat.{u} k)).map f

theorem tensorRightMap_app {V W : ModuleCat.{u} k} (f : V ⟶ W) (m : ModuleCat.{u} k) :
    (tensorRightMap k f).app m = m ◁ f :=
  rfl

/-- `− ⊗ f` is a left module transformation from `− ⊗ V` to `− ⊗ W`. -/
theorem isLeftLinear_tensorRightMap {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    NatTrans.IsLeftLinear (ModuleCat.{u} k) (tensorRightMap k f) := by
  intro c m
  show c ◁ (m ◁ f) ≫ (α_ c m W).inv = (α_ c m V).inv ≫ (c ⊗ m) ◁ f
  simp

/-- The transformation `f ⊗ −` between the right module functors `V ⊗ −` and `W ⊗ −` of the
regular right module of vector spaces. -/
noncomputable def tensorLeftMap {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    (tensorLeftRightModuleFunctor k V).functor ⟶ (tensorLeftRightModuleFunctor k W).functor :=
  (tensoringLeft (ModuleCat.{u} k)).map f

theorem tensorLeftMap_app {V W : ModuleCat.{u} k} (f : V ⟶ W) (m : ModuleCat.{u} k) :
    (tensorLeftMap k f).app m = f ▷ m :=
  rfl

/-- `f ⊗ −` is a right module transformation from `V ⊗ −` to `W ⊗ −`. -/
theorem isRightLinear_tensorLeftMap {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    NatTrans.IsRightLinear (ModuleCat.{u} k) (tensorLeftMap k f) := by
  intro m c
  show (f ▷ m) ▷ c ≫ (α_ W m c).hom = (α_ V m c).hom ≫ f ▷ (m ⊗ c)
  simp

end VectTransformation

/-! ### Module structures twisted by automorphisms

In this section the discrete monoidal category on the group of automorphisms of an object `V` acts
trivially on both sides, and `V ⊗ −` carries the left structure `g ⊗ −` and the right structure
`d⁻¹ ⊗ −`. -/

section AutTwist

attribute [local instance] Discrete.trivialLeftAction Discrete.trivialRightAction
  Discrete.trivialBimoduleAction autLeftLinear autRightLinear

variable {X : Type u} [Category.{v} X] [MonoidalCategory X] (V : X)

/-- The group of automorphisms of `V` acts trivially on the monoidal category, and `V ⊗ −` commutes
with that action through `g ⊗ −`. For an endomorphism `h` of `V`, the transformation `h ⊗ −` of
`V ⊗ −` is a left module transformation exactly when `h` commutes with every automorphism. -/
theorem isLeftLinear_tensoringLeft_map_iff (h : V ⟶ V) :
    NatTrans.IsLeftLinear (Discrete (Aut V)) ((tensoringLeft X).map h) ↔
      ∀ g : Aut V, h ≫ g.hom = g.hom ≫ h := by
  constructor
  · intro H g
    apply eq_of_whiskerRight_unit_eq
    rw [comp_whiskerRight, comp_whiskerRight]
    exact H ⟨g⟩ (𝟙_ X)
  · intro H c m
    show h ▷ m ≫ c.as.hom ▷ m = c.as.hom ▷ m ≫ h ▷ m
    rw [← comp_whiskerRight, ← comp_whiskerRight, H c.as]

/-- With the right structure `d⁻¹ ⊗ −` on `V ⊗ −`, the transformation `h ⊗ −` is a right module
transformation exactly when `h` commutes with every automorphism of `V`. -/
theorem isRightLinear_tensoringLeft_map_iff (h : V ⟶ V) :
    NatTrans.IsRightLinear (Discrete (Aut V)) ((tensoringLeft X).map h) ↔
      ∀ g : Aut V, h ≫ g.hom = g.hom ≫ h := by
  constructor
  · intro H g
    apply eq_of_whiskerRight_unit_eq
    rw [comp_whiskerRight, comp_whiskerRight]
    exact H (𝟙_ X) ⟨g⁻¹⟩
  · intro H m c
    show h ▷ m ≫ c.as.inv ▷ m = c.as.inv ▷ m ≫ h ▷ m
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    exact congrArg (· ▷ m) (H c.as⁻¹)

open AutTwist

/-- On the rational plane, the change of sign of the second coordinate does not commute with the
exchange of the coordinates: the transformation it induces on `plane ⊗ −` is not a left module
transformation. -/
theorem not_isLeftLinear_tensoringLeft_map_flip :
    ¬ NatTrans.IsLeftLinear (Discrete (Aut plane))
      ((tensoringLeft (ModuleCat.{0} ℚ)).map AutTwist.flip.hom) := fun H =>
  flip_hom_comp_swap_hom_ne ((isLeftLinear_tensoringLeft_map_iff plane _).1 H swap)

/-- Nor is it a right module transformation. -/
theorem not_isRightLinear_tensoringLeft_map_flip :
    ¬ NatTrans.IsRightLinear (Discrete (Aut plane))
      ((tensoringLeft (ModuleCat.{0} ℚ)).map AutTwist.flip.hom) := fun H =>
  flip_hom_comp_swap_hom_ne ((isRightLinear_tensoringLeft_map_iff plane _).1 H swap)

/-- Multiplication by a scalar, zero included, commutes with every automorphism: it is a left
module transformation of `plane ⊗ −`. -/
theorem isLeftLinear_tensoringLeft_map_smul (r : ℚ) :
    NatTrans.IsLeftLinear (Discrete (Aut plane))
      ((tensoringLeft (ModuleCat.{0} ℚ)).map (r • 𝟙 plane)) :=
  (isLeftLinear_tensoringLeft_map_iff plane _).2 fun g => by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Multiplication by a scalar, zero included, is a right module transformation of `plane ⊗ −`. -/
theorem isRightLinear_tensoringLeft_map_smul (r : ℚ) :
    NatTrans.IsRightLinear (Discrete (Aut plane))
      ((tensoringLeft (ModuleCat.{0} ℚ)).map (r • 𝟙 plane)) :=
  (isRightLinear_tensoringLeft_map_iff plane _).2 fun g => by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

section

variable {k : Type w} [Field k] {G H : Type u₁} [Monoid G] [Monoid H]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- Between bimodules on which both categories act trivially, with identities as middle
associativity isomorphisms, the compatibility of a bimodule functor says that its left and right
structure isomorphisms commute. -/
theorem bimoduleFunctor_μₗ_comp_μᵣ_of_trivial
    (F : BimoduleFunctor k (Discrete G) M N (Discrete H)) (g : Discrete G) (m : M)
    (d : Discrete H) :
    μₗ F.functor g m ≫ μᵣ F.functor m d = μᵣ F.functor m d ≫ μₗ F.functor g m := by
  refine Eq.trans ?_ ((F.μ_middleAssoc g m d).trans ?_)
  · exact congrArg (μₗ F.functor g m ≫ ·)
      ((Category.comp_id (μᵣ F.functor m d)).symm.trans
        (congrArg (μᵣ F.functor m d ≫ ·) (F.functor.map_id m).symm))
  · exact Category.id_comp (μᵣ F.functor m d ≫ μₗ F.functor g m)

end

/-- `plane ⊗ −` with the left structure `g ⊗ −` and the right structure `d⁻¹ ⊗ −` is a left module
functor and a right module functor, but the two structures are not compatible: no bimodule functor
is isomorphic to it by an isomorphism that is a left and a right module transformation. -/
theorem not_exists_bimoduleFunctor_iso_tensorLeft_plane :
    ¬ ∃ F : BimoduleFunctor ℚ (Discrete (Aut plane)) (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
        (Discrete (Aut plane)),
      ∃ e : F.functor ≅ tensorLeft plane,
        NatTrans.IsLeftLinear (Discrete (Aut plane)) e.hom ∧
          NatTrans.IsRightLinear (Discrete (Aut plane)) e.hom := by
  rintro ⟨F, e, hL, hR⟩
  have h₁ : e.hom.app (𝟙_ _) ≫ swap.hom ▷ 𝟙_ _ =
      μₗ F.functor (Discrete.mk swap) (𝟙_ _) ≫ e.hom.app (𝟙_ _) :=
    hL (Discrete.mk swap) (𝟙_ _)
  have h₂ : e.hom.app (𝟙_ _) ≫ AutTwist.flip.hom ▷ 𝟙_ _ =
      μᵣ F.functor (𝟙_ _) (Discrete.mk AutTwist.flip⁻¹) ≫ e.hom.app (𝟙_ _) :=
    hR (𝟙_ _) (Discrete.mk AutTwist.flip⁻¹)
  have h₃ := bimoduleFunctor_μₗ_comp_μᵣ_of_trivial F (Discrete.mk swap) (𝟙_ _)
    (Discrete.mk AutTwist.flip⁻¹)
  refine flip_hom_comp_swap_hom_ne (eq_of_whiskerRight_unit_eq ?_)
  rw [comp_whiskerRight, comp_whiskerRight, ← cancel_epi (e.hom.app (𝟙_ _)),
    reassoc_of% h₂, h₁, reassoc_of% h₁, h₂]
  exact ((reassoc_of% h₃) (e.hom.app (𝟙_ _))).symm

end AutTwist

end CategoryTheory.ModuleFunctorSanity
