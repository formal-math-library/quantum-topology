import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
/-!
# Finite module categories

Left and right module categories over a linear monoidal category whose underlying category is
finite, and the functors and transformations between them: left and right module functors, bimodule
functors, and the category of left exact left module functors with the actions that composition
gives it.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

namespace CategoryTheory

open Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear
  Functor.LaxRightLinear

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

section Finite

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M]

/-- A *finite left `C`-module category*: a left `C`-module category (`IsLinearLeftAction`: the
action is `k`-bilinear) whose underlying `k`-linear category is finite (`IsFiniteAbelian`), with the
action right exact in each variable (DSPS's convention that linear functors are right exact).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
class IsFiniteLeftModuleCategory [MonoidalLeftAction C M] : Prop
    extends IsFiniteAbelian k M, IsLinearLeftAction k C M where
  preservesFiniteColimits_actionLeft (c : C) :
    PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)
  preservesFiniteColimits_actionRight (m : M) :
    PreservesFiniteColimits (MonoidalLeftAction.actionRight C m)

/-- A *finite right `C`-module category*: `k`-bilinear right action (`IsLinearRightAction`) on a
finite `k`-linear category, right exact in each variable.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
class IsFiniteRightModuleCategory [MonoidalRightAction C M] : Prop
    extends IsFiniteAbelian k M, IsLinearRightAction k C M where
  preservesFiniteColimits_actionRight (c : C) :
    PreservesFiniteColimits (MonoidalRightAction.actionRight M c)
  preservesFiniteColimits_actionLeft (m : M) :
    PreservesFiniteColimits (MonoidalRightAction.actionLeft C m)

end Finite

variable (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- A *left `C`-module functor* `M → N`: a right exact `k`-linear functor `F` with a natural
isomorphism `μₗ : c ⊙ₗ F m ≅ F (c ⊙ₗ m)` satisfying the pentagon and triangle relations (Mathlib's
`Functor.LeftLinear`; DSPS's `f_{c,m}` is `δₗ = μₗ⁻¹`).
Width: `M`, `N` are only preadditive and `k`-linear; the actions are unrestricted.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.7.
Catalogue: qt-def-module-functor-2. -/
structure LeftModuleFunctor [MonoidalLeftAction C M] [MonoidalLeftAction C N] where
  /-- The underlying functor. -/
  functor : M ⥤ N
  [leftLinear : functor.LeftLinear C]
  isRightExactLinear : functor.IsRightExactLinear k

/-- A *right `C`-module functor* `M → N`: a right exact `k`-linear functor with a coherent natural
isomorphism `μᵣ : F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` (Mathlib's `Functor.RightLinear`). These are the left
module functors over the monoidal category with the reversed tensor product
(`CategoryTheory.RightModuleFunctor.exists_equivalence`). Dictionary: `f = δᵣ = μᵣ⁻¹` (the
right-handed mirror of DSPS's `f`). Width: `M`, `N` are only preadditive and `k`-linear; the actions
are unrestricted.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.7.
Catalogue: qt-def-module-functor-2. -/
structure RightModuleFunctor [MonoidalRightAction C M] [MonoidalRightAction C N] where
  /-- The underlying functor. -/
  functor : M ⥤ N
  [rightLinear : functor.RightLinear C]
  isRightExactLinear : functor.IsRightExactLinear k

attribute [instance] LeftModuleFunctor.leftLinear RightModuleFunctor.rightLinear

/-- A *`C`-`D`-bimodule functor*: a left `C`-module functor that is a right `D`-module functor,
the two lineators compatible with the middle associativity isomorphisms of `M` and `N`.
Definition 2.2.7 only says that bimodule functors are defined similarly; this compatibility is the
usual one.
Dictionary: `f = δₗ = μₗ⁻¹` on the left, `f = δᵣ = μᵣ⁻¹` on the right.
Width: `M`, `N` are only preadditive and `k`-linear; the actions are asked neither `k`-linear nor
right exact, beyond `BimoduleAction`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.7.
Catalogue: qt-def-module-functor-2. -/
structure BimoduleFunctor (D : Type u₄) [Category.{v₄} D] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleAction C D N]
    extends LeftModuleFunctor k C M N where
  [rightLinear : functor.RightLinear D]
  μ_middleAssoc (c : C) (m : M) (d : D) :
    μₗ functor c m ⊵ᵣ d ≫
        μᵣ functor (c ⊙ₗ m) d ≫ functor.map (BimoduleAction.middleAssoc c m d).hom =
      (BimoduleAction.middleAssoc (B := D) c (functor.obj m) d).hom ≫ c ⊴ₗ μᵣ functor m d ≫
        μₗ functor c (m ⊙ᵣ d)

attribute [instance] BimoduleFunctor.rightLinear

variable {k M N}

/-- A *left `C`-module transformation* `η : F ⟶ G` of left `C`-module functors: a natural
transformation with `(c ⊴ₗ η_m) ≫ μₗ^G_{c,m} = μₗ^F_{c,m} ≫ η_{c ⊙ₗ m}`, i.e. DSPS's
`(id_c ⊗ η_m) ∘ f_{c,m} = g_{c,m} ∘ η_{c⊗m}` with `f = (μₗ^F)⁻¹`, `g = (μₗ^G)⁻¹`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.8.
Catalogue: qt-def-module-natural-transformation. -/
def NatTrans.IsLeftLinear {F G : M ⥤ N} [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [F.LaxLeftLinear C] [G.LaxLeftLinear C] (η : F ⟶ G) : Prop :=
  ∀ (c : C) (m : M), c ⊴ₗ η.app m ≫ μₗ G c m = μₗ F c m ≫ η.app (c ⊙ₗ m)

/-- A *right `C`-module transformation* `η : F ⟶ G`:
`(η_m ⊵ᵣ c) ≫ μᵣ^G_{m,c} = μᵣ^F_{m,c} ≫ η_{m ⊙ᵣ c}`. A bimodule transformation is both. With the
inverse structure maps this is the condition as printed in the source
(`CategoryTheory.NatTrans.isRightLinear_iff_comp_eq`). Between the functors `N ⊗ -` and `N' ⊗ -` of
two bimodules these are the maps from `N` to `N'`
(`Bimod.TensorFunctorData.isRightLinear_iff_existsUnique`).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.8.
Catalogue: qt-def-module-natural-transformation. -/
def NatTrans.IsRightLinear {F G : M ⥤ N} [MonoidalRightAction C M] [MonoidalRightAction C N]
    [F.LaxRightLinear C] [G.LaxRightLinear C] (η : F ⟶ G) : Prop :=
  ∀ (m : M) (c : C), η.app m ⊵ᵣ c ≫ μᵣ G m c = μᵣ F m c ≫ η.app (m ⊙ᵣ c)

variable (k M N)






/-- An object of `Fun^L_C(N, M)`: a left exact (not necessarily right exact) `k`-linear left
`C`-module functor `N → M`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
structure LeftExactModuleFunctor (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C N]
    [MonoidalLeftAction C M] where
  /-- The underlying functor. -/
  functor : N ⥤ M
  [leftLinear : functor.LeftLinear C]
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [preservesFiniteLimits : PreservesFiniteLimits functor]

attribute [instance] LeftExactModuleFunctor.leftLinear

namespace LeftExactModuleFunctor

variable {k C M N} [MonoidalLeftAction C N] [MonoidalLeftAction C M]

/-- A morphism of `Fun^L_C(N, M)`: a natural transformation of the underlying functors that is a
left `C`-module transformation (`NatTrans.IsLeftLinear`).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[ext]
structure Hom (F G : LeftExactModuleFunctor k C N M) where
  /-- The underlying natural transformation. -/
  natTrans : F.functor ⟶ G.functor
  isLeftLinear : NatTrans.IsLeftLinear C natTrans

/-- The category `Fun^L_C(N, M)`: left exact left `C`-module functors and left `C`-module
transformations (`NatTrans.IsLeftLinear`).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
instance category : Category (LeftExactModuleFunctor k C N M) where
  Hom := Hom
  id F := ⟨𝟙 F.functor, fun c n => by
    simp only [NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Category.comp_id]⟩
  comp α β := ⟨α.natTrans ≫ β.natTrans, fun c n => by
    rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, β.isLeftLinear c n, reassoc_of% (α.isLeftLinear c n)]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Morphisms of `Fun^L_C(N, M)` are determined by their underlying natural transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[ext]
theorem hom_ext {F G : LeftExactModuleFunctor k C N M} {α β : F ⟶ G}
    (h : α.natTrans = β.natTrans) : α = β :=
  Hom.ext h

/-- The underlying transformation of an identity morphism of `Fun^L_C(N, M)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[simp]
theorem id_natTrans (F : LeftExactModuleFunctor k C N M) : Hom.natTrans (𝟙 F) = 𝟙 F.functor :=
  rfl

/-- The underlying transformation of a composite in `Fun^L_C(N, M)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[simp]
theorem comp_natTrans {F G H : LeftExactModuleFunctor k C N M} (α : F ⟶ G) (β : G ⟶ H) :
    Hom.natTrans (α ≫ β) = α.natTrans ≫ β.natTrans :=
  rfl

/-- An isomorphism of `Fun^L_C(N, M)` from a left `C`-module natural isomorphism of the
underlying functors (the inverse is then a left `C`-module transformation).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[simps]
def isoMk {F G : LeftExactModuleFunctor k C N M} (e : F.functor ≅ G.functor)
    (he : NatTrans.IsLeftLinear C e.hom) : F ≅ G where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, fun c n => by
    rw [← cancel_epi (c ⊴ₗ e.hom.app n), ← MonoidalLeftAction.actionHomRight_comp_assoc,
      Iso.hom_inv_id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      reassoc_of% (he c n), Iso.hom_inv_id_app, Category.comp_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

end LeftExactModuleFunctor

section Actions

variable {k C M N}

variable (D : Type u₄) [Category.{v₄} D] [MonoidalCategory D]

namespace LeftExactModuleFunctor

section RightAction

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [MonoidalLeftAction C N]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ d : D, PreservesFiniteLimits (MonoidalRightAction.actionRight M d)]

/-- The object `F ⊙ᵣ d = F ⋙ (− ⊙ᵣ d)` of `Fun^L_C(N, M)`, for `M` a `C`-`D`-bimodule category on
which `− ⊙ᵣ d` is additive, `k`-linear and left exact; its lineator is built from the middle
associator of `M`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[simps functor]
abbrev actionRightObj (F : LeftExactModuleFunctor k C N M) (d : D) : LeftExactModuleFunctor k C N M
    where
  functor := F.functor ⋙ MonoidalRightAction.actionRight M d
  additive := by have := F.additive; infer_instance
  linear := by have := F.linear; infer_instance
  preservesFiniteLimits := by have := F.preservesFiniteLimits; infer_instance

/-- The right `D`-action on `Fun^L_C(N, M)` by post-composition, `F ⊙ᵣ d = F ⋙ (− ⊙ᵣ d)`, for a
`C`-`D`-bimodule category `M`. It is defined under the explicit hypotheses that each `− ⊙ᵣ d` on
`M` is additive, `k`-linear and preserves finite limits (DSPS Corollary 2.2.14 gives exactness for
finite bimodule categories over finite tensor categories). Post-composition makes `D` act on the
right; DSPS call the result a `D`–`E`-bimodule, with `D` written on the left.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
instance rightAction : MonoidalRightAction D (LeftExactModuleFunctor k C N M) where
  actionObj F d := actionRightObj D F d
  actionHomLeft η d := ⟨Functor.whiskerRight η.natTrans (MonoidalRightAction.actionRight M d),
    fun c n => by
      have hη := η.isLeftLinear c n
      simp only [Functor.whiskerRight_app, Functor.LeftLinear.comp_μₗ, Functor.comp_obj,
        μₗ_naturality_right_assoc, ← Functor.map_comp, hη, Category.assoc]⟩
  actionHomRight F _ _ g := ⟨Functor.whiskerLeft F.functor
      ((MonoidalRightAction.curriedAction D M).map g),
    fun c n => by
      have hg : NatTrans.IsLeftLinear C ((MonoidalRightAction.curriedAction D M).map g) :=
        ((BimoduleAction.rightMul C D M).map g).2
      simp only [Functor.whiskerLeft_app, Functor.LeftLinear.comp_μₗ, Functor.comp_obj,
        reassoc_of% (hg c (F.functor.obj n)), Category.assoc, NatTrans.naturality]⟩
  actionAssocIso F d d' := isoMk
    (NatIso.ofComponents (fun n => αᵣ (F.functor.obj n) d d') (fun f => by
      show F.functor.map f ⊵ᵣ (d ⊗ d') ≫ _ = _ ≫ (F.functor.map f ⊵ᵣ d) ⊵ᵣ d'
      simp only [MonoidalRightAction.actionHomLeft_tensor, actionRightObj_functor,
        Functor.comp_obj, Category.assoc, Iso.inv_hom_id, Category.comp_id])) (fun c n => by
      show c ⊴ₗ (αᵣ (F.functor.obj n) d d').hom ≫
          (BimoduleAction.middleAssoc c (F.functor.obj n ⊙ᵣ d) d').inv ≫
            ((BimoduleAction.middleAssoc c (F.functor.obj n) d).inv ≫ μₗ F.functor c n ⊵ᵣ d) ⊵ᵣ d' =
        ((BimoduleAction.middleAssoc c (F.functor.obj n) (d ⊗ d')).inv ≫
          μₗ F.functor c n ⊵ᵣ (d ⊗ d')) ≫ (αᵣ (F.functor.obj (c ⊙ₗ n)) d d').hom
      simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomLeft_tensor,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hp : c ⊴ₗ (αᵣ (F.functor.obj n) d d').hom ≫
          (BimoduleAction.middleAssoc c (F.functor.obj n ⊙ᵣ d) d').inv ≫
            (BimoduleAction.middleAssoc c (F.functor.obj n) d).inv ⊵ᵣ d' =
          (BimoduleAction.middleAssoc c (F.functor.obj n) (d ⊗ d')).inv ≫
            (αᵣ (c ⊙ₗ F.functor.obj n) d d').hom := by
        rw [← cancel_epi (BimoduleAction.middleAssoc c (F.functor.obj n) (d ⊗ d')).hom,
          reassoc_of% (BimoduleAction.pentagon_right c (F.functor.obj n) d d'),
          Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, MonoidalRightAction.hom_inv_actionHomLeft,
          Category.comp_id]
      rw [reassoc_of% hp])
  actionUnitIso F := isoMk
    (NatIso.ofComponents (fun n => ρᵣ (F.functor.obj n)) (fun f => by
      show F.functor.map f ⊵ᵣ 𝟙_ D ≫ _ = _ ≫ F.functor.map f
      simp only [MonoidalRightAction.unit_actionHomRight, actionRightObj_functor,
        Functor.comp_obj, Category.assoc, Iso.inv_hom_id, Category.comp_id])) (fun c n => by
      show c ⊴ₗ (ρᵣ (F.functor.obj n)).hom ≫ μₗ F.functor c n =
        ((BimoduleAction.middleAssoc c (F.functor.obj n) (𝟙_ D)).inv ≫
          μₗ F.functor c n ⊵ᵣ 𝟙_ D) ≫ (ρᵣ (F.functor.obj (c ⊙ₗ n))).hom
      simp only [MonoidalRightAction.unit_actionHomRight, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      rw [← BimoduleAction.triangle_right (B := D)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])
  actionHom_def _ _ := rfl
  actionHomRight_id c F := by
    ext n
    exact MonoidalRightAction.actionHomRight_id c (F.functor.obj n)
  id_actionHomLeft c F := by
    ext n
    exact MonoidalRightAction.id_actionHomLeft c (F.functor.obj n)
  actionHom_comp f₁ f₂ g₁ g₂ := by
    ext n
    have h := MonoidalRightAction.actionHom_comp (f₁.natTrans.app n) (f₂.natTrans.app n) g₁ g₂
    simp only [MonoidalRightAction.actionHom_def] at h
    exact h
  actionAssocIso_hom_naturality f g h := by
    ext n
    have h' := MonoidalRightAction.actionAssocIso_hom_naturality (f.natTrans.app n) g h
    simp only [MonoidalRightAction.actionHom_def] at h'
    exact h'
  actionUnitIso_hom_naturality f := by
    ext n
    exact MonoidalRightAction.actionUnitIso_hom_naturality (f.natTrans.app n)
  actionHomRight_whiskerRight f c F := by
    ext n
    exact MonoidalRightAction.actionHomRight_whiskerRight f c (F.functor.obj n)
  whiskerRight_actionHomLeft c _ _ f F := by
    ext n
    exact MonoidalRightAction.whiskerRight_actionHomLeft c f (F.functor.obj n)
  actionHom_associator c₁ c₂ c₃ F := by
    ext n
    exact MonoidalRightAction.actionHom_associator c₁ c₂ c₃ (F.functor.obj n)
  actionHom_leftUnitor c F := by
    ext n
    exact MonoidalRightAction.actionHom_leftUnitor c (F.functor.obj n)
  actionHom_rightUnitor c F := by
    ext n
    exact MonoidalRightAction.actionHom_rightUnitor c (F.functor.obj n)

end RightAction

section LeftAction

variable (E : Type u₅) [Category.{v₅} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalRightAction E N]
  [BimoduleAction C E N]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Additive]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Linear k]
  [∀ e : E, PreservesFiniteLimits (MonoidalRightAction.actionRight N e)]

/-- The object `e ⊙ₗ F = (− ⊙ᵣ e) ⋙ F` of `Fun^L_C(N, M)`, for `N` a `C`-`E`-bimodule category on
which `− ⊙ᵣ e` is additive, `k`-linear and left exact; its lineator is built from the middle
associator of `N`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[simps functor]
abbrev actionLeftObj (e : E) (F : LeftExactModuleFunctor k C N M) : LeftExactModuleFunctor k C N M
    where
  functor := MonoidalRightAction.actionRight N e ⋙ F.functor
  additive := by have := F.additive; infer_instance
  linear := by have := F.linear; infer_instance
  preservesFiniteLimits := by have := F.preservesFiniteLimits; infer_instance

/-- The left `E`-action on `Fun^L_C(N, M)` by pre-composition, `e ⊙ₗ F = (− ⊙ᵣ e) ⋙ F`, for a
`C`-`E`-bimodule category `N`. It is defined under the explicit hypotheses that each `− ⊙ᵣ e` on
`N` is additive, `k`-linear and preserves finite limits (DSPS Corollary 2.2.14 gives exactness for
finite bimodule categories over finite tensor categories). Pre-composition makes `E` act on the
left; DSPS call the result a `D`–`E`-bimodule, with `E` written on the right.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
instance leftAction : MonoidalLeftAction E (LeftExactModuleFunctor k C N M) where
  actionObj e F := actionLeftObj E e F
  actionHomLeft g F := ⟨Functor.whiskerRight ((MonoidalRightAction.curriedAction E N).map g)
      F.functor,
    fun c n => by
      have hg : NatTrans.IsLeftLinear C ((MonoidalRightAction.curriedAction E N).map g) :=
        ((BimoduleAction.rightMul C E N).map g).2
      simp only [Functor.whiskerRight_app, Functor.LeftLinear.comp_μₗ, Functor.comp_obj,
        μₗ_naturality_right_assoc, ← Functor.map_comp, hg c n, Category.assoc]⟩
  actionHomRight e _ _ η := ⟨Functor.whiskerLeft (MonoidalRightAction.actionRight N e)
      η.natTrans,
    fun c n => by
      have hη := η.isLeftLinear c ((MonoidalRightAction.actionRight N e).obj n)
      simp only [Functor.whiskerLeft_app, Functor.LeftLinear.comp_μₗ, Functor.comp_obj,
        reassoc_of% hη, Category.assoc, NatTrans.naturality]⟩
  actionAssocIso e e' F := isoMk
    (NatIso.ofComponents (fun n => F.functor.mapIso (αᵣ n e e')) (fun {X Y} f => by
      show F.functor.map (f ⊵ᵣ (e ⊗ e')) ≫ F.functor.map (αᵣ Y e e').hom =
        F.functor.map (αᵣ X e e').hom ≫ F.functor.map ((f ⊵ᵣ e) ⊵ᵣ e')
      rw [← F.functor.map_comp, ← F.functor.map_comp]
      congr 1
      simp only [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id,
        Category.comp_id])) (fun c n => by
      show c ⊴ₗ F.functor.map (αᵣ n e e').hom ≫
          (μₗ F.functor c ((n ⊙ᵣ e) ⊙ᵣ e') ≫
            F.functor.map (BimoduleAction.middleAssoc c (n ⊙ᵣ e) e').inv) ≫
              F.functor.map ((BimoduleAction.middleAssoc c n e).inv ⊵ᵣ e') =
        (μₗ F.functor c (n ⊙ᵣ (e ⊗ e')) ≫
          F.functor.map (BimoduleAction.middleAssoc c n (e ⊗ e')).inv) ≫
            F.functor.map (αᵣ (c ⊙ₗ n) e e').hom
      simp only [Category.assoc, μₗ_naturality_right_assoc, ← F.functor.map_comp]
      have hp : c ⊴ₗ (αᵣ n e e').hom ≫ (BimoduleAction.middleAssoc c (n ⊙ᵣ e) e').inv ≫
            (BimoduleAction.middleAssoc c n e).inv ⊵ᵣ e' =
          (BimoduleAction.middleAssoc c n (e ⊗ e')).inv ≫ (αᵣ (c ⊙ₗ n) e e').hom := by
        rw [← cancel_epi (BimoduleAction.middleAssoc c n (e ⊗ e')).hom,
          reassoc_of% (BimoduleAction.pentagon_right c n e e'), Iso.hom_inv_id_assoc,
          Iso.hom_inv_id_assoc, MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
      rw [hp])
  actionUnitIso F := isoMk
    (NatIso.ofComponents (fun n => F.functor.mapIso (ρᵣ n)) (fun {X Y} f => by
      show F.functor.map (f ⊵ᵣ 𝟙_ E) ≫ F.functor.map (ρᵣ Y).hom =
        F.functor.map (ρᵣ X).hom ≫ F.functor.map f
      rw [← F.functor.map_comp, ← F.functor.map_comp]
      congr 1
      simp only [MonoidalRightAction.unit_actionHomRight, Category.assoc, Iso.inv_hom_id,
        Category.comp_id])) (fun c n => by
      show c ⊴ₗ F.functor.map (ρᵣ n).hom ≫ μₗ F.functor c n =
        (μₗ F.functor c (n ⊙ᵣ 𝟙_ E) ≫
          F.functor.map (BimoduleAction.middleAssoc c n (𝟙_ E)).inv) ≫
            F.functor.map (ρᵣ (c ⊙ₗ n)).hom
      simp only [Category.assoc, μₗ_naturality_right, ← F.functor.map_comp]
      rw [← BimoduleAction.triangle_right (B := E), Iso.inv_hom_id_assoc])
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := by
    ext n
    rfl
  id_actionHomLeft e F := by
    ext n
    exact (congrArg F.functor.map (MonoidalRightAction.actionHomRight_id e n)).trans
      (F.functor.map_id _)
  actionHom_comp {c c' c''} {F F' F''} f₁ f₂ g₁ g₂ := by
    ext n
    show F.functor.map (n ⊴ᵣ (f₁ ≫ f₂)) ≫ g₁.natTrans.app (n ⊙ᵣ c'') ≫
        g₂.natTrans.app (n ⊙ᵣ c'') =
      (F.functor.map (n ⊴ᵣ f₁) ≫ g₁.natTrans.app (n ⊙ᵣ c')) ≫
        F'.functor.map (n ⊴ᵣ f₂) ≫ g₂.natTrans.app (n ⊙ᵣ c'')
    simp only [MonoidalRightAction.actionHomRight_comp, Functor.map_comp, Category.assoc,
      NatTrans.naturality_assoc]
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄} {F₁ F₂} f g h := by
    ext n
    show (F₁.functor.map (n ⊴ᵣ (f ⊗ₘ g)) ≫ h.natTrans.app (n ⊙ᵣ (c₂ ⊗ c₄))) ≫
        F₂.functor.map (αᵣ n c₂ c₄).hom =
      F₁.functor.map (αᵣ n c₁ c₃).hom ≫ F₁.functor.map ((n ⊴ᵣ f) ⊵ᵣ c₃) ≫
        F₁.functor.map ((n ⊙ᵣ c₂) ⊴ᵣ g) ≫ h.natTrans.app ((n ⊙ᵣ c₂) ⊙ᵣ c₄)
    have hN := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 n) f g
    simp only [MonoidalRightAction.actionHom_def, MonoidalRightAction.id_actionHomLeft,
      Category.id_comp] at hN
    rw [Category.assoc, ← h.natTrans.naturality, ← F₁.functor.map_comp_assoc, hN]
    simp only [Functor.map_comp, Category.assoc]
  actionUnitIso_hom_naturality f := by
    ext n
    exact f.natTrans.naturality (ρᵣ n).hom
  whiskerLeft_actionHomLeft c _ _ f F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.whiskerRight_actionHomLeft c f n)
    simp only [Functor.map_comp] at h
    exact h
  whiskerRight_actionHomLeft c f F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.actionHomRight_whiskerRight f c n)
    simp only [Functor.map_comp] at h
    exact h
  associator_actionHom c₁ c₂ c₃ F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.actionHom_associator c₁ c₂ c₃ n)
    simp only [Functor.map_comp] at h
    exact h
  leftUnitor_actionHom c F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.actionHom_leftUnitor c n)
    simp only [Functor.map_comp] at h
    exact h
  rightUnitor_actionHom c F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.actionHom_rightUnitor c n)
    simp only [Functor.map_comp] at h
    exact h

end LeftAction

section Bimodule

variable (E : Type u₅) [Category.{v₅} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ d : D, PreservesFiniteLimits (MonoidalRightAction.actionRight M d)]
  [MonoidalLeftAction C N] [MonoidalRightAction E N] [BimoduleAction C E N]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Additive]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Linear k]
  [∀ e : E, PreservesFiniteLimits (MonoidalRightAction.actionRight N e)]

/-- The bimodule structure of `Fun^L_C(N, M)`, for bimodule categories `_C M_D` and `_C N_E` on
which each `− ⊙ᵣ d` and `− ⊙ᵣ e` is additive, `k`-linear and left exact: the left `E`-action
`leftAction` and the right `D`-action `rightAction`, with middle associator the identity of the
common underlying functor `(e ⊙ₗ F) ⊙ᵣ d = (− ⊙ᵣ e) ⋙ F ⋙ (− ⊙ᵣ d) = e ⊙ₗ (F ⊙ᵣ d)`. DSPS write
`_D Fun^L_C(N, M)_E`, with `D` on the left and `E` on the right.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
instance bimoduleAction : BimoduleAction E D (LeftExactModuleFunctor k C N M) where
  middleAssoc e F d := isoMk (Iso.refl _) (fun c n => by
    show c ⊴ₗ 𝟙 _ ≫ μₗ (MonoidalRightAction.actionRight N e ⋙ F.functor ⋙
        MonoidalRightAction.actionRight M d) c n =
      μₗ ((MonoidalRightAction.actionRight N e ⋙ F.functor) ⋙
        MonoidalRightAction.actionRight M d) c n ≫ 𝟙 _
    simp only [Functor.comp_obj, MonoidalLeftAction.actionHomRight_id,
      Functor.LeftLinear.comp_μₗ, MonoidalRightAction.curriedAction_obj_map, Functor.comp_map,
      Category.id_comp, MonoidalRightAction.comp_actionHomLeft, Category.comp_id]
    exact Category.assoc _ _ _)
  middleAssoc_naturality_left f F d := by
    ext n
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  middleAssoc_naturality_mid e _ _ η d := by
    ext n
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  middleAssoc_naturality_right e F _ _ h := by
    ext n
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  pentagon_left e e' F d := by
    ext n
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rfl
  pentagon_right e F d d' := by
    ext n
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ⊵ᵣ d' ≫ 𝟙 _
    simp only [MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    exact (Category.id_comp (obj := M) _).trans (Category.comp_id (obj := M) _).symm
  triangle_left F d := by
    ext n
    exact Category.id_comp _
  triangle_right e F := by
    ext n
    exact Category.id_comp _

end Bimodule

end LeftExactModuleFunctor

end Actions

/-- A `C`-`D`-bimodule category `M` (`BimoduleAction C D M`: a left `C`-action and a right
`D`-action with a middle associator `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`) is *exact* if it is exact
as a left `C ⊠ Dᵐᵖ`-module. In DSPS's regime, the base field perfect (so that `C ⊠ Dᵐᵖ` is a finite
tensor category, DSPS p. 34), `C` and `D` finite tensor categories and `M` a finite bimodule
category, the objects `P ⊠ Q` with `P`, `Q` projective form a jointly generating family of
projectives of `C ⊠ Dᵐᵖ`, and by DSPS Lemma 2.3.6 exactness is the condition stated here:
`(P ⊙ₗ m) ⊙ᵣ Q` is projective for all projective `P`, `Q` and all `m`. The finiteness of `C`, `D`
and `M` is not bound here; the condition does not use the middle associator. That equivalence is
DSPS's (over a perfect `k`, so that `C ⊠ Dᵐᵖ` is a tensor category); it is not proved in the
library: it needs a Deligne product acting on `M` that the library does not have.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.3.2.
Catalogue: qt-def-exact-bimodule-category. -/
def IsExactBimoduleCategory (D : Type u₄) [Category.{v₄} D] [MonoidalCategory D]
    (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] : Prop :=
  ∀ (P : C) (Q : D) (m : M), Projective P → Projective Q → Projective ((P ⊙ₗ m) ⊙ᵣ Q)

end CategoryTheory
