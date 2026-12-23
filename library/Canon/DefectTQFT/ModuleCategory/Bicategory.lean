/-
The bicategory of linear module categories over a linear monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Module.Transformation
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.ModuleTrace
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The bicategory of module categories

For a `k`-linear monoidal category `C`, linear left `C`-module categories, linear module functors
and module transformations form a bicategory.  Its full sub-bicategory on finite semisimple
module categories is the bicategory `C-Mod`, and that on those with a module trace the
bicategory `C-Mod^tr`.

* `DefectTQFT.LinearModuleCat k C`: linear module categories.
* `DefectTQFT.LinearModuleCat.Hom M N`: linear module functors.
* `DefectTQFT.LinearModuleCat.bicategory`: the bicategory they form.
* `DefectTQFT.ModuleCategoryBicat k C`: the bicategory `C-Mod`.
* `DefectTQFT.TracedModuleCategoryBicat k C`: the bicategory `C-Mod^tr`.
-/

universe w v u v' u'

namespace DefectTQFT

open CategoryTheory MonoidalCategory Limits MonoidalLeftAction Functor.OplaxLeftLinear
  Functor.LaxLeftLinear

variable (k : Type w) [Field k] (C : Type u') [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

set_option linter.checkUnivs false in
/-- A **linear module category** over `C`: a `k`-linear category with a left action of `C`,
bilinear on morphisms.

See more: cooke-excision-skein-categories p.7 -/
structure LinearModuleCat where
  /-- The underlying category. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [action : MonoidalLeftAction C carrier]
  [actionLinear : TensorCat.ActionLinear k C carrier]

namespace LinearModuleCat

variable {k C}

/-- The category of an object. -/
instance instCategory (M : LinearModuleCat.{w, v, u} k C) : Category.{v} M.carrier := M.category

/-- The addition of morphisms of an object. -/
instance instPreadditive (M : LinearModuleCat.{w, v, u} k C) : Preadditive M.carrier :=
  M.preadditive

/-- The scalar multiplication of morphisms of an object. -/
instance instLinear (M : LinearModuleCat.{w, v, u} k C) : Linear k M.carrier := M.linear

/-- The action on an object. -/
instance instAction (M : LinearModuleCat.{w, v, u} k C) : MonoidalLeftAction C M.carrier :=
  M.action

/-- The action on an object is bilinear. -/
instance instActionLinear (M : LinearModuleCat.{w, v, u} k C) :
    TensorCat.ActionLinear k C M.carrier :=
  M.actionLinear

/-- A **module functor**: a linear functor with coherent natural isomorphisms between
`F (c ⊙ₗ m)` and `c ⊙ₗ F m`.

See more: kmrs-domain-walls-between p.20 -/
structure Hom (M N : LinearModuleCat.{w, v, u} k C) where
  /-- The underlying functor. -/
  functor : M.carrier ⥤ N.carrier
  [leftLinear : functor.LeftLinear C]
  [additive : functor.Additive]
  [linear : functor.Linear k]

variable {M N P Q : LinearModuleCat.{w, v, u} k C}

/-- The structure isomorphisms of a module functor. -/
instance Hom.instLeftLinear (F : Hom M N) : F.functor.LeftLinear C := F.leftLinear

/-- A module functor is additive. -/
instance Hom.instAdditive (F : Hom M N) : F.functor.Additive := F.additive

/-- A module functor is linear. -/
instance Hom.instLinear (F : Hom M N) : F.functor.Linear k := F.linear

/-- Module transformations are the morphisms of module functors. -/
instance Hom.category : Category (Hom M N) where
  Hom F G := { τ : F.functor ⟶ G.functor // τ.IsLeftModuleTransformation C }
  id F := ⟨𝟙 F.functor, fun c m => by simp⟩
  comp τ σ := ⟨τ.1 ≫ σ.1, fun c m => by
    simp only [NatTrans.comp_app, actionHomRight_comp, Category.assoc]
    rw [← σ.2 c m, ← Category.assoc, τ.2 c m, Category.assoc]⟩

/-- Transformations with the same components are equal. -/
@[ext]
theorem Hom.ext_app {F G : Hom M N} {τ σ : F ⟶ G} (h : ∀ m, τ.1.app m = σ.1.app m) : τ = σ :=
  Subtype.ext (NatTrans.ext (funext h))

/-- The components of an identity transformation. -/
@[simp]
theorem Hom.id_app (F : Hom M N) (m : M.carrier) :
    (Subtype.val (𝟙 F : F ⟶ F)).app m = 𝟙 _ := rfl

/-- The components of a composite transformation. -/
@[simp]
theorem Hom.comp_app {F G H : Hom M N} (τ : F ⟶ G) (σ : G ⟶ H) (m : M.carrier) :
    (τ ≫ σ).1.app m = τ.1.app m ≫ σ.1.app m := rfl

/-- An isomorphism of module functors from one of their functors that commutes with the
structure morphisms. -/
def Hom.isoMk {F G : Hom M N} (e : F.functor ≅ G.functor)
    (h : e.hom.IsLeftModuleTransformation C) : F ≅ G where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun c m => by
    rw [← cancel_epi (e.hom.app (c ⊙ₗ m)), ← Category.assoc, ← h c m, Category.assoc,
      ← actionHomRight_comp, e.hom_inv_id_app, actionHomRight_id, Category.comp_id,
      e.hom_inv_id_app_assoc]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- The identity module functor. -/
def Hom.id (M : LinearModuleCat.{w, v, u} k C) : Hom M M where
  functor := 𝟭 M.carrier
  leftLinear :=
    { μₗ := fun _ _ => 𝟙 _
      δₗ := fun _ _ => 𝟙 _
      μₗ_comp_δₗ := fun _ _ => Category.id_comp _
      δₗ_comp_μₗ := fun _ _ => Category.id_comp _ }

/-- The composite of two module functors, in diagram order. -/
def Hom.comp (F : Hom M N) (G : Hom N P) : Hom M P where
  functor := F.functor ⋙ G.functor
  leftLinear :=
    { μₗ := fun c m => μₗ G.functor c (F.functor.obj m) ≫ G.functor.map (μₗ F.functor c m)
      δₗ := fun c m => G.functor.map (δₗ F.functor c m) ≫ δₗ G.functor c (F.functor.obj m)
      μₗ_naturality_left := fun f m => by
        simp [← Functor.map_comp]
      μₗ_naturality_right := fun c f => by
        simp [← Functor.map_comp]
      μₗ_associativity := fun c c' m => by
        simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← Functor.map_comp,
          μₗ_associativity]
        simp only [Functor.map_comp, μₗ_associativity_assoc, actionHomRight_comp, Category.assoc,
          μₗ_naturality_right_assoc]
      μₗ_unitality := fun m => by simp [← Functor.map_comp]
      δₗ_naturality_left := fun f m => by
        simp [← Functor.map_comp_assoc]
      δₗ_naturality_right := fun c f => by
        simp [← Functor.map_comp_assoc]
      δₗ_associativity := fun c c' m => by
        simp only [Functor.comp_obj, Functor.comp_map, actionHomRight_comp, Category.assoc,
          δₗ_associativity, ← δₗ_naturality_right_assoc]
        simp only [← Functor.map_comp_assoc, δₗ_associativity]
      δₗ_unitality_inv := fun m => by
        simp only [Functor.comp_obj, Functor.comp_map]
        rw [δₗ_unitality_inv, δₗ_unitality_inv, G.functor.map_comp, Category.assoc]
      μₗ_comp_δₗ := fun c m => by simp [← Functor.map_comp_assoc]
      δₗ_comp_μₗ := fun c m => by simp [← Functor.map_comp] }

/-- The structure morphism of an identity module functor. -/
@[simp]
theorem Hom.id_δₗ (c : C) (m : M.carrier) : δₗ (Hom.id M).functor c m = 𝟙 _ := rfl

/-- The structure morphism of a composite module functor. -/
@[simp]
theorem Hom.comp_δₗ (F : Hom M N) (G : Hom N P) (c : C) (m : M.carrier) :
    δₗ (F.comp G).functor c m =
      G.functor.map (δₗ F.functor c m) ≫ δₗ G.functor c (F.functor.obj m) := rfl

/-- Whiskering a transformation by a module functor applied first. -/
def Hom.whiskerLeft (F : Hom M N) {G H : Hom N P} (τ : G ⟶ H) : F.comp G ⟶ F.comp H :=
  ⟨Functor.whiskerLeft F.functor τ.1, fun c m => by
    change (G.functor.map (δₗ F.functor c m) ≫ δₗ G.functor c (F.functor.obj m)) ≫
        c ⊴ₗ τ.1.app (F.functor.obj m) = τ.1.app (F.functor.obj (c ⊙ₗ m)) ≫
          H.functor.map (δₗ F.functor c m) ≫ δₗ H.functor c (F.functor.obj m)
    rw [Category.assoc, τ.2 c (F.functor.obj m), NatTrans.naturality_assoc]⟩

/-- Whiskering a transformation by a module functor applied afterwards. -/
def Hom.whiskerRight {F G : Hom M N} (τ : F ⟶ G) (H : Hom N P) : F.comp H ⟶ G.comp H :=
  ⟨Functor.whiskerRight τ.1 H.functor, fun c m => by
    change (H.functor.map (δₗ F.functor c m) ≫ δₗ H.functor c (F.functor.obj m)) ≫
        c ⊴ₗ H.functor.map (τ.1.app m) = H.functor.map (τ.1.app (c ⊙ₗ m)) ≫
          H.functor.map (δₗ G.functor c m) ≫ δₗ H.functor c (G.functor.obj m)
    rw [Category.assoc, ← δₗ_naturality_right, ← Functor.map_comp_assoc, τ.2 c m,
      Functor.map_comp_assoc]⟩

/-- The components of a transformation whiskered by a functor applied first. -/
@[simp]
theorem Hom.whiskerLeft_app (F : Hom M N) {G H : Hom N P} (τ : G ⟶ H) (m : M.carrier) :
    (F.whiskerLeft τ).1.app m = τ.1.app (F.functor.obj m) := rfl

/-- The components of a transformation whiskered by a functor applied afterwards. -/
@[simp]
theorem Hom.whiskerRight_app {F G : Hom M N} (τ : F ⟶ G) (H : Hom N P) (m : M.carrier) :
    (Hom.whiskerRight τ H).1.app m = H.functor.map (τ.1.app m) := rfl

/-- The components of an isomorphism given by an isomorphism of functors. -/
@[simp]
theorem Hom.isoMk_hom_app {F G : Hom M N} (e : F.functor ≅ G.functor)
    (h : e.hom.IsLeftModuleTransformation C) (m : M.carrier) :
    (Hom.isoMk e h).hom.1.app m = e.hom.app m := rfl

/-- The components of the inverse of such an isomorphism. -/
@[simp]
theorem Hom.isoMk_inv_app {F G : Hom M N} (e : F.functor ≅ G.functor)
    (h : e.hom.IsLeftModuleTransformation C) (m : M.carrier) :
    (Hom.isoMk e h).inv.1.app m = e.inv.app m := rfl

/-- The associator of the composition of module functors. -/
def Hom.assoc (F : Hom M N) (G : Hom N P) (H : Hom P Q) :
    (F.comp G).comp H ≅ F.comp (G.comp H) :=
  Hom.isoMk (Functor.associator _ _ _) fun c m => by
    change (H.functor.map (G.functor.map (δₗ F.functor c m) ≫ δₗ G.functor c _) ≫
        δₗ H.functor c _) ≫ c ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ H.functor.map (G.functor.map (δₗ F.functor c m)) ≫
        H.functor.map (δₗ G.functor c _) ≫ δₗ H.functor c _
    simp

/-- The left unit law of the composition of module functors. -/
def Hom.idComp (F : Hom M N) : (Hom.id M).comp F ≅ F :=
  Hom.isoMk (Functor.leftUnitor _) fun c m => by
    change (F.functor.map (𝟙 (c ⊙ₗ m)) ≫ δₗ F.functor c m) ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ δₗ F.functor c m
    simp

/-- The right unit law of the composition of module functors. -/
def Hom.compId (F : Hom M N) : F.comp (Hom.id N) ≅ F :=
  Hom.isoMk (Functor.rightUnitor _) fun c m => by
    change (δₗ F.functor c m ≫ 𝟙 _) ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ δₗ F.functor c m
    simp

/-- The components of `Hom.assoc F G H` are identities. -/
@[simp]
theorem Hom.assoc_hom_app (F : Hom M N) (G : Hom N P) (H : Hom P Q) (m : M.carrier) :
    (Hom.assoc F G H).hom.1.app m = 𝟙 (H.functor.obj (G.functor.obj (F.functor.obj m))) := rfl

/-- The components of `Hom.assoc F G H` are identities. -/
@[simp]
theorem Hom.assoc_inv_app (F : Hom M N) (G : Hom N P) (H : Hom P Q) (m : M.carrier) :
    (Hom.assoc F G H).inv.1.app m = 𝟙 (H.functor.obj (G.functor.obj (F.functor.obj m))) := rfl

/-- The components of `Hom.idComp F` are identities. -/
@[simp]
theorem Hom.idComp_hom_app (F : Hom M N) (m : M.carrier) :
    (Hom.idComp F).hom.1.app m = 𝟙 (F.functor.obj m) := rfl

/-- The components of `Hom.idComp F` are identities. -/
@[simp]
theorem Hom.idComp_inv_app (F : Hom M N) (m : M.carrier) :
    (Hom.idComp F).inv.1.app m = 𝟙 (F.functor.obj m) := rfl

/-- The components of `Hom.compId F` are identities. -/
@[simp]
theorem Hom.compId_hom_app (F : Hom M N) (m : M.carrier) :
    (Hom.compId F).hom.1.app m = 𝟙 (F.functor.obj m) := rfl

/-- The components of `Hom.compId F` are identities. -/
@[simp]
theorem Hom.compId_inv_app (F : Hom M N) (m : M.carrier) :
    (Hom.compId F).inv.1.app m = 𝟙 (F.functor.obj m) := rfl

/-- The functor of a composite module functor. -/
@[simp]
theorem Hom.comp_functor (F : Hom M N) (G : Hom N P) :
    (F.comp G).functor = F.functor ⋙ G.functor := rfl

/-- The functor of an identity module functor. -/
@[simp]
theorem Hom.id_functor : (Hom.id M).functor = 𝟭 M.carrier := rfl

/-- The **bicategory of module categories**: module functors compose as functors, and module
transformations as natural transformations.

See more: kmrs-domain-walls-between p.21
Convention: all linear module categories are objects; finite semisimple ones give the source's bicategory as the full sub-bicategory. -/
instance bicategory : Bicategory (LinearModuleCat.{w, v, u} k C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  homCategory _ _ := Hom.category
  whiskerLeft F _ _ τ := Hom.whiskerLeft F τ
  whiskerRight τ H := Hom.whiskerRight τ H
  associator := Hom.assoc
  leftUnitor := Hom.idComp
  rightUnitor := Hom.compId
  whiskerLeft_id _ _ := Subtype.ext (Functor.whiskerLeft_id _)
  whiskerLeft_comp _ _ _ _ _ _ := Subtype.ext (Functor.whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Hom.ext_app fun m => by
    rw [Hom.comp_app, Hom.comp_app]; simp
  comp_whiskerLeft _ _ _ _ _ := Hom.ext_app fun m => by
    rw [Hom.comp_app, Hom.comp_app]; simp
  id_whiskerRight _ _ := Subtype.ext (Functor.whiskerRight_id' _)
  comp_whiskerRight _ _ _ := Subtype.ext (Functor.whiskerRight_comp _ _ _)
  whiskerRight_id _ := Hom.ext_app fun m => by
    rw [Hom.comp_app, Hom.comp_app]; simp
  whiskerRight_comp _ _ _ := Hom.ext_app fun m => by
    rw [Hom.comp_app, Hom.comp_app]; simp
  whisker_assoc _ _ _ _ _ := Hom.ext_app fun m => by
    rw [Hom.comp_app, Hom.comp_app]; simp
  whisker_exchange η θ := Hom.ext_app fun m => by
    rw [Hom.comp_app, Hom.comp_app]; simp
  pentagon _ _ _ _ := Hom.ext_app fun m => by
    rw [Hom.comp_app, Hom.comp_app, Hom.comp_app]; simp
  triangle _ _ := Hom.ext_app fun m => by
    rw [Hom.comp_app]; simp

end LinearModuleCat

set_option linter.checkUnivs false in
/-- A **finite semisimple module category**.

See more: kmrs-domain-walls-between p.20
Convention: abelian with finite-dimensional Hom spaces, finitely many simple objects and every object a finite sum of simples; `C` is any linear monoidal category. -/
structure SemisimpleModuleCategory where
  /-- The linear module category. -/
  toLinearModuleCat : LinearModuleCat.{w, v, u} k C
  /-- It is finite. -/
  isFiniteAbelian : TensorCat.IsFiniteAbelian k toLinearModuleCat.carrier
  /-- It is semisimple. -/
  isSemisimple : TensorCat.IsSemisimple toLinearModuleCat.carrier

set_option linter.checkUnivs false in
/-- A finite semisimple module category **with a module trace**.

See more: kmrs-domain-walls-between p.21
Convention: as in the source, the trace is part of the object and the zero category is one. -/
structure TracedModuleCategory [RightRigidCategory C] [PivotalCategoryB C]
    extends SemisimpleModuleCategory.{w, v, u} k C where
  /-- The module trace. -/
  moduleTrace : TensorCat.ModuleTrace k C toLinearModuleCat.carrier

set_option linter.checkUnivs false in
/-- The **bicategory `C-Mod`** of finite semisimple module categories, module functors and module
transformations: the full sub-bicategory of `LinearModuleCat.bicategory` on them, so its
1-morphisms are the module functors and its 2-morphisms the module transformations.

See more: kmrs-domain-walls-between p.21
Convention: `C` is any linear monoidal category. -/
abbrev ModuleCategoryBicat : Type _ :=
  let _moduleFunctors : Bicategory (LinearModuleCat.{w, v, u} k C) := LinearModuleCat.bicategory
  Bicategory.InducedBicategory (LinearModuleCat.{w, v, u} k C)
    (SemisimpleModuleCategory.toLinearModuleCat :
      SemisimpleModuleCategory.{w, v, u} k C → LinearModuleCat.{w, v, u} k C)

set_option linter.checkUnivs false in
/-- The **bicategory `C-Mod^tr`** of module categories with module trace, all module functors and
module transformations, those of `LinearModuleCat.bicategory`; forgetting the trace is
`InducedBicategory.forget`.

See more: kmrs-domain-walls-between p.21
Convention: module functors need not respect traces. -/
abbrev TracedModuleCategoryBicat [RightRigidCategory C] [PivotalCategoryB C] : Type _ :=
  let _moduleFunctors : Bicategory (LinearModuleCat.{w, v, u} k C) := LinearModuleCat.bicategory
  Bicategory.InducedBicategory (LinearModuleCat.{w, v, u} k C)
    (fun M : TracedModuleCategory.{w, v, u} k C => M.toLinearModuleCat)

end DefectTQFT
