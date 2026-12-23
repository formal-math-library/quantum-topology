/-
Bimodule endofunctors as module endofunctors.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingAction
import Canon.Lemmas.TensorCat.VecGBimoduleEnd
import Canon.TensorCat.OppositeDualCategory

/-!
# Forgetting the right action of a bimodule category

Let `M` be a finite bimodule category from `C` to `D`. A bimodule endofunctor of `M` is a
`C`-module endofunctor that also commutes with the right action of `D`. So the category of bimodule
endofunctors, with the product `F ⊗ G = G ∘ F`, has a monoidal functor to the dual category
`(C*_M)^op`, which forgets the second structure.

* `Checks.ForgetRightAction.toModuleEnd M`: this functor, which is monoidal and faithful.
* `Checks.ForgetRightAction.isEquivalence_toModuleEnd`: it is an equivalence when `D` is the
  category of finite-dimensional vector spaces, as every linear functor commutes with their action.
-/

noncomputable section

universe w v u

namespace Checks.ForgetRightAction

open CategoryTheory MonoidalCategory TensorCat
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k]

section General

variable {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- The left action of a finite bimodule category is bilinear on morphisms. -/
theorem actionLinear : ActionLinear k C.carrier M.carrier :=
  actionLinear_of_isRightExactBilinear M.leftAction_bilinear

attribute [local instance] actionLinear

variable {M} in
/-- The module endofunctor under a bimodule endofunctor. -/
def moduleEnd (F : M ⟶ M) : ModuleEnd k C.carrier M.carrier where
  toFunctor := F.toFunctor
  additive := F.isRightExactLinear.1
  linear := F.isRightExactLinear.2.1
  preservesFiniteColimits := F.isRightExactLinear.2.2
  leftLinear := F.leftLinear

/-- A bimodule endofunctor as a module endofunctor. -/
def toModuleEnd : M.oppositeEndCat ⥤ oppositeDualCat k C.carrier M.carrier where
  obj F := .mop (moduleEnd F)
  map {F G} η := Quiver.Hom.mop (⟨η.1, η.2.1⟩ : moduleEnd F ⟶ moduleEnd G)

instance : (toModuleEnd M).Faithful where
  map_injective {_ _ _ _} h := BimoduleFunctor.hom_ext (congrArg
    (fun f => ModuleEnd.natTrans (Quiver.Hom.unmop f)) h)

variable {M} in
/-- The module endofunctor under a composite is the composite. -/
def compIso (F G : M ⟶ M) : moduleEnd (F ≫ G) ≅ moduleEnd G ⊗ moduleEnd F :=
  ModuleEnd.isoMk (F := moduleEnd (F ≫ G)) (G := moduleEnd G ⊗ moduleEnd F) (Iso.refl _)
    fun c _ => (congrArg _ (MonoidalLeftAction.actionHomRight_id c _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {M} in
/-- The module endofunctor under the identity is the identity. -/
def idIso : moduleEnd (𝟙 M) ≅ 𝟙_ (ModuleEnd k C.carrier M.carrier) :=
  ModuleEnd.isoMk (F := moduleEnd (𝟙 M)) (G := 𝟙_ (ModuleEnd k C.carrier M.carrier)) (Iso.refl _)
    fun c _ => (congrArg _ (MonoidalLeftAction.actionHomRight_id c _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {M} in
/-- Morphisms of `(C*_M)^op` are determined by their components. -/
theorem hom_ext {F G : (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ} {f g : F ⟶ G}
    (h : ∀ m, (ModuleEnd.natTrans f.unmop).app m = (ModuleEnd.natTrans g.unmop).app m) : f = g :=
  Quiver.Hom.unmop_inj (ModuleEnd.hom_ext h)

/-- The functor keeps the product and the unit object. -/
instance : (toModuleEnd M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := idIso.symm.mop
      μIso := fun F G => (compIso F G).symm.mop
      μIso_hom_natural_left := fun {F F'} η G => hom_ext fun m => by
        let G' : M ⟶ M := G
        let F₁ : M ⟶ M := F
        let F₂ : M ⟶ M := F'
        let η' : F₁ ⟶ F₂ := η
        change G'.toFunctor.map (η'.1.app m) ≫ 𝟙 _ = 𝟙 _ ≫ G'.toFunctor.map (η'.1.app m)
        rw [Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun {G G'} F η => hom_ext fun m => by
        let F' : M ⟶ M := F
        let G₁ : M ⟶ M := G
        let G₂ : M ⟶ M := G'
        let η' : G₁ ⟶ G₂ := η
        change η'.1.app (F'.toFunctor.obj m) ≫ 𝟙 _ = 𝟙 _ ≫ η'.1.app (F'.toFunctor.obj m)
        rw [Category.comp_id, Category.id_comp]
      associativity := fun F G H => hom_ext fun m => by
        let H' : M ⟶ M := H
        change H'.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        rw [H'.toFunctor.map_id]
      left_unitality := fun F => hom_ext fun m => by
        let F' : M ⟶ M := F
        change 𝟙 _ = F'.toFunctor.map (𝟙 m) ≫ 𝟙 _ ≫ 𝟙 _
        rw [F'.toFunctor.map_id, Category.id_comp, Category.id_comp]
      right_unitality := fun F => hom_ext fun m => by
        change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        rw [Category.id_comp, Category.id_comp] }

instance : (toModuleEnd M).Additive where
  map_add := hom_ext fun _ => rfl

instance : (toModuleEnd M).Linear k where
  map_smul _ _ := hom_ext fun _ => rfl

end General

section Vect

variable {C : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C (FinTensorCat.vect k))

attribute [local instance] actionLinear

variable {M} in
/-- When vector spaces act from the right, every module endofunctor comes from a bimodule
endofunctor. -/
theorem exists_moduleEnd_eq (T : ModuleEnd k C.carrier M.carrier) :
    ∃ F : M ⟶ M, moduleEnd F = T := by
  have hT : IsRightExactLinear k T.toFunctor := ⟨T.additive, T.linear, T.preservesFiniteColimits⟩
  let _ : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  have hM : IsRightExactBilinear k
      (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier) := M.rightAction_bilinear
  let r : T.toFunctor.RightLinear (FGModuleCat.{w} k) :=
    CommModules.rightLinearOfScalar hM hM hT
      (FiniteModules.map_rightScalar_of_isRightExactLinear hM hM hT)
      (isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
        fgModuleCat_nonempty_rigidCategory)
  let _ : T.toFunctor.RightLinear (FinTensorCat.vect k).carrier := r
  refine ⟨{ toFunctor := T.toFunctor, isRightExactLinear := hT, middle := fun c m d => ?_ }, rfl⟩
  refine FiniteModules.eq_of_natural_of_unit
    (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier).flip.obj (c ⊙ₗ m) ⋙
      T.toFunctor)
    (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier).flip.obj
      (T.toFunctor.obj m) ⋙ (MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c)
    ((hM.2 (c ⊙ₗ m)).comp hT)
    (fun X : (FinTensorCat.vect k).carrier =>
      T.toFunctor.map (BimoduleCategory.middleAssocIso c m X).hom ≫ δₗ T.toFunctor c (m ⊙ᵣ X) ≫
        c ⊴ₗ δᵣ T.toFunctor m X)
    (fun X : (FinTensorCat.vect k).carrier => δᵣ T.toFunctor (c ⊙ₗ m) X ≫
      δₗ T.toFunctor c m ⊵ᵣ X ≫ (BimoduleCategory.middleAssocIso c (T.toFunctor.obj m) X).hom)
    (fun {X X'} g => ?_) (fun {X X'} g => ?_)
    (FusionFieldTheory.Dualizable.middle_unit T.toFunctor c m) d
  · let X₁ : (FinTensorCat.vect k).carrier := X
    let X₂ : (FinTensorCat.vect k).carrier := X'
    let g' : X₁ ⟶ X₂ := g
    change T.toFunctor.map ((c ⊙ₗ m) ⊴ᵣ g') ≫ T.toFunctor.map _ ≫ δₗ T.toFunctor c (m ⊙ᵣ X₂) ≫
        c ⊴ₗ δᵣ T.toFunctor m X₂ =
      (T.toFunctor.map _ ≫ δₗ T.toFunctor c (m ⊙ᵣ X₁) ≫ c ⊴ₗ δᵣ T.toFunctor m X₁) ≫
        c ⊴ₗ (T.toFunctor.obj m ⊴ᵣ g')
    rw [← T.toFunctor.map_comp_assoc, BimoduleCategory.middle_natural_right,
      T.toFunctor.map_comp_assoc, δₗ_naturality_right_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, δᵣ_naturality_right,
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
    rfl
  · let X₁ : (FinTensorCat.vect k).carrier := X
    let X₂ : (FinTensorCat.vect k).carrier := X'
    let g' : X₁ ⟶ X₂ := g
    change T.toFunctor.map ((c ⊙ₗ m) ⊴ᵣ g') ≫ δᵣ T.toFunctor (c ⊙ₗ m) X₂ ≫
        δₗ T.toFunctor c m ⊵ᵣ X₂ ≫ _ =
      (δᵣ T.toFunctor (c ⊙ₗ m) X₁ ≫ δₗ T.toFunctor c m ⊵ᵣ X₁ ≫ _) ≫
        c ⊴ₗ (T.toFunctor.obj m ⊴ᵣ g')
    rw [δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange_assoc,
      BimoduleCategory.middle_natural_right]
    simp only [Category.assoc]
    rfl

/-- **Vector spaces on the right.** When the right action is one of vector spaces, bimodule
endofunctors are module endofunctors. -/
theorem isEquivalence_toModuleEnd : (toModuleEnd M).IsEquivalence where
  full := ⟨fun {F G} ν => ⟨⟨ModuleEnd.natTrans ν.unmop,
    FinBimodCat.isBimoduleTransformation_of_left (M := M) (N := M) F G _ ν.unmop.2⟩, rfl⟩⟩
  essSurj := ⟨fun T => by
    obtain ⟨F, hF⟩ := exists_moduleEnd_eq T.unmop
    exact ⟨F, ⟨eqToIso (congrArg MonoidalOpposite.mop hF)⟩⟩⟩

end Vect

end Checks.ForgetRightAction
