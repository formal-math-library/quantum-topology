/-
Tests for module natural transformations.
-/
import Canon.CategoryTheory.Monoidal.Module.Transformation
import Canon.CategoryTheory.Monoidal.Module.Finite
import Canon.Models.RepZModTwoRat
import Canon.TensorCat.BimoduleFunctor
import Canon.TensorCat.ModuleEnd
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Tests for `CategoryTheory.NatTrans.IsLeftModuleTransformation`

* Other forms: with the inverses `μₗ` of the structure isomorphisms the condition reads
  `(c ⊙ₗ η_m) ≫ μₗ G c m = μₗ F c m ≫ η_{c ⊙ₗ m}` (`isLeftModuleTransformation_iff_μₗ`), which is
  `NatTrans.IsLeftLinear` (`isLeftModuleTransformation_iff_isLeftLinear`); a bimodule
  transformation is a left module transformation that satisfies the same condition for the right
  action (`isBimoduleTransformation_iff`); the morphisms of the category of module endofunctors
  `TensorCat.ModuleEnd` are the left module transformations (`exists_natTrans_eq_iff`).
* Properties: identities, composites and inverses of left module transformations are left module
  transformations (`isLeftModuleTransformation_id`, `isLeftModuleTransformation_comp`,
  `isLeftModuleTransformation_inv`).
* The regular module: for the identity functor of `C`, acted on by itself, the condition reads
  `η_{c ⊗ m} = c ⊗ η_m` (`isLeftModuleTransformation_id_regular_iff`), so that `η` is determined
  by its value at the unit object (`app_eq_of_isLeftModuleTransformation_id`).
* Examples: a morphism `f : X ⟶ Y` gives the left module transformation `− ⊗ f` from `− ⊗ X` to
  `− ⊗ Y` (`isLeftModuleTransformation_tensoringRight_map`); the zero transformation of the
  identity functor of the rational vector spaces is a left module transformation that is not an
  isomorphism (`exists_isLeftModuleTransformation_not_isIso`).
* Something that fails: on the representations of the group of order two over `ℚ` the action of
  the generator is a natural endomorphism of the identity functor that is not a left module
  transformation (`not_isLeftModuleTransformation_genEnd`,
  `not_forall_isLeftModuleTransformation`).
-/

namespace CategoryTheory.ModuleTransformationSanity

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear
open Canon.Models.RepZModTwoRat

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  {F G H : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C] [H.LeftLinear C]

/-- With the inverses `μₗ F c m : c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` of the structure isomorphisms, `η` is a
left module transformation exactly when `(c ⊙ₗ η_m) ≫ μₗ G c m = μₗ F c m ≫ η_{c ⊙ₗ m}`. -/
theorem isLeftModuleTransformation_iff_μₗ (η : F ⟶ G) :
    NatTrans.IsLeftModuleTransformation C η ↔
      ∀ (c : C) (m : M), c ⊴ₗ η.app m ≫ μₗ G c m = μₗ F c m ≫ η.app (c ⊙ₗ m) := by
  refine forall_congr' fun c => forall_congr' fun m => ⟨fun h => ?_, fun h => ?_⟩
  · calc c ⊴ₗ η.app m ≫ μₗ G c m
          = μₗ F c m ≫ (δₗ F c m ≫ c ⊴ₗ η.app m) ≫ μₗ G c m := by
            rw [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc]
      _ = μₗ F c m ≫ (η.app (c ⊙ₗ m) ≫ δₗ G c m) ≫ μₗ G c m := by rw [h]
      _ = μₗ F c m ≫ η.app (c ⊙ₗ m) := by
            rw [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]
  · calc δₗ F c m ≫ c ⊴ₗ η.app m
          = δₗ F c m ≫ (c ⊴ₗ η.app m ≫ μₗ G c m) ≫ δₗ G c m := by
            rw [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]
      _ = δₗ F c m ≫ (μₗ F c m ≫ η.app (c ⊙ₗ m)) ≫ δₗ G c m := by rw [h]
      _ = η.app (c ⊙ₗ m) ≫ δₗ G c m := by
            rw [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc]

/-- The left module transformations are the natural transformations that are left linear in the
sense of `NatTrans.IsLeftLinear`, which states the condition with the morphisms `μₗ`. -/
theorem isLeftModuleTransformation_iff_isLeftLinear (η : F ⟶ G) :
    NatTrans.IsLeftModuleTransformation C η ↔ NatTrans.IsLeftLinear C η :=
  isLeftModuleTransformation_iff_μₗ η

/-- The identity of a left module functor is a left module transformation. -/
theorem isLeftModuleTransformation_id (F : M ⥤ N) [F.LeftLinear C] :
    NatTrans.IsLeftModuleTransformation C (𝟙 F) := fun c m => by
  rw [NatTrans.id_app, NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.comp_id,
    Category.id_comp]

/-- Left module transformations compose. -/
theorem isLeftModuleTransformation_comp {η : F ⟶ G} {θ : G ⟶ H}
    (hη : NatTrans.IsLeftModuleTransformation C η)
    (hθ : NatTrans.IsLeftModuleTransformation C θ) :
    NatTrans.IsLeftModuleTransformation C (η ≫ θ) := fun c m => by
  rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
    reassoc_of% (hη c m), hθ c m, Category.assoc]

/-- The inverse of a natural isomorphism that is a left module transformation is a left module
transformation. -/
theorem isLeftModuleTransformation_inv (e : F ≅ G)
    (h : NatTrans.IsLeftModuleTransformation C e.hom) :
    NatTrans.IsLeftModuleTransformation C e.inv := fun c m => by
  rw [← cancel_epi (e.hom.app (c ⊙ₗ m)), ← reassoc_of% (h c m),
    ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_app,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id, Iso.hom_inv_id_app_assoc]

end General

section Bimodule

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
  {F G : M ⥤ N} [F.LeftLinear C] [F.RightLinear D] [G.LeftLinear C] [G.RightLinear D]

/-- A bimodule transformation is a left module transformation that satisfies the same condition
for the right action. -/
theorem isBimoduleTransformation_iff (η : F ⟶ G) :
    TensorCat.IsBimoduleTransformation C D η ↔
      NatTrans.IsLeftModuleTransformation C η ∧
        ∀ (m : M) (d : D), δᵣ F m d ≫ η.app m ⊵ᵣ d = η.app (m ⊙ᵣ d) ≫ δᵣ G m d :=
  Iff.rfl

end Bimodule

section ModuleEnd

variable {k : Type u} [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The morphisms of the category `TensorCat.ModuleEnd k C M` of module endofunctors of `M` are
the left module transformations: a natural transformation between two module endofunctors
underlies a morphism exactly when it is a left module transformation. -/
theorem exists_natTrans_eq_iff (F G : TensorCat.ModuleEnd k C M) (η : F.toFunctor ⟶ G.toFunctor) :
    (∃ f : F ⟶ G, TensorCat.ModuleEnd.natTrans f = η) ↔
      NatTrans.IsLeftModuleTransformation C η :=
  ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun h => ⟨⟨η, h⟩, rfl⟩⟩

end ModuleEnd

section Regular

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The identity functor is a left module functor for the regular left action: its structure
isomorphism is the identity of `c ⊗ m`. -/
@[reducible] def idLeftLinear : (𝟭 C).LeftLinear C where
  μₗ c m := 𝟙 (c ⊗ m)
  δₗ c m := 𝟙 (c ⊗ m)
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

variable {C}

/-- `− ⊗ X` is a left module functor for the regular left action: its structure isomorphism is
the associator `(c ⊗ m) ⊗ X ≅ c ⊗ (m ⊗ X)`. -/
@[reducible] def tensorRightLeftLinear (X : C) : (tensorRight X).LeftLinear C where
  μₗ c m := (α_ c m X).inv
  δₗ c m := (α_ c m X).hom
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

/-- For the regular left action and the identity functor, a left module transformation is a
natural transformation `η` with `η_{c ⊗ m} = c ⊗ η_m`. -/
theorem isLeftModuleTransformation_id_regular_iff (η : 𝟭 C ⟶ 𝟭 C) :
    letI := idLeftLinear C
    NatTrans.IsLeftModuleTransformation C η ↔ ∀ c m : C, c ◁ η.app m = η.app (c ⊗ m) := by
  refine forall_congr' fun c => forall_congr' fun m => ?_
  change 𝟙 _ ≫ c ◁ η.app m = η.app (c ⊗ m) ≫ 𝟙 _ ↔ _
  rw [Category.comp_id, Category.id_comp]

/-- A left module transformation of the identity functor, for the regular left action, is
determined by its value at the unit object. -/
theorem app_eq_of_isLeftModuleTransformation_id {η : 𝟭 C ⟶ 𝟭 C}
    (h : letI := idLeftLinear C; NatTrans.IsLeftModuleTransformation C η) (c : C) :
    η.app c = (ρ_ c).inv ≫ c ◁ η.app (𝟙_ C) ≫ (ρ_ c).hom := by
  rw [(isLeftModuleTransformation_id_regular_iff η).mp h c (𝟙_ C)]
  have := η.naturality (ρ_ c).hom
  simp only [Functor.id_obj, Functor.id_map] at this
  rw [← this, Iso.inv_hom_id_assoc]

/-- A morphism `f : X ⟶ Y` gives a left module transformation `− ⊗ f` from `− ⊗ X` to `− ⊗ Y`,
for the regular left action. -/
theorem isLeftModuleTransformation_tensoringRight_map {X Y : C} (f : X ⟶ Y) :
    letI := tensorRightLeftLinear X
    letI := tensorRightLeftLinear Y
    NatTrans.IsLeftModuleTransformation C ((tensoringRight C).map f) := fun c m =>
  (associator_naturality_right c m f).symm

end Regular

section Rep

/-- On every rational representation of the group of order two the generator acts by a morphism
of representations, and these morphisms form a natural endomorphism of the identity functor. -/
noncomputable def genEnd : 𝟭 (FDRep ℚ G2) ⟶ 𝟭 (FDRep ℚ G2) where
  app X := ⟨Action.ρ X gen, fun h => by
    have h1 := (Action.ρ X).map_mul h gen
    have h2 := (Action.ρ X).map_mul gen h
    rw [mul_comm] at h1
    exact (h2.symm.trans h1 :)⟩
  naturality X Y f := by
    apply Action.Hom.ext
    exact (f.comm gen).symm

/-- The value of `genEnd` at a representation is the action of the generator. -/
theorem genEnd_app_hom (X : FDRep ℚ G2) : (genEnd.app X).hom = Action.ρ X gen := rfl

/-- The action of the generator is not a left module transformation of the identity functor of
`Rep_ℚ(ℤ/2)`, for the regular left action: on `sign ⊗ 𝟙` the generator acts by `-1`, while
`sign ⊗ (the action on 𝟙)` is the identity. -/
theorem not_isLeftModuleTransformation_genEnd :
    letI := idLeftLinear (FDRep ℚ G2)
    ¬ NatTrans.IsLeftModuleTransformation (FDRep ℚ G2) genEnd := by
  intro h
  have h1 := (isLeftModuleTransformation_id_regular_iff genEnd).mp h sign (𝟙_ (FDRep ℚ G2))
  have h2 := congrArg Action.Hom.hom h1
  rw [Action.whiskerLeft_hom, genEnd_app_hom, genEnd_app_hom, Action.tensor_ρ,
    action_rho_sign_gen, Action.tensorUnit_ρ] at h2
  have e1 : sign.V ◁ 𝟙 (𝟙_ (FGModuleCat ℚ)) = 𝟙 (sign.V ⊗ 𝟙_ (FGModuleCat ℚ)) :=
    whiskerLeft_id _ _
  have e2 : ((-1 : ℚ) • 𝟙 sign.V) ⊗ₘ 𝟙 (𝟙_ (FGModuleCat ℚ)) =
      (-1 : ℚ) • 𝟙 (sign.V ⊗ 𝟙_ (FGModuleCat ℚ)) := by
    rw [tensorHom_id, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  replace h2 : 𝟙 (sign.V ⊗ 𝟙_ (FGModuleCat ℚ)) = (-1 : ℚ) • 𝟙 (sign.V ⊗ 𝟙_ (FGModuleCat ℚ)) :=
    e1.symm.trans (h2.trans e2)
  have h3 : 𝟙 sign.V = (-1 : ℚ) • 𝟙 sign.V := by
    have := congrArg (fun f => (ρ_ sign.V).inv ≫ f ≫ (ρ_ sign.V).hom) h2
    rwa [Category.id_comp, Iso.inv_hom_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Iso.inv_hom_id] at this
  have h4 := congrArg (fun f : sign.V ⟶ sign.V => (f.hom.hom : ℚ →ₗ[ℚ] ℚ) (1 : ℚ)) h3
  have h5 : (1 : ℚ) = (-1 : ℚ) • (1 : ℚ) := h4
  norm_num at h5

/-- Not every natural transformation between left module functors on the regular module
`Rep_ℚ(ℤ/2)` is a left module transformation. -/
theorem not_forall_isLeftModuleTransformation :
    ¬ ∀ (F G : FDRep ℚ (Multiplicative (ZMod 2)) ⥤ FDRep ℚ (Multiplicative (ZMod 2)))
        [F.LeftLinear (FDRep ℚ (Multiplicative (ZMod 2)))]
        [G.LeftLinear (FDRep ℚ (Multiplicative (ZMod 2)))] (η : F ⟶ G),
        NatTrans.IsLeftModuleTransformation (FDRep ℚ (Multiplicative (ZMod 2))) η := fun h =>
  not_isLeftModuleTransformation_genEnd
    (@h (𝟭 _) (𝟭 _) (idLeftLinear _) (idLeftLinear _) genEnd)

end Rep

section Vect

/-- A left module transformation need not be an isomorphism: the zero transformation of the
identity functor of the rational vector spaces, acted on by themselves, is one. -/
theorem exists_isLeftModuleTransformation_not_isIso :
    ∃ (F G : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ) (_ : F.LeftLinear (ModuleCat.{0} ℚ))
      (_ : G.LeftLinear (ModuleCat.{0} ℚ)) (η : F ⟶ G),
      NatTrans.IsLeftModuleTransformation (ModuleCat.{0} ℚ) η ∧ ¬ IsIso η := by
  refine ⟨𝟭 _, 𝟭 _, idLeftLinear _, idLeftLinear _, 0, ?_, ?_⟩
  · rw [isLeftModuleTransformation_id_regular_iff]
    intro c m
    rw [NatTrans.app_zero, NatTrans.app_zero, MonoidalPreadditive.whiskerLeft_zero]
  · intro h
    have h1 : (0 : 𝟭 (ModuleCat.{0} ℚ) ⟶ 𝟭 (ModuleCat.{0} ℚ)) ≫ inv 0 = 𝟙 _ := IsIso.hom_inv_id 0
    rw [Limits.zero_comp] at h1
    have h2 := congrArg (fun θ : 𝟭 (ModuleCat.{0} ℚ) ⟶ 𝟭 (ModuleCat.{0} ℚ) =>
      (θ.app (ModuleCat.of ℚ ℚ)).hom (1 : ℚ)) h1
    have h3 : (0 : ℚ) = 1 := h2
    exact zero_ne_one h3

end Vect

end CategoryTheory.ModuleTransformationSanity
