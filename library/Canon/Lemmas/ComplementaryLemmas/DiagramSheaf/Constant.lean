import Canon.Lemmas.ComplementaryLemmas.DiagramSheaf.Stalk
import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Constant sheaves on a diagram of spaces

## Main results

* `ComplementaryLemmas.DiagramSheaf.isIso_toStalkConstant`: the stalks of the constant sheaf of a module.
* `ComplementaryLemmas.DiagramSheaf.isCartesian_constant`: constant sheaves are cartesian.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open TopCat.Sheaf.Microlocal (moduleStalk stalkTranspose germ_stalkTranspose)

noncomputable section

namespace ComplementaryLemmas.DiagramSheaf

variable {D : Type u} [SmallCategory D] (X : D ⥤ TopCat.{u}) {k : Type u} [Ring k]
  (M : ModuleCat.{u} k)

/-- The constant sheaf of a module on a diagram of spaces. -/
abbrev constant : DiagramSheaf X k :=
  (constantSheaf (DiagramOpen.grothendieckTopology X) (ModuleCat.{u} k)).obj M

/-- The stalks of a constant presheaf. -/
theorem isIso_germ_const {Y : TopCat.{u}} (y : Y) :
    IsIso (TopCat.Presheaf.germ ((Functor.const (Opens Y)ᵒᵖ).obj M) ⊤ y trivial) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b h => ?_, fun t => ?_⟩
  · obtain ⟨W, hW, i, j, e⟩ := TopCat.Presheaf.germ_eq _ y _ _ a b h
    exact e
  · obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
    exact ⟨s, (TopCat.Presheaf.germ_res_apply ((Functor.const (Opens Y)ᵒᵖ).obj M)
      (homOfLE le_top) y hU s).symm⟩

/-- The map from a module to the stalk at `x` of its constant sheaf. -/
def toStalkConstant {d : D} (x : X.obj d) :
    M ⟶ (moduleStalk k x).obj ((restrict X k d).obj (constant X M)) :=
  (toSheafify (DiagramOpen.grothendieckTopology X) ((Functor.const _).obj M)).app (op ⟨d, ⊤⟩) ≫
    TopCat.Presheaf.germ ((restrict X k d).obj (constant X M)).obj ⊤ x trivial

/-- The stalks of the constant sheaf of a module are this module. -/
theorem isIso_toStalkConstant {d : D} (x : X.obj d) : IsIso (toStalkConstant X M x) := by
  let P : (DiagramOpen X)ᵒᵖ ⥤ ModuleCat.{u} k := (Functor.const _).obj M
  let G := DiagramOpen.inclusion X d
  let J := Opens.grothendieckTopology (X.obj d)
  let K := DiagramOpen.grothendieckTopology X
  let η : G.op ⋙ P ⟶ ((restrict X k d).obj (constant X M)).obj :=
    Functor.whiskerLeft G.op (toSheafify K P)
  have hη : toSheafify J (G.op ⋙ P) ≫
      ((G.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} k) J K).hom.app P).hom =
        η := G.toSheafify_pullbackSheafificationCompatibility (ModuleCat.{u} k) J K P
  have h₁ : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map η) :=
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map_comp _ _).symm.trans (congrArg _ hη) ▸
      IsIso.comp_isIso'
        (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{u} k) (G.op ⋙ P))
        ((moduleStalk k x).mapIso
          ((G.pushforwardContinuousSheafificationCompatibility _ J K).app P)).isIso_hom
  have h₂ : toStalkConstant X M x = TopCat.Presheaf.germ ((Functor.const _).obj M) ⊤ x trivial ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map η :=
    (TopCat.Presheaf.stalkFunctor_map_germ ⊤ x trivial η).symm
  rw [h₂]
  exact IsIso.comp_isIso' (isIso_germ_const M x) h₁

/-- Constant sheaves are cartesian. -/
theorem isCartesian_constant : (constant X M).IsCartesian := by
  refine isCartesian_iff.2 fun d d' f x => ?_
  let F := constant X M
  let η := toSheafify (DiagramOpen.grothendieckTopology X) ((Functor.const _).obj M)
  let i : (⟨d, ⊤⟩ : DiagramOpen X) ⟶ ⟨d', ⊤⟩ := ⟨f, le_rfl⟩
  have hη : η.app (op ⟨d', ⊤⟩) ≫ F.obj.map i.op = η.app (op ⟨d, ⊤⟩) :=
    (η.naturality i.op).symm.trans (Category.id_comp _)
  have h : toStalkConstant X M (X.map f x) ≫ stalkTranspose (X.map f) (F.transition f).hom x =
      toStalkConstant X M x :=
    (Category.assoc _ _ _).trans ((congrArg (η.app (op ⟨d', ⊤⟩) ≫ ·)
      (germ_stalkTranspose (F.transition f).hom x ⊤ trivial)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ TopCat.Presheaf.germ
          ((restrict X k d).obj F).obj ⊤ x trivial) hη)))
  have h₁ := isIso_toStalkConstant X M (X.map f x)
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (toStalkConstant X M (X.map f x)) _ h₁
    (h ▸ isIso_toStalkConstant X M x)

end ComplementaryLemmas.DiagramSheaf
