import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.WithTerminal.Basic

universe w v u v' u'

open CategoryTheory Limits Simplicial
open scoped CategoryTheory.Bicategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

noncomputable def SimplicialObject.colimitRealization (X : SimplicialObject C) [HasColimit X] : C :=
  colimit X

noncomputable def CosimplicialObject.limitTotalization (X : CosimplicialObject C) [HasLimit X] :
    C :=
  limit X

namespace Pseudofunctor
variable {I : Type u} [Category.{v} I]

structure LaxSection (F : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}) where
  obj (i : I) : F.obj ⟨i⟩
  map {i j : I} (f : i ⟶ j) : (F.map f.toLoc).toFunctor.obj (obj i) ⟶ obj j
  map_id (i : I) : map (𝟙 i) = (F.mapId ⟨i⟩).hom.toNatTrans.app (obj i)
  map_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = (F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (obj i) ≫
      (F.map g.toLoc).toFunctor.map (map f) ≫ map g

@[ext]
structure LaxSection.Hom {F : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}} (K L : LaxSection F) where
  app (i : I) : K.obj i ⟶ L.obj i
  naturality {i j : I} (f : i ⟶ j) :
    K.map f ≫ app j = (F.map f.toLoc).toFunctor.map (app i) ≫ L.map f

instance (F : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}) : Category (LaxSection F) where
  Hom := LaxSection.Hom
  id K :=
    { app := fun i => 𝟙 (K.obj i)
      naturality := fun f => by
        simp only [Category.comp_id, Functor.map_id, Category.id_comp] }
  comp α β :=
    { app := fun i => α.app i ≫ β.app i
      naturality := fun f => by
        simp only [Functor.map_comp, Category.assoc, ← β.naturality, reassoc_of% α.naturality] }
  id_comp _ := LaxSection.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := LaxSection.Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := LaxSection.Hom.ext (funext fun _ => Category.assoc _ _ _)

def LaxSection.isCartesian (F : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}) :
    ObjectProperty (LaxSection F) :=
  fun K => ∀ ⦃i j : I⦄ (f : i ⟶ j), IsIso (K.map f)

abbrev StrictSimplicialSystem (D : LocallyDiscrete SemiSimplexCategory ⥤ᵖ Cat.{v', u'}) :=
  LaxSection D

abbrev Tot (F : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}) := (LaxSection.isCartesian F).FullSubcategory

namespace Tot
variable (F : LocallyDiscrete I ⥤ᵖ Cat.{v', u'})

def eval (i : I) : Tot F ⥤ F.obj ⟨i⟩ where
  obj K := K.obj.obj i
  map α := α.hom.app i
  map_id _ := rfl
  map_comp _ _ := rfl

def evalTrans {i j : I} (f : i ⟶ j) : eval F i ⋙ (F.map f.toLoc).toFunctor ⟶ eval F j where
  app K := K.obj.map f
  naturality _ _ α := (α.hom.naturality f).symm

noncomputable def evalRight (i : I) [(eval F i).IsLeftAdjoint] : F.obj ⟨i⟩ ⥤ Tot F :=
  (eval F i).rightAdjoint

noncomputable def evalRightTrans {i j : I} (f : i ⟶ j) [(eval F i).IsLeftAdjoint]
    [(eval F j).IsLeftAdjoint] [(F.map f.toLoc).toFunctor.IsLeftAdjoint] :
    evalRight F j ⟶ (F.map f.toLoc).toFunctor.rightAdjoint ⋙ evalRight F i :=
  conjugateEquiv (Adjunction.ofIsLeftAdjoint (eval F j))
    ((Adjunction.ofIsLeftAdjoint (eval F i)).comp (Adjunction.ofIsLeftAdjoint _)) (evalTrans F f)

end Tot
end Pseudofunctor

def _root_.SimplexCategory.leftJoinZero : SimplexCategory ⥤ SimplexCategory where
  obj x := AugmentedSimplexCategory.tensorObjOf ⦋0⦌ x
  map f := AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) f
  map_id x := AugmentedSimplexCategory.tensor_id (WithInitial.of ⦋0⦌) (WithInitial.of x)
  map_comp f g := by
    have h := AugmentedSimplexCategory.tensorHom_comp_tensorHom (𝟙 (WithInitial.of ⦋0⦌))
      (WithInitial.incl.map f) (𝟙 (WithInitial.of ⦋0⦌)) (WithInitial.incl.map g)
    rw [Category.id_comp] at h
    exact h.symm

def _root_.AugmentedSimplexCategory.leftJoinZero : AugmentedSimplexCategory ⥤ SimplexCategory :=
  WithInitial.lift SimplexCategory.leftJoinZero (fun x => AugmentedSimplexCategory.inl' ⦋0⦌ x)
    fun _ _ f => by
    have h := AugmentedSimplexCategory.inl_comp_tensorHom (𝟙 (WithInitial.of ⦋0⦌))
      (WithInitial.incl.map f)
    rw [Category.id_comp] at h
    exact h

def _root_.SimplexCategory.toLeftJoinZero : 𝟭 SimplexCategory ⟶ SimplexCategory.leftJoinZero where
  app x := AugmentedSimplexCategory.inr' ⦋0⦌ x
  naturality _ _ f := (AugmentedSimplexCategory.inr_comp_tensorHom (𝟙 (WithInitial.of ⦋0⦌))
    (WithInitial.incl.map f)).symm

def _root_.SimplexCategory.leftJoinZeroCodegeneracy (x : SimplexCategory) :
    SimplexCategory.leftJoinZero.obj (SimplexCategory.leftJoinZero.obj x) ⟶
      SimplexCategory.leftJoinZero.obj x :=
  eqToHom (congrArg (fun n => SimplexCategory.mk (n + 1))
    (Nat.zero_add (SimplexCategory.leftJoinZero.obj x).len)) ≫
    SimplexCategory.σ 0

def Pseudofunctor.decalage (C : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'}) :
    LocallyDiscrete AugmentedSimplexCategory ⥤ᵖ Cat.{v', u'} :=
  AugmentedSimplexCategory.leftJoinZero.toPseudofunctor.comp C

def Pseudofunctor.decalageInclusion (C : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'})
    (x : SimplexCategory) : C.obj ⟨x⟩ ⟶ C.obj ⟨SimplexCategory.leftJoinZero.obj x⟩ :=
  C.map (SimplexCategory.toLeftJoinZero.app x).toLoc

def Pseudofunctor.decalageInclusionIso (C : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'})
    {x y : SimplexCategory} (f : x ⟶ y) : C.map f.toLoc ≫ decalageInclusion C y ≅
      decalageInclusion C x ≫ C.map (SimplexCategory.leftJoinZero.map f).toLoc :=
  (C.mapComp f.toLoc _).symm ≪≫ eqToIso (congrArg (fun g => C.map (Quiver.Hom.toLoc g))
    (SimplexCategory.toLeftJoinZero.naturality f)) ≪≫ C.mapComp _ _

namespace Pseudofunctor

set_option backward.isDefEq.respectTransparency false in
open SimplexCategory in
private lemma decalageInclusionIso_eq (C : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'})
    {x y : SimplexCategory} (f : x ⟶ y) :
    decalageInclusionIso C f = (C.mapComp' f.toLoc (toLeftJoinZero.app y).toLoc
      (f ≫ toLeftJoinZero.app y).toLoc rfl).symm ≪≫
      C.mapComp' (toLeftJoinZero.app x).toLoc (leftJoinZero.map f).toLoc
        (f ≫ toLeftJoinZero.app y).toLoc
        (congrArg Quiver.Hom.toLoc (toLeftJoinZero.naturality f)).symm := by
  ext : 1
  simp only [decalageInclusionIso, Functor.id_obj, Quiver.Hom.comp_toLoc, Iso.trans_hom,
    Iso.symm_hom, eqToIso.hom, mapComp', eqToIso_refl, Functor.mapIso_refl, Iso.trans_symm,
    Iso.trans_assoc, Iso.refl_inv, Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map,
    PrelaxFunctor.map₂_eqToHom, Iso.cancel_iso_inv_left]
  erw [Category.id_comp]
  rfl

open SimplexCategory in
private lemma decalageInclusionIso_id (C : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'})
    (x : SimplexCategory) :
    (decalageInclusionIso C (𝟙 x)).hom ≫ decalageInclusion C x ◁
      (C.mapId' (leftJoinZero.map (𝟙 x)).toLoc
        (congrArg Quiver.Hom.toLoc (leftJoinZero.map_id x))).hom =
    (C.mapId ⟨x⟩).hom ▷ decalageInclusion C x ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have h₂ : ∀ {a b : LocallyDiscrete SimplexCategory} (f : a ⟶ b) (g : b ⟶ b)
      (hg : g = 𝟙 b) (h : f ≫ g = f),
      (C.mapComp' f g f h).hom ≫ C.map f ◁ (C.mapId' g hg).hom = (ρ_ _).inv := by
    intro a b f g hg h
    subst hg
    simp only [mapComp'_comp_id_hom, mapId'_eq_mapId, Category.assoc,
      Bicategory.whiskerLeft_inv_hom, Category.comp_id]
  simp only [decalageInclusionIso_eq, decalageInclusion, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  erw [mapComp'_id_comp_inv, h₂]
  exact Category.assoc _ _ _

open SimplexCategory in
private lemma decalageInclusionIso_comp (C : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'})
    {x y z : SimplexCategory} (f : x ⟶ y) (g : y ⟶ z) :
    (decalageInclusionIso C (f ≫ g)).hom ≫ decalageInclusion C x ◁
      (C.mapComp' (leftJoinZero.map f).toLoc (leftJoinZero.map g).toLoc
        (leftJoinZero.map (f ≫ g)).toLoc
        (congrArg Quiver.Hom.toLoc (leftJoinZero.map_comp f g)).symm).hom =
    (C.mapComp f.toLoc g.toLoc).hom ▷ decalageInclusion C z ≫ (α_ _ _ _).hom ≫
      C.map f.toLoc ◁ (decalageInclusionIso C g).hom ≫ (α_ _ _ _).inv ≫
      (decalageInclusionIso C f).hom ▷ C.map (leftJoinZero.map g).toLoc ≫ (α_ _ _ _).hom := by
  have hf : (toLeftJoinZero.app x).toLoc ≫ (leftJoinZero.map f).toLoc =
      (f ≫ toLeftJoinZero.app y).toLoc :=
    (congrArg Quiver.Hom.toLoc (toLeftJoinZero.naturality f)).symm
  have hg : (toLeftJoinZero.app y).toLoc ≫ (leftJoinZero.map g).toLoc =
      (g ≫ toLeftJoinZero.app z).toLoc :=
    (congrArg Quiver.Hom.toLoc (toLeftJoinZero.naturality g)).symm
  have hfg : (leftJoinZero.map f).toLoc ≫ (leftJoinZero.map g).toLoc =
      (leftJoinZero.map (f ≫ g)).toLoc :=
    (congrArg Quiver.Hom.toLoc (leftJoinZero.map_comp f g)).symm
  simp only [decalageInclusionIso_eq, decalageInclusion, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
  rw [C.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom (f₀₁ := (toLeftJoinZero.app x).toLoc)
    (f₁₂ := (leftJoinZero.map f).toLoc) (f₂₃ := (leftJoinZero.map g).toLoc)
    (f₀₂ := (f ≫ toLeftJoinZero.app y).toLoc) (f₁₃ := (leftJoinZero.map (f ≫ g)).toLoc)
    (h₀₂ := hf) (h₁₃ := hfg)]
  rw [C.mapComp'₀₂₃_inv (f₀₁ := f.toLoc) (f₁₂ := g.toLoc) (f₂₃ := (toLeftJoinZero.app z).toLoc)
    (f₀₂ := (f ≫ g).toLoc) (f₁₃ := (g ≫ toLeftJoinZero.app z).toLoc) (h₀₂ := rfl) (h₁₃ := rfl)]
  rw [C.mapComp'₀₂₃_hom (f₀₁ := f.toLoc) (f₁₂ := (toLeftJoinZero.app y).toLoc)
    (f₂₃ := (leftJoinZero.map g).toLoc) (f₀₂ := (f ≫ toLeftJoinZero.app y).toLoc)
    (f₁₃ := (g ≫ toLeftJoinZero.app z).toLoc) (h₀₂ := rfl) (h₁₃ := hg)]
  · simp only [Quiver.Hom.comp_toLoc, Functor.id_obj, mapComp'_eq_mapComp, Category.assoc,
      Iso.inv_hom_id_assoc]
  all_goals try simp only [← Quiver.Hom.comp_toLoc]
  all_goals try congr 1
  all_goals
    first
    | exact (toLeftJoinZero.naturality _).symm
    | simp only [Category.assoc, ← toLeftJoinZero.naturality, Functor.id_map]

set_option backward.isDefEq.respectTransparency false in
def decalageTrans (C : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'}) :
    StrongTrans C (SimplexCategory.leftJoinZero.toPseudofunctor.comp C) where
  app x := decalageInclusion C x.as
  naturality f := decalageInclusionIso C f.as
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  naturality_id a := decalageInclusionIso_id C a.as
  naturality_comp f g := decalageInclusionIso_comp C f.as g.as

section
variable {I : Type u} [Category.{v} I] {F G : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}}

@[simps]
def LaxSection.pushforward (η : StrongTrans F G) (K : LaxSection F) : LaxSection G where
  obj i := (η.app ⟨i⟩).toFunctor.obj (K.obj i)
  map {i j} f := (η.naturality f.toLoc).inv.toNatTrans.app (K.obj i) ≫
    (η.app ⟨j⟩).toFunctor.map (K.map f)
  map_id i := by
    simp only [Quiver.Hom.id_toLoc, Cat.Hom.comp_toFunctor, Functor.comp_obj,
      StrongTrans.naturality_id_inv_app, Cat.Hom.id_toFunctor, Functor.id_obj, K.map_id,
      Category.assoc, ← Functor.map_comp, ← Cat.Hom₂.comp_app, Iso.inv_hom_id,
      Cat.Hom.toNatTrans_id, NatTrans.id_app, Functor.map_id, Category.comp_id]
  map_comp {i j k} f g := by
    rw [K.map_comp]
    simp only [Functor.map_comp, ← Cat.Hom.comp_map, Category.assoc, NatTrans.naturality_assoc]
    simp only [Quiver.Hom.comp_toLoc, Cat.Hom.comp_toFunctor, Functor.comp_obj,
      StrongTrans.naturality_comp_inv_app, Category.assoc, ← Functor.map_comp,
      ← reassoc_of% Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom.toNatTrans_id, NatTrans.id_app,
      Category.id_comp, Functor.comp_map]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simps]
def LaxSection.pushforwardFunctor (η : StrongTrans F G) : LaxSection F ⥤ LaxSection G where
  obj := LaxSection.pushforward η
  map {K L} α :=
    { app i := (η.app ⟨i⟩).toFunctor.map (α.app i)
      naturality {i j} f := by
        dsimp only [pushforward_map]
        rw [Category.assoc, ← Functor.map_comp, α.naturality, Functor.map_comp]
        erw [← NatTrans.naturality_assoc]
        rfl }
  map_id K := LaxSection.Hom.ext (funext fun i => (η.app ⟨i⟩).toFunctor.map_id _)
  map_comp α β := LaxSection.Hom.ext (funext fun i => (η.app ⟨i⟩).toFunctor.map_comp _ _)

def Tot.map (η : StrongTrans F G) : Tot F ⥤ Tot G :=
  (LaxSection.isCartesian G).lift ((LaxSection.isCartesian F).ι ⋙ LaxSection.pushforwardFunctor η)
    fun K i j f => by
      have := K.property f
      change IsIso ((η.naturality f.toLoc).inv.toNatTrans.app (K.obj.obj i) ≫
        (η.app ⟨j⟩).toFunctor.map (K.obj.map f))
      infer_instance

end

def decalageTot (C : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'}) :
    Tot C ⥤ Tot (SimplexCategory.leftJoinZero.toPseudofunctor.comp C) :=
  Tot.map (decalageTrans C)

end Pseudofunctor

structure ComparisonSystem {ι : Type w} (D : ι → Type u) [∀ U, Category.{v} (D U)] where
  functor (U U' : ι) : D U ⥤ D U'
  idIso (U : ι) : functor U U ≅ 𝟭 (D U)
  compIso (U U' U'' : ι) : functor U U'' ≅ functor U U' ⋙ functor U' U''
  id_comp (U U' : ι) (x : D U) :
    (compIso U U U').hom.app x ≫ (functor U U').map ((idIso U).hom.app x) = 𝟙 _
  comp_id (U U' : ι) (x : D U) :
    (compIso U U' U').hom.app x ≫ (idIso U').hom.app ((functor U U').obj x) = 𝟙 _
  assoc (U U' U'' U''' : ι) (x : D U) :
    (compIso U U' U''').hom.app x ≫ (compIso U' U'' U''').hom.app ((functor U U').obj x) =
      (compIso U U'' U''').hom.app x ≫ (functor U'' U''').map ((compIso U U' U'').hom.app x)

end CategoryTheory
