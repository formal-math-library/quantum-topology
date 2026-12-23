import Canon.CategoryTheory.Monoidal.Fusion.Grading
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.CategoryTheory.Monoidal.Discrete


noncomputable section

universe w w' w'' v v' u u'

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Limits

namespace MonoidalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

structure TensorAutoequivalence where
  toFunctor : C ⥤ C
  monoidal : toFunctor.Monoidal := by infer_instance
  isEquivalence : toFunctor.IsEquivalence := by infer_instance
  additive : toFunctor.Additive := by infer_instance
  linear : toFunctor.Linear k := by infer_instance

attribute [instance] TensorAutoequivalence.monoidal TensorAutoequivalence.isEquivalence
  TensorAutoequivalence.additive TensorAutoequivalence.linear

namespace TensorAutoequivalence

variable {k C}

@[ext]
structure Hom (F G : TensorAutoequivalence k C) where
  iso : F.toFunctor ≅ G.toFunctor
  isMonoidal : NatTrans.IsMonoidal iso.hom := by infer_instance

attribute [instance] Hom.isMonoidal

instance category : Category (TensorAutoequivalence k C) where
  Hom := Hom
  id F := { iso := Iso.refl F.toFunctor, isMonoidal := NatTrans.IsMonoidal.id }
  comp α β := { iso := α.iso ≪≫ β.iso
                isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (α.iso.hom ≫ β.iso.hom)) }
  id_comp _ := Hom.ext (Iso.refl_trans _)
  comp_id _ := Hom.ext (Iso.trans_refl _)
  assoc _ _ _ := Hom.ext (Iso.trans_assoc _ _ _)



@[ext] lemma hom_ext {F G : TensorAutoequivalence k C} {α β : F ⟶ G}
    (h : ∀ X, α.iso.hom.app X = β.iso.hom.app X) : α = β :=
  Hom.ext (Iso.ext (NatTrans.ext (funext h)))


@[simp] lemma id_iso_hom_app (F : TensorAutoequivalence k C) (X : C) :
    (𝟙 F : F ⟶ F).iso.hom.app X = 𝟙 _ := rfl

@[simp] lemma comp_iso_hom_app {F G H : TensorAutoequivalence k C} (α : F ⟶ G) (β : G ⟶ H)
    (X : C) : (α ≫ β).iso.hom.app X = α.iso.hom.app X ≫ β.iso.hom.app X := rfl


def isoMk {F G : TensorAutoequivalence k C} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : F ≅ G where
  hom := { iso := e }
  inv := { iso := e.symm, isMonoidal := inferInstanceAs (NatTrans.IsMonoidal e.inv) }

instance monoidalCategory : MonoidalCategory (TensorAutoequivalence k C) where
  tensorObj F G := { toFunctor := G.toFunctor ⋙ F.toFunctor }
  whiskerLeft F G G' β := { iso := Functor.isoWhiskerRight β.iso F.toFunctor, isMonoidal :=
    (by exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight β.iso.hom F.toFunctor))) }
  whiskerRight {F F'} α G := { iso := Functor.isoWhiskerLeft G.toFunctor α.iso, isMonoidal :=
    (by exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft G.toFunctor α.iso.hom))) }
  tensorUnit := { toFunctor := 𝟭 C }
  associator F G H := (isoMk (Functor.associator H.toFunctor G.toFunctor F.toFunctor)).symm
  leftUnitor F := isoMk (Functor.rightUnitor F.toFunctor)
  rightUnitor F := isoMk (Functor.leftUnitor F.toFunctor)
  associator_naturality _ _ _ := by
    ext
    simp only [Functor.comp_obj, isoMk, Iso.symm_mk, Category.assoc, comp_iso_hom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.comp_map, Iso.symm_hom, Functor.associator_inv_app,
      Category.comp_id, Functor.map_comp, Category.id_comp]
  leftUnitor_naturality _ := by
    ext
    simp only [Functor.comp_obj, Functor.id_obj, isoMk, comp_iso_hom_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.id_map,
      Functor.rightUnitor_hom_app, Category.comp_id, Category.id_comp]
  rightUnitor_naturality _ := by
    ext
    simp only [Functor.comp_obj, Functor.id_obj, isoMk, comp_iso_hom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.leftUnitor_hom_app,
      Category.comp_id, Category.id_comp]
  pentagon _ _ _ _ := by
    ext
    simp only [Functor.comp_obj, isoMk, Iso.symm_mk, comp_iso_hom_app,
      Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.whiskerLeft_app,
      Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.map_id, Category.comp_id]
  triangle _ _ := by
    ext
    simp only [Functor.comp_obj, Functor.id_obj, isoMk, Iso.symm_mk, comp_iso_hom_app,
      Iso.symm_hom, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.rightUnitor_hom_app, Functor.map_id, Category.comp_id,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.leftUnitor_hom_app]

end TensorAutoequivalence

end MonoidalCategory

variable (k : Type w) [Field k] (k' : Type w'') [Field k'] [Algebra k k'] {C : Type u}
  [Category.{v} C] [Abelian C] [CategoryTheory.Linear k C] {D : Type u'} [Category.{v'} D]
  [Abelian D] [CategoryTheory.Linear k' D]

structure Functor.IsExtensionOfScalars (E : C ⥤ D) : Prop where
  isLocallyFiniteAbelian : IsLocallyFiniteAbelian k' D
  additive : E.Additive
  map_smul (r : k) {X Y : C} (f : X ⟶ Y) : E.map (r • f) = algebraMap k k' r • E.map f
  preservesFiniteLimits : PreservesFiniteLimits E
  preservesFiniteColimits : PreservesFiniteColimits E
  exists_basis (X Y : C) : ∃ (ι : Type v) (b : Module.Basis ι k (X ⟶ Y))
    (b' : Module.Basis ι k' (E.obj X ⟶ E.obj Y)), ⇑b' = E.map ∘ ⇑b
  exists_mono (Y : D) : ∃ (X : C) (i : Y ⟶ E.obj X), Mono i

def IsSplitCategory (C : Type u) [Category.{v} C] [Preadditive C] [CategoryTheory.Linear k C] :
    Prop :=
  ∀ X : C, Simple X → IsAbsolutelySimple k X

end CategoryTheory
