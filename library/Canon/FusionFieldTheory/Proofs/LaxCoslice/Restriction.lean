import Canon.FusionFieldTheory.Proofs.LaxCoslice.UnderUnits

/-!
# Triangles and their images under maps of labels

The image of a triangle is a triangle on the image of its 1-morphism, also between named objects,
and images keep restrictions of triangles along cells.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_map_restrict`.
* `FusionFieldTheory.UnderUnits.exists_eqToHom_push`, `nonempty_iso_of_push_eq`.
-/

universe w v u w' v' u'

open CategoryTheory

noncomputable section

namespace FusionFieldTheory

namespace BicatCoslice

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {o : B} {D : Type u'} [Bicategory.{w', v'} D]
  {X Y : BicatCoslice o}

/-- Images of triangles with smaller 1-morphisms are restrictions of the image. -/
theorem exists_map_restrict (F : Pseudofunctor B D) {o' : D} (ho : F.obj o = o')
    (g : X.obj ⟶ Y.obj) (a : X.hom ≫ g ⟶ Y.hom) :
    ∃ a' : ((map F ho).obj X).hom ≫ F.map g ⟶ ((map F ho).obj Y).hom,
      (map F ho).map (homMk g a) = homMk (F.map g) a' ∧
        ∀ (g' : X.obj ⟶ Y.obj) (θ : g' ⟶ g), (map F ho).map (homMk g' (X.hom ◁ θ ≫ a)) =
          homMk (F.map g') (((map F ho).obj X).hom ◁ F.map₂ θ ≫ a') := by
  subst ho
  refine ⟨(F.mapComp X.hom g).inv ≫ F.map₂ a, rfl, fun g' θ ↦
    (map_homMk F g' _).trans (homMk_eq (Iso.refl _) ?_)⟩
  refine (congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans ((Category.id_comp _).trans ?_)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (PrelaxFunctor.map₂_comp _ _ _)).symm
  rw [F.map₂_whisker_left]
  simp only [Category.assoc]
  exact (Iso.inv_hom_id_assoc _ _).symm

/-- Universality is kept under equalities of objects. -/
theorem isUniversal_eqToHom_comp {X' Y' : BicatCoslice o} (h : X' = X) (h' : Y = Y') {r : X ⟶ Y}
    (hr : IsUniversal r) : IsUniversal (eqToHom h ≫ r ≫ eqToHom h') := by
  subst h h'
  simpa using hr

/-- Strong arrows between renamed objects stay strong. -/
theorem isStrong_eqToHom_comp {X' Y' : BicatCoslice o} (h : X' = X) (h' : Y = Y') {r : X ⟶ Y}
    (hr : IsStrong r) : IsStrong (eqToHom h ≫ r ≫ eqToHom h') :=
  (isStrong_eqToHom h).comp (hr.comp (isStrong_eqToHom h'))

end BicatCoslice

namespace UnderUnits

open HigherCat
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
  {k k' : SegalGamma} (g : k ⟶ k') {P Q : BicatCoslice (U k)}

/-- The end of an image is the image of the end. -/
theorem labelMap_obj_push (X : BicatCoslice (U k)) :
    (labelMap hC g).obj X.obj = ((push hU g).obj X).obj :=
  rfl

/-- Images of triangles, between the ends of the images, and of their restrictions. -/
theorem exists_push_restrict (m : P.obj ⟶ Q.obj) (a : P.hom ≫ m ⟶ Q.hom) :
    ∃ a' : ((push hU g).obj P).hom ≫
        (labelHom hC g (labelMap_obj_push hU g P) (labelMap_obj_push hU g Q)).obj m ⟶
          ((push hU g).obj Q).hom,
      (push hU g).map (BicatCoslice.homMk m a) = BicatCoslice.homMk
        ((labelHom hC g (labelMap_obj_push hU g P) (labelMap_obj_push hU g Q)).obj m) a' ∧
      ∀ (m' : P.obj ⟶ Q.obj) (θ : m' ⟶ m),
        (push hU g).map (BicatCoslice.homMk m' (P.hom ◁ θ ≫ a)) = BicatCoslice.homMk
          ((labelHom hC g (labelMap_obj_push hU g P) (labelMap_obj_push hU g Q)).obj m')
          (((push hU g).obj P).hom ◁
            (labelHom hC g (labelMap_obj_push hU g P) (labelMap_obj_push hU g Q)).map θ ≫ a') :=
  BicatCoslice.exists_map_restrict (labelMap hC g) (hU g) m a

/-- The image of a triangle out of a renamed object. -/
theorem exists_eqToHom_push {X : BicatCoslice (U k')} (e : X = (push hU g).obj P)
    (hx : (labelMap hC g).obj P.obj = X.obj)
    (hy : (labelMap hC g).obj Q.obj = ((push hU g).obj Q).obj)
    (m : P.obj ⟶ Q.obj) (a : P.hom ≫ m ⟶ Q.hom) :
    ∃ b, eqToHom e ≫ (push hU g).map (BicatCoslice.homMk m a) =
      BicatCoslice.homMk ((labelHom hC g hx hy).obj m) b := by
  subst e
  obtain ⟨a', ha', -⟩ := BicatCoslice.exists_map_restrict (labelMap hC g) (hU g) m a
  exact ⟨a', (Category.id_comp _).trans ha'⟩

/-- A triangle whose image is a given triangle has image 1-morphism isomorphic to the given. -/
theorem nonempty_iso_of_push_eq {X Y : BicatCoslice (U k')} (eP : (push hU g).obj P = X)
    (eQ : (push hU g).obj Q = Y) (hx : (labelMap hC g).obj P.obj = X.obj)
    (hy : (labelMap hC g).obj Q.obj = Y.obj) {m : P.obj ⟶ Q.obj} {a : P.hom ≫ m ⟶ Q.hom}
    {m' : X.obj ⟶ Y.obj} {b : X.hom ≫ m' ⟶ Y.hom}
    (h : (push hU g).map (BicatCoslice.homMk m a) =
      eqToHom eP ≫ BicatCoslice.homMk m' b ≫ eqToHom eQ.symm) :
    Nonempty ((labelHom hC g hx hy).obj m ≅ m') := by
  subst eP eQ
  obtain ⟨a', ha', -⟩ := BicatCoslice.exists_map_restrict (labelMap hC g) (hU g) m a
  rw [ha', eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact ⟨(BicatCoslice.homMk_eq_iff.1 h).choose⟩

/-- A cell with invertible image between named objects has invertible image. -/
theorem isIso_map₂_of_labelHom {a b : LabelBicat hC k'} {x y : LabelBicat hC k}
    (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b) {f f' : x ⟶ y} (θ : f ⟶ f')
    (h : IsIso ((labelHom hC g hx hy).map θ)) : IsIso ((labelMap hC g).map₂ θ) := by
  subst hx hy
  exact h

/-- An object over two labels under the units, as a pair of the ends of its components. -/
abbrev pairObj (P : BicatCoslice (U twoLabel)) :
    TensorObj hC ((push hU fstLabel).obj P).obj ((push hU sndLabel).obj P).obj
      ((push hU gammaFold).obj P).obj :=
  ⟨P.obj, labelMap_obj_push hU _ _, labelMap_obj_push hU _ _, labelMap_obj_push hU _ _⟩

end UnderUnits

end FusionFieldTheory
