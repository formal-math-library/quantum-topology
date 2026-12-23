/-
Pairs of attachments read through an identification of the categories of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftData

/-!
# Pairs of attachments of identified discs

A functor into the category of discs, with a functor back whose composite with it is isomorphic to
the identity, makes a pair of attachments one of its source, and a shift one for the new pair.

* `FactorizationHomology.Bridge.AttachmentPair.reindex`: the pair.
* `AttachmentPair.reindex_assocOut_natural` and the others: naturality passes to it.
* `MarkedShift.reindex`: the shift.
-/

open CategoryTheory
open Canon (IsCocontinuousBilinear)

noncomputable section

namespace FactorizationHomology.Bridge

universe w v uA uB uE uM uT

variable {A : Type uA} [Category.{v} A] {B : Type uB} [Category.{v} B] {E : Type uE}
  [Category.{v} E] {M : Type uM} [Category.{v} M]

namespace AttachmentPair

variable (d : AttachmentPair B E M) (I : A ⥤ B) (J : B ⥤ A) (e : J ⋙ I ≅ 𝟭 B)

/-- The pair read at the objects of the source. -/
@[simps]
def reindex : AttachmentPair A E M where
  mul := I ⋙ d.mul ⋙ (Functor.whiskeringLeft A B B).obj I ⋙ (Functor.whiskeringRight A B A).obj J
  one := J.obj d.one
  braid a b := J.mapIso (d.braid (I.obj a) (I.obj b))
  out := I ⋙ d.out
  into := I ⋙ d.into
  assocOut P a b := d.assocOut P (I.obj a) (I.obj b) ≪≫ (d.out.mapIso (e.app _).symm).app P
  assocIn m a b := d.assocIn m (I.obj a) (I.obj b) ≪≫ (d.into.mapIso (e.app _).symm).app m
  unitOut P := (d.out.mapIso (e.app d.one)).app P ≪≫ d.unitOut P
  unitIn m := (d.into.mapIso (e.app d.one)).app m ≪≫ d.unitIn m
  loopOut P a := d.loopOut P (I.obj a)
  loopIn m a := d.loopIn m (I.obj a)

variable {d}

theorem naturality_comp {C : Type*} [Category C] {x x' y y' z z' : C} {f : x ⟶ x'}
    {a : x ⟶ y} {a' : x' ⟶ y'} {g : y ⟶ y'} {c : y ⟶ z} {c' : y' ⟶ z'} {g' : z ⟶ z'}
    (h₁ : f ≫ a' = a ≫ g) (h₂ : g ≫ c' = c ≫ g') : f ≫ a' ≫ c' = (a ≫ c) ≫ g' := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

theorem reindex_assocOut_natural
    (h : ∀ {P P' : E} (g : P ⟶ P') (a b : B),
      (d.out.obj b).map ((d.out.obj a).map g) ≫ (d.assocOut P' a b).hom =
        (d.assocOut P a b).hom ≫ (d.out.obj _).map g)
    {P P' : E} (g : P ⟶ P') (a b : A) :
    ((d.reindex I J e).out.obj b).map (((d.reindex I J e).out.obj a).map g) ≫
        ((d.reindex I J e).assocOut P' a b).hom =
      ((d.reindex I J e).assocOut P a b).hom ≫ ((d.reindex I J e).out.obj _).map g := by
  change _ ≫ _ ≫ (d.out.map (e.inv.app _)).app P' = (_ ≫ (d.out.map (e.inv.app _)).app P) ≫ _
  exact naturality_comp (h g (I.obj a) (I.obj b))
    ((d.out.map (e.inv.app ((d.mul.obj (I.obj a)).obj (I.obj b)))).naturality g)

theorem reindex_assocIn_natural
    (h : ∀ {m m' : M} (g : m ⟶ m') (a b : B),
      (d.into.obj b).map ((d.into.obj a).map g) ≫ (d.assocIn m' a b).hom =
        (d.assocIn m a b).hom ≫ (d.into.obj _).map g)
    {m m' : M} (g : m ⟶ m') (a b : A) :
    ((d.reindex I J e).into.obj b).map (((d.reindex I J e).into.obj a).map g) ≫
        ((d.reindex I J e).assocIn m' a b).hom =
      ((d.reindex I J e).assocIn m a b).hom ≫ ((d.reindex I J e).into.obj _).map g := by
  change _ ≫ _ ≫ (d.into.map (e.inv.app _)).app m' = (_ ≫ (d.into.map (e.inv.app _)).app m) ≫ _
  exact naturality_comp (h g (I.obj a) (I.obj b))
    ((d.into.map (e.inv.app ((d.mul.obj (I.obj a)).obj (I.obj b)))).naturality g)

theorem reindex_unitOut_natural
    (h : ∀ {P P' : E} (g : P ⟶ P'),
      (d.out.obj d.one).map g ≫ (d.unitOut P').hom = (d.unitOut P).hom ≫ g)
    {P P' : E} (g : P ⟶ P') :
    ((d.reindex I J e).out.obj (d.reindex I J e).one).map g ≫
        ((d.reindex I J e).unitOut P').hom =
      ((d.reindex I J e).unitOut P).hom ≫ g := by
  change (d.out.obj (I.obj (J.obj d.one))).map g ≫ (d.out.map (e.hom.app d.one)).app P' ≫ _ =
    ((d.out.map (e.hom.app d.one)).app P ≫ _) ≫ g
  exact naturality_comp ((d.out.map (e.hom.app d.one)).naturality g) (h g)

theorem reindex_unitIn_natural
    (h : ∀ {m m' : M} (g : m ⟶ m'),
      (d.into.obj d.one).map g ≫ (d.unitIn m').hom = (d.unitIn m).hom ≫ g)
    {m m' : M} (g : m ⟶ m') :
    ((d.reindex I J e).into.obj (d.reindex I J e).one).map g ≫
        ((d.reindex I J e).unitIn m').hom =
      ((d.reindex I J e).unitIn m).hom ≫ g := by
  change (d.into.obj (I.obj (J.obj d.one))).map g ≫ (d.into.map (e.hom.app d.one)).app m' ≫ _ =
    ((d.into.map (e.hom.app d.one)).app m ≫ _) ≫ g
  exact naturality_comp ((d.into.map (e.hom.app d.one)).naturality g) (h g)

theorem reindex_loopOut_natural
    (h : ∀ {P P' : E} (g : P ⟶ P') (a : B),
      (d.out.obj a).map g ≫ (d.loopOut P' a).hom = (d.loopOut P a).hom ≫ (d.out.obj a).map g)
    {P P' : E} (g : P ⟶ P') (a : A) :
    ((d.reindex I J e).out.obj a).map g ≫ ((d.reindex I J e).loopOut P' a).hom =
      ((d.reindex I J e).loopOut P a).hom ≫ ((d.reindex I J e).out.obj a).map g :=
  h g (I.obj a)

theorem reindex_loopIn_natural
    (h : ∀ {m m' : M} (g : m ⟶ m') (a : B),
      (d.into.obj a).map g ≫ (d.loopIn m' a).hom = (d.loopIn m a).hom ≫ (d.into.obj a).map g)
    {m m' : M} (g : m ⟶ m') (a : A) :
    ((d.reindex I J e).into.obj a).map g ≫ ((d.reindex I J e).loopIn m' a).hom =
      ((d.reindex I J e).loopIn m a).hom ≫ ((d.reindex I J e).into.obj a).map g :=
  h g (I.obj a)

end AttachmentPair

variable {d : AttachmentPair B E M} {k : Type w} [CommRing k] [Preadditive E] [Linear k E]
  [Preadditive M] [Linear k M] {T : Type uT} [Category.{v} T] [Preadditive T] [Linear k T]

/-- A shift at the objects of the source. -/
@[simps functor]
def MarkedShift.reindex (Q : MarkedShift d k T) (I : A ⥤ B) (J : B ⥤ A) (e : J ⋙ I ≅ 𝟭 B) :
    MarkedShift (d.reindex I J e) k T where
  functor := Q.functor
  bilinear := Q.bilinear
  shift P a m := Q.shift P (I.obj a) m
  shift_natural_left g a m := Q.shift_natural_left g (I.obj a) m
  shift_natural_middle P {_ _} h m := Q.shift_natural_middle P (I.map h) m
  shift_natural_right P a {_ _} f := Q.shift_natural_right P (I.obj a) f
  shift_tensor P a b m := by
    change (Q.shift P (I.obj a) ((d.into.obj (I.obj b)).obj m)).hom ≫
        (Q.shift ((d.out.obj (I.obj a)).obj P) (I.obj b) m).hom ≫
          (Q.functor.map ((d.assocOut P (I.obj a) (I.obj b)).hom ≫
            (d.out.map (e.inv.app ((d.mul.obj (I.obj a)).obj (I.obj b)))).app P)).app m =
      (Q.functor.obj P).map (((d.assocIn m (I.obj b) (I.obj a)).hom ≫
          (d.into.map (e.inv.app ((d.mul.obj (I.obj b)).obj (I.obj a)))).app m) ≫
            (d.into.map (I.map (J.map (d.braid (I.obj a) (I.obj b)).inv))).app m) ≫
        (Q.shift P (I.obj (J.obj ((d.mul.obj (I.obj a)).obj (I.obj b)))) m).hom
    rw [Functor.map_comp Q.functor, NatTrans.comp_app,
      reassoc_of% (Q.shift_tensor P (I.obj a) (I.obj b) m)]
    refine (congrArg (_ ≫ ·) (Q.shift_natural_middle P
      (e.inv.app ((d.mul.obj (I.obj a)).obj (I.obj b))) m).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (((Q.functor.obj P).map_comp _ _).symm.trans (congrArg (Q.functor.obj P).map ?_))))
    refine ((Category.assoc _ _ _).trans (congrArg ((d.assocIn m _ _).hom ≫ ·) ?_)).trans
      (Category.assoc _ _ _).symm
    exact ((NatTrans.comp_app _ _ _).symm.trans
      (congr_app (d.into.map_comp _ _).symm m)).trans ((congrArg (fun z => (d.into.map z).app m)
        (e.inv.naturality (d.braid (I.obj a) (I.obj b)).inv)).trans
          ((congr_app (d.into.map_comp _ _) m).trans (NatTrans.comp_app _ _ _)))
  shift_unit P m := by
    change (Q.shift P (I.obj (J.obj d.one)) m).hom ≫
        (Q.functor.map ((d.out.map (e.hom.app d.one)).app P ≫ (d.unitOut P).hom)).app m =
      (Q.functor.obj P).map ((d.into.map (e.hom.app d.one)).app m ≫ (d.unitIn m).hom)
    rw [Functor.map_comp Q.functor, NatTrans.comp_app,
      ← reassoc_of% (Q.shift_natural_middle P (e.hom.app d.one) m), Q.shift_unit P m,
      Functor.map_comp]
  shift_loop P a m := Q.shift_loop P (I.obj a) m

end FactorizationHomology.Bridge

end
