/-
Bifunctors in which discs move between a punctured surface and a marked plane.
-/
import Canon.Other.Proofs.Category.CocontinuousLinear

/-!
# Shifts between two attachments

Let discs with values in `A` attach to two categories `E` and `M`, two discs attached in turn being
their product, no disc being a unit, and let a loop act on each attachment.  A shift is a bifunctor
out of `E` and `M` in which attaching a disc to the second argument is attaching it to the first,
naturally and compatibly with products, the unit and the loops at every object.

On the second argument a disc moves past the others to the far side, so its product with them is
braided.

* `FactorizationHomology.Bridge.AttachmentPair`: the two attachments.
* `FactorizationHomology.Bridge.MarkedShift`: the shifts; `MarkedShift.map`.
-/

open CategoryTheory
open Canon (IsCocontinuousBilinear IsCocontinuousLinear)

noncomputable section

namespace FactorizationHomology.Bridge

universe w v uA uE uM uT uT'

variable (A : Type uA) [Category.{v} A] (E : Type uE) [Category.{v} E]
  (M : Type uM) [Category.{v} M]

/-- Discs attached to two categories, with their products, unit and loops. -/
structure AttachmentPair where
  /-- The product of two discs. -/
  mul : A ⥤ A ⥤ A
  /-- No disc. -/
  one : A
  /-- The exchange of two discs. -/
  braid : ∀ a b : A, (mul.obj a).obj b ≅ (mul.obj b).obj a
  /-- Attaching to the first category. -/
  out : A ⥤ E ⥤ E
  /-- Attaching to the second category. -/
  into : A ⥤ M ⥤ M
  /-- Discs attached in turn to the first category are their product. -/
  assocOut : ∀ (P : E) (a b : A),
    (out.obj b).obj ((out.obj a).obj P) ≅ (out.obj ((mul.obj a).obj b)).obj P
  /-- Discs attached in turn to the second category are their product. -/
  assocIn : ∀ (m : M) (a b : A),
    (into.obj b).obj ((into.obj a).obj m) ≅ (into.obj ((mul.obj a).obj b)).obj m
  /-- Attaching no disc to the first category changes nothing. -/
  unitOut : ∀ P : E, (out.obj one).obj P ≅ P
  /-- Attaching no disc to the second category changes nothing. -/
  unitIn : ∀ m : M, (into.obj one).obj m ≅ m
  /-- The anticlockwise loop on the first attachment. -/
  loopOut : ∀ (P : E) (a : A), (out.obj a).obj P ≅ (out.obj a).obj P
  /-- The anticlockwise loop on the second attachment. -/
  loopIn : ∀ (m : M) (a : A), (into.obj a).obj m ≅ (into.obj a).obj m

variable {A E M} (d : AttachmentPair A E M) (k : Type w) [CommRing k] [Preadditive E] [Linear k E]
  [Preadditive M] [Linear k M] (T : Type uT) [Category.{v} T] [Preadditive T] [Linear k T]

/-- A bifunctor with a shift from the second attachment to the first. -/
structure MarkedShift where
  /-- The bifunctor. -/
  functor : E ⥤ M ⥤ T
  bilinear : IsCocontinuousBilinear k functor
  /-- The shift. -/
  shift : ∀ (P : E) (a : A) (m : M),
    (functor.obj P).obj ((d.into.obj a).obj m) ≅ (functor.obj ((d.out.obj a).obj P)).obj m
  shift_natural_left : ∀ {P P' : E} (g : P ⟶ P') (a : A) (m : M),
    (functor.map g).app ((d.into.obj a).obj m) ≫ (shift P' a m).hom =
      (shift P a m).hom ≫ (functor.map ((d.out.obj a).map g)).app m
  shift_natural_middle : ∀ (P : E) {a a' : A} (h : a ⟶ a') (m : M),
    (functor.obj P).map ((d.into.map h).app m) ≫ (shift P a' m).hom =
      (shift P a m).hom ≫ (functor.map ((d.out.map h).app P)).app m
  shift_natural_right : ∀ (P : E) (a : A) {m m' : M} (f : m ⟶ m'),
    (functor.obj P).map ((d.into.obj a).map f) ≫ (shift P a m').hom =
      (shift P a m).hom ≫ (functor.obj ((d.out.obj a).obj P)).map f
  shift_tensor : ∀ (P : E) (a b : A) (m : M),
    (shift P a ((d.into.obj b).obj m)).hom ≫ (shift ((d.out.obj a).obj P) b m).hom ≫
        (functor.map (d.assocOut P a b).hom).app m =
      (functor.obj P).map ((d.assocIn m b a).hom ≫ (d.into.map (d.braid a b).inv).app m) ≫
        (shift P ((d.mul.obj a).obj b) m).hom
  shift_unit : ∀ (P : E) (m : M),
    (shift P d.one m).hom ≫ (functor.map (d.unitOut P).hom).app m =
      (functor.obj P).map (d.unitIn m).hom
  shift_loop : ∀ (P : E) (a : A) (m : M),
    (functor.obj P).map (d.loopIn m a).hom ≫ (shift P a m).hom =
      (shift P a m).hom ≫ (functor.map (d.loopOut P a).hom).app m

namespace MarkedShift

variable {d k T} (Q : MarkedShift d k T)

attribute [reassoc] shift_natural_left shift_natural_middle shift_natural_right shift_tensor
  shift_unit shift_loop

/-- A shift followed by a cocontinuous linear functor. -/
@[simps functor]
def map {T' : Type uT'} [Category.{v} T'] [Preadditive T'] [Linear k T'] (Φ : T ⥤ T')
    (hΦ : IsCocontinuousBilinear k (Q.functor ⋙ (Functor.whiskeringRight M T T').obj Φ)) :
    MarkedShift d k T' where
  functor := Q.functor ⋙ (Functor.whiskeringRight M T T').obj Φ
  bilinear := hΦ
  shift P a m := Φ.mapIso (Q.shift P a m)
  shift_natural_left g a m :=
    (Φ.map_comp _ _).symm.trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_natural_left g a m)).trans (Φ.map_comp _ _))
  shift_natural_middle P {_ _} h m :=
    (Φ.map_comp _ _).symm.trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_natural_middle P h m)).trans (Φ.map_comp _ _))
  shift_natural_right P a {_ _} f :=
    (Φ.map_comp _ _).symm.trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_natural_right P a f)).trans (Φ.map_comp _ _))
  shift_tensor P a b m :=
    ((congrArg (_ ≫ ·) (Φ.map_comp _ _).symm).trans (Φ.map_comp _ _).symm).trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_tensor P a b m)).trans (Φ.map_comp _ _))
  shift_unit P m :=
    (Φ.map_comp _ _).symm.trans (congrArg (fun t ↦ Φ.map t) (Q.shift_unit P m))
  shift_loop P a m :=
    (Φ.map_comp _ _).symm.trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_loop P a m)).trans (Φ.map_comp _ _))

end MarkedShift

end FactorizationHomology.Bridge

end
