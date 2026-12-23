/-
Shifts pulled back along maps of pairs of attachments.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftData

/-!
# Shifts along maps of pairs of attachments

A map between two pairs of attachments of the same discs consists of functors on the two
categories which carry attaching to attaching, compatibly with products, units and loops.  A shift
for the target pulls back to one for the source.

* `FactorizationHomology.Bridge.AttachmentPair.Map`
* `FactorizationHomology.Bridge.MarkedShift.comap`
-/

open CategoryTheory
open Canon (IsCocontinuousBilinear)

noncomputable section

namespace FactorizationHomology.Bridge

universe w v uA uE uM uE' uM' uT

variable {A : Type uA} [Category.{v} A] {E : Type uE} [Category.{v} E] {M : Type uM}
  [Category.{v} M] {E' : Type uE'} [Category.{v} E'] {M' : Type uM'} [Category.{v} M']

/-- A map of pairs of attachments of the same discs. -/
structure AttachmentPair.Map (d : AttachmentPair A E M) (d' : AttachmentPair A E' M') where
  /-- The functor on the first categories. -/
  left : E ⥤ E'
  /-- The functor on the second categories. -/
  right : M ⥤ M'
  /-- The two products of discs agree. -/
  mulIso : ∀ a b : A, (d.mul.obj a).obj b ≅ (d'.mul.obj a).obj b
  braid_comm : ∀ a b : A, (d.braid a b).hom ≫ (mulIso b a).hom =
    (mulIso a b).hom ≫ (d'.braid a b).hom
  /-- The two empty discs agree. -/
  oneIso : d.one ≅ d'.one
  /-- Attaching to the first categories. -/
  outIso : ∀ (P : E) (a : A),
    left.obj ((d.out.obj a).obj P) ≅ (d'.out.obj a).obj (left.obj P)
  outIso_natural : ∀ {P P' : E} (g : P ⟶ P') (a : A),
    left.map ((d.out.obj a).map g) ≫ (outIso P' a).hom =
      (outIso P a).hom ≫ (d'.out.obj a).map (left.map g)
  outIso_natural_disc : ∀ (P : E) {a a' : A} (h : a ⟶ a'),
    left.map ((d.out.map h).app P) ≫ (outIso P a').hom =
      (outIso P a).hom ≫ (d'.out.map h).app (left.obj P)
  /-- Attaching to the second categories. -/
  intoIso : ∀ (m : M) (a : A),
    right.obj ((d.into.obj a).obj m) ≅ (d'.into.obj a).obj (right.obj m)
  intoIso_natural : ∀ {m m' : M} (f : m ⟶ m') (a : A),
    right.map ((d.into.obj a).map f) ≫ (intoIso m' a).hom =
      (intoIso m a).hom ≫ (d'.into.obj a).map (right.map f)
  intoIso_natural_disc : ∀ (m : M) {a a' : A} (h : a ⟶ a'),
    right.map ((d.into.map h).app m) ≫ (intoIso m a').hom =
      (intoIso m a).hom ≫ (d'.into.map h).app (right.obj m)
  assocOut_comm : ∀ (P : E) (a b : A),
    left.map (d.assocOut P a b).hom ≫ (outIso P _).hom ≫
        (d'.out.map (mulIso a b).hom).app (left.obj P) =
      (outIso _ b).hom ≫ (d'.out.obj b).map (outIso P a).hom ≫ (d'.assocOut (left.obj P) a b).hom
  assocIn_comm : ∀ (m : M) (a b : A),
    right.map (d.assocIn m a b).hom ≫ (intoIso m _).hom ≫
        (d'.into.map (mulIso a b).hom).app (right.obj m) =
      (intoIso _ b).hom ≫ (d'.into.obj b).map (intoIso m a).hom ≫
        (d'.assocIn (right.obj m) a b).hom
  unitOut_comm : ∀ P : E, left.map (d.unitOut P).hom =
    (outIso P d.one).hom ≫ (d'.out.map oneIso.hom).app (left.obj P) ≫
      (d'.unitOut (left.obj P)).hom
  unitIn_comm : ∀ m : M, right.map (d.unitIn m).hom =
    (intoIso m d.one).hom ≫ (d'.into.map oneIso.hom).app (right.obj m) ≫
      (d'.unitIn (right.obj m)).hom
  loopOut_comm : ∀ (P : E) (a : A), left.map (d.loopOut P a).hom ≫ (outIso P a).hom =
    (outIso P a).hom ≫ (d'.loopOut (left.obj P) a).hom
  loopIn_comm : ∀ (m : M) (a : A), right.map (d.loopIn m a).hom ≫ (intoIso m a).hom =
    (intoIso m a).hom ≫ (d'.loopIn (right.obj m) a).hom

variable {d : AttachmentPair A E M} {d' : AttachmentPair A E' M'} {k : Type w} [CommRing k]
  [Preadditive E] [Linear k E] [Preadditive M] [Linear k M] [Preadditive E'] [Linear k E']
  [Preadditive M'] [Linear k M'] {T : Type uT} [Category.{v} T] [Preadditive T] [Linear k T]

namespace MarkedShift

variable (Q : MarkedShift d' k T) (φ : d.Map d')

/-- The shift pulled back. -/
def comap (hb : IsCocontinuousBilinear k
    (φ.left ⋙ Q.functor ⋙ (Functor.whiskeringLeft M M' T).obj φ.right)) :
    MarkedShift d k T where
  functor := φ.left ⋙ Q.functor ⋙ (Functor.whiskeringLeft M M' T).obj φ.right
  bilinear := hb
  shift P a m := (Q.functor.obj (φ.left.obj P)).mapIso (φ.intoIso m a) ≪≫
    Q.shift (φ.left.obj P) a (φ.right.obj m) ≪≫
      (Q.functor.mapIso (φ.outIso P a).symm).app (φ.right.obj m)
  shift_natural_left {P P'} g a m := by
    dsimp
    rw [← NatTrans.naturality_assoc, reassoc_of% (Q.shift_natural_left (φ.left.map g) a _),
      Category.assoc, Category.assoc]
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [show (d'.out.obj a).map (φ.left.map g) ≫ (φ.outIso P' a).inv =
      (φ.outIso P a).inv ≫ φ.left.map ((d.out.obj a).map g) by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, φ.outIso_natural]]
  shift_natural_middle P {a a'} h m := by
    dsimp
    rw [← Functor.map_comp_assoc, φ.intoIso_natural_disc, Functor.map_comp_assoc,
      reassoc_of% (Q.shift_natural_middle (φ.left.obj P) h (φ.right.obj m)),
      Category.assoc, Category.assoc]
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [show (d'.out.map h).app (φ.left.obj P) ≫ (φ.outIso P a').inv =
      (φ.outIso P a).inv ≫ φ.left.map ((d.out.map h).app P) by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, φ.outIso_natural_disc]]
  shift_natural_right P a {m m'} f := by
    dsimp
    rw [← Functor.map_comp_assoc, φ.intoIso_natural, Functor.map_comp_assoc,
      reassoc_of% (Q.shift_natural_right (φ.left.obj P) a (φ.right.map f)),
      Category.assoc, Category.assoc, NatTrans.naturality]
  shift_tensor P a b m := by
    have hQ := Q.shift_tensor (φ.left.obj P) a b (φ.right.obj m)
    have hA : (d'.out.obj b).map (φ.outIso P a).inv ≫ (φ.outIso _ b).inv ≫
        φ.left.map (d.assocOut P a b).hom = (d'.assocOut (φ.left.obj P) a b).hom ≫
          (d'.out.map (φ.mulIso a b).inv).app (φ.left.obj P) ≫ (φ.outIso P _).inv := by
      have h : φ.left.map (d.assocOut P a b).hom = ((φ.outIso _ b).hom ≫
          (d'.out.obj b).map (φ.outIso P a).hom ≫ (d'.assocOut (φ.left.obj P) a b).hom) ≫
            (d'.out.map (φ.mulIso a b).inv).app _ ≫ (φ.outIso P _).inv := by
        rw [← φ.assocOut_comm, Category.assoc, Category.assoc, ← NatTrans.comp_app_assoc,
          ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp, Iso.hom_inv_id, Category.comp_id]
      rw [h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    have hI : φ.right.map ((d.assocIn m b a).hom ≫ (d.into.map (d.braid a b).inv).app m) ≫
        (φ.intoIso m _).hom = (φ.intoIso _ a).hom ≫ (d'.into.obj a).map (φ.intoIso m b).hom ≫
          (d'.assocIn (φ.right.obj m) b a).hom ≫
            (d'.into.map ((d'.braid a b).inv ≫ (φ.mulIso a b).inv)).app (φ.right.obj m) := by
      rw [← reassoc_of% (φ.assocIn_comm m b a), Functor.map_comp, Category.assoc,
        φ.intoIso_natural_disc, ← NatTrans.comp_app, ← Functor.map_comp]
      refine congrArg (fun t => φ.right.map _ ≫ (φ.intoIso m _).hom ≫ (d'.into.map t).app _) ?_
      rw [← cancel_mono (φ.mulIso a b).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [Iso.inv_comp_eq, reassoc_of% (φ.braid_comm a b), Iso.hom_inv_id, Category.comp_id]
    dsimp
    simp only [Category.assoc]
    rw [← NatTrans.naturality_assoc, ← reassoc_of% (Q.shift_natural_right (φ.left.obj P) a),
      reassoc_of% (Q.shift_natural_left (φ.outIso P a).inv b (φ.right.obj m))]
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [hA]
    simp only [Functor.map_comp, NatTrans.comp_app]
    rw [reassoc_of% hQ]
    simp only [← Functor.map_comp_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp_assoc, ← φ.right.map_comp, hI]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← reassoc_of% (Q.shift_natural_middle (φ.left.obj P) (φ.mulIso a b).inv (φ.right.obj m))]
  shift_unit P m := by
    have hQ := Q.shift_unit (φ.left.obj P) (φ.right.obj m)
    dsimp
    simp only [Category.assoc]
    rw [← NatTrans.comp_app, ← Functor.map_comp, φ.unitOut_comm, Iso.inv_hom_id_assoc,
      Functor.map_comp, NatTrans.comp_app,
      ← reassoc_of% (Q.shift_natural_middle (φ.left.obj P) φ.oneIso.hom (φ.right.obj m)), hQ,
      φ.unitIn_comm]
    simp only [Functor.map_comp]
  shift_loop P a m := by
    dsimp
    rw [← Functor.map_comp_assoc, φ.loopIn_comm, Functor.map_comp_assoc,
      reassoc_of% (Q.shift_loop (φ.left.obj P) a (φ.right.obj m)), Category.assoc, Category.assoc]
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [show (d'.loopOut (φ.left.obj P) a).hom ≫ (φ.outIso P a).inv =
      (φ.outIso P a).inv ≫ φ.left.map (d.loopOut P a).hom by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, φ.loopOut_comm]]

@[simp]
theorem comap_functor (hb) : (Q.comap φ hb).functor =
    φ.left ⋙ Q.functor ⋙ (Functor.whiskeringLeft M M' T).obj φ.right :=
  rfl

end MarkedShift

end FactorizationHomology.Bridge

end
