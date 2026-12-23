/-
The inverse of a map of pairs of attachments by equivalences.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftComap

/-!
# Inverses of maps of pairs of attachments

A map of pairs of attachments whose two functors are equivalences has an inverse.

* `FactorizationHomology.Bridge.AttachmentPair.Map.inverse`
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge

universe v uA uE uM uE' uM'

variable {A : Type uA} [Category.{v} A] {E : Type uE} [Category.{v} E] {M : Type uM}
  [Category.{v} M] {E' : Type uE'} [Category.{v} E'] {M' : Type uM'} [Category.{v} M']
  {d : AttachmentPair A E M} {d' : AttachmentPair A E' M'}

section Transfer

variable {X : Type uE} [Category.{v} X] {Y : Type uE'} [Category.{v} Y] {T : A ⥤ X ⥤ X}
  {T' : A ⥤ Y ⥤ Y} (F : X ⥤ Y) [F.IsEquivalence]
  (i : ∀ (P : X) (a : A), F.obj ((T.obj a).obj P) ≅ (T'.obj a).obj (F.obj P))

/-- The counit of the inverse, at one object. -/
def invCounit (P : Y) : F.obj (F.inv.obj P) ≅ P :=
  F.asEquivalence.counitIso.app P

/-- Attaching after the inverse of an equivalence which carries attaching to attaching. -/
def attachInvIso (P : Y) (a : A) :
    F.inv.obj ((T'.obj a).obj P) ≅ (T.obj a).obj (F.inv.obj P) :=
  (Functor.FullyFaithful.ofFullyFaithful F).preimageIso
    (invCounit F ((T'.obj a).obj P) ≪≫
      (T'.obj a).mapIso (invCounit F P).symm ≪≫ (i (F.inv.obj P) a).symm)

theorem map_attachInvIso (P : Y) (a : A) :
    F.map (attachInvIso F i P a).hom ≫ (i (F.inv.obj P) a).hom =
      (invCounit F ((T'.obj a).obj P)).hom ≫ (T'.obj a).map (invCounit F P).inv := by
  simp [attachInvIso]

/-- A natural transformation through a counit. -/
theorem map_inv_map {P P' : Y} (g : P ⟶ P') :
    F.map (F.inv.map g) ≫ (invCounit F P').hom = (invCounit F P).hom ≫ g :=
  F.asEquivalence.counitIso.hom.naturality g

/-- The counit's inverse is natural. -/
theorem invCounit_inv_natural {P P' : Y} (g : P ⟶ P') :
    g ≫ (invCounit F P').inv = (invCounit F P).inv ≫ F.map (F.inv.map g) :=
  F.asEquivalence.counitIso.inv.naturality g

theorem attachInvIso_natural
    (hi : ∀ {P P' : X} (g : P ⟶ P') (a : A),
      F.map ((T.obj a).map g) ≫ (i P' a).hom = (i P a).hom ≫ (T'.obj a).map (F.map g))
    {P P' : Y} (g : P ⟶ P') (a : A) :
    F.inv.map ((T'.obj a).map g) ≫ (attachInvIso F i P' a).hom =
      (attachInvIso F i P a).hom ≫ (T.obj a).map (F.inv.map g) := by
  apply F.map_injective
  rw [← cancel_mono (i (F.inv.obj P') a).hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [map_attachInvIso, hi, reassoc_of% (map_attachInvIso F i P a),
    reassoc_of% (map_inv_map F ((T'.obj a).map g)), ← Functor.map_comp,
    ← Functor.map_comp, invCounit_inv_natural]

theorem attachInvIso_natural_disc
    (hi : ∀ (P : X) {a a' : A} (h : a ⟶ a'),
      F.map ((T.map h).app P) ≫ (i P a').hom = (i P a).hom ≫ (T'.map h).app (F.obj P))
    (P : Y) {a a' : A} (h : a ⟶ a') :
    F.inv.map ((T'.map h).app P) ≫ (attachInvIso F i P a').hom =
      (attachInvIso F i P a).hom ≫ (T.map h).app (F.inv.obj P) := by
  apply F.map_injective
  rw [← cancel_mono (i (F.inv.obj P) a').hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [map_attachInvIso, hi, reassoc_of% (map_attachInvIso F i P a),
    reassoc_of% (map_inv_map F ((T'.map h).app P))]
  exact congrArg (_ ≫ ·) ((T'.map h).naturality _).symm

/-- Two discs in turn, after the inverse. -/
theorem assoc_inv {mul mul' : A} {a b : A} (m : mul ≅ mul')
    (s : ∀ Q : X, (T.obj b).obj ((T.obj a).obj Q) ⟶ (T.obj mul).obj Q)
    (s' : ∀ Q : Y, (T'.obj b).obj ((T'.obj a).obj Q) ⟶ (T'.obj mul').obj Q)
    (hi : ∀ (P : X) {a a' : A} (h : a ⟶ a'),
      F.map ((T.map h).app P) ≫ (i P a').hom = (i P a).hom ≫ (T'.map h).app (F.obj P))
    (hi' : ∀ {P P' : X} (g : P ⟶ P') (a : A),
      F.map ((T.obj a).map g) ≫ (i P' a).hom = (i P a).hom ≫ (T'.obj a).map (F.map g))
    (hs' : ∀ {Q Q' : Y} (g : Q ⟶ Q'),
      (T'.obj b).map ((T'.obj a).map g) ≫ s' Q' = s' Q ≫ (T'.obj mul').map g)
    (hs : ∀ Q : X, F.map (s Q) ≫ (i Q mul).hom ≫ (T'.map m.hom).app (F.obj Q) =
      (i _ b).hom ≫ (T'.obj b).map (i Q a).hom ≫ s' (F.obj Q))
    (P : Y) :
    F.inv.map (s' P) ≫ (attachInvIso F i P mul').hom ≫ (T.map m.inv).app (F.inv.obj P) =
      (attachInvIso F i _ b).hom ≫ (T.obj b).map (attachInvIso F i P a).hom ≫
        s (F.inv.obj P) := by
  apply F.map_injective
  rw [← cancel_mono ((i (F.inv.obj P) mul).hom ≫ (T'.map m.hom).app _)]
  simp only [Functor.map_comp, Category.assoc]
  rw [hs, reassoc_of% (hi (F.inv.obj P) m.inv), ← NatTrans.comp_app, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
    map_attachInvIso, reassoc_of% (map_inv_map F (s' P)), reassoc_of% (hi' _ b),
    ← Functor.map_comp_assoc, map_attachInvIso, reassoc_of% (map_attachInvIso F i _ b)]
  refine congrArg (_ ≫ ·) ?_
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]
  exact (hs' _).symm

/-- No disc, after the inverse. -/
theorem unit_inv {one one' : A} (e : one ≅ one') (u : ∀ Q : X, (T.obj one).obj Q ⟶ Q)
    (u' : ∀ Q : Y, (T'.obj one').obj Q ⟶ Q)
    (hi : ∀ (P : X) {a a' : A} (h : a ⟶ a'),
      F.map ((T.map h).app P) ≫ (i P a').hom = (i P a).hom ≫ (T'.map h).app (F.obj P))
    (hu' : ∀ {Q Q' : Y} (g : Q ⟶ Q'), (T'.obj one').map g ≫ u' Q' = u' Q ≫ g)
    (hu : ∀ Q : X, F.map (u Q) =
      (i Q one).hom ≫ (T'.map e.hom).app (F.obj Q) ≫ u' (F.obj Q))
    (P : Y) :
    F.inv.map (u' P) =
      (attachInvIso F i P one').hom ≫ (T.map e.inv).app (F.inv.obj P) ≫ u (F.inv.obj P) := by
  apply F.map_injective
  simp only [Functor.map_comp]
  rw [hu, reassoc_of% (hi (F.inv.obj P) e.inv), ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    reassoc_of% (map_attachInvIso F i P one'), hu',
    ← cancel_mono (invCounit F P).hom, map_inv_map]
  simp

/-- A loop, after the inverse. -/
theorem loop_inv {a : A} (l : ∀ Q : X, (T.obj a).obj Q ⟶ (T.obj a).obj Q)
    (l' : ∀ Q : Y, (T'.obj a).obj Q ⟶ (T'.obj a).obj Q)
    (hl' : ∀ {Q Q' : Y} (g : Q ⟶ Q'), (T'.obj a).map g ≫ l' Q' = l' Q ≫ (T'.obj a).map g)
    (hl : ∀ Q : X, F.map (l Q) ≫ (i Q a).hom = (i Q a).hom ≫ l' (F.obj Q)) (P : Y) :
    F.inv.map (l' P) ≫ (attachInvIso F i P a).hom =
      (attachInvIso F i P a).hom ≫ l (F.inv.obj P) := by
  apply F.map_injective
  rw [← cancel_mono (i (F.inv.obj P) a).hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [map_attachInvIso, hl, reassoc_of% (map_attachInvIso F i P a),
    reassoc_of% (map_inv_map F (l' P))]
  exact congrArg (_ ≫ ·) (hl' _).symm

end Transfer

namespace AttachmentPair.Map

variable (φ : d.Map d') [φ.left.IsEquivalence] [φ.right.IsEquivalence]

/-- The inverse of a map of pairs by equivalences, when the target's isomorphisms are natural in
the attached-to objects. -/
def inverse
    (hOut : ∀ {P P' : E'} (g : P ⟶ P') (a b : A), (d'.out.obj b).map ((d'.out.obj a).map g) ≫
      (d'.assocOut P' a b).hom = (d'.assocOut P a b).hom ≫ (d'.out.obj _).map g)
    (hIn : ∀ {m m' : M'} (g : m ⟶ m') (a b : A), (d'.into.obj b).map ((d'.into.obj a).map g) ≫
      (d'.assocIn m' a b).hom = (d'.assocIn m a b).hom ≫ (d'.into.obj _).map g)
    (uOut : ∀ {P P' : E'} (g : P ⟶ P'),
      (d'.out.obj d'.one).map g ≫ (d'.unitOut P').hom = (d'.unitOut P).hom ≫ g)
    (uIn : ∀ {m m' : M'} (g : m ⟶ m'),
      (d'.into.obj d'.one).map g ≫ (d'.unitIn m').hom = (d'.unitIn m).hom ≫ g)
    (lOut : ∀ {P P' : E'} (g : P ⟶ P') (a : A),
      (d'.out.obj a).map g ≫ (d'.loopOut P' a).hom = (d'.loopOut P a).hom ≫ (d'.out.obj a).map g)
    (lIn : ∀ {m m' : M'} (g : m ⟶ m') (a : A),
      (d'.into.obj a).map g ≫ (d'.loopIn m' a).hom =
        (d'.loopIn m a).hom ≫ (d'.into.obj a).map g) :
    d'.Map d where
  left := φ.left.inv
  right := φ.right.inv
  mulIso a b := (φ.mulIso a b).symm
  braid_comm a b := by
    rw [← cancel_epi (φ.mulIso a b).hom, Iso.symm_hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% (φ.braid_comm a b), Iso.hom_inv_id, Category.comp_id]
  oneIso := φ.oneIso.symm
  outIso := attachInvIso φ.left φ.outIso
  outIso_natural g a := attachInvIso_natural φ.left φ.outIso φ.outIso_natural g a
  outIso_natural_disc P {_ _} h :=
    attachInvIso_natural_disc φ.left φ.outIso φ.outIso_natural_disc P h
  intoIso := attachInvIso φ.right φ.intoIso
  intoIso_natural g a := attachInvIso_natural φ.right φ.intoIso φ.intoIso_natural g a
  intoIso_natural_disc m {_ _} h :=
    attachInvIso_natural_disc φ.right φ.intoIso φ.intoIso_natural_disc m h
  assocOut_comm P a b := assoc_inv φ.left φ.outIso (φ.mulIso a b)
    (fun Q => (d.assocOut Q a b).hom) (fun Q => (d'.assocOut Q a b).hom) φ.outIso_natural_disc
    φ.outIso_natural (fun g => hOut g a b) (fun Q => φ.assocOut_comm Q a b) P
  assocIn_comm m a b := assoc_inv φ.right φ.intoIso (φ.mulIso a b)
    (fun n => (d.assocIn n a b).hom) (fun n => (d'.assocIn n a b).hom) φ.intoIso_natural_disc
    φ.intoIso_natural (fun g => hIn g a b) (fun n => φ.assocIn_comm n a b) m
  unitOut_comm P := unit_inv φ.left φ.outIso φ.oneIso (fun Q => (d.unitOut Q).hom)
    (fun Q => (d'.unitOut Q).hom) φ.outIso_natural_disc uOut φ.unitOut_comm P
  unitIn_comm m := unit_inv φ.right φ.intoIso φ.oneIso (fun n => (d.unitIn n).hom)
    (fun n => (d'.unitIn n).hom) φ.intoIso_natural_disc uIn φ.unitIn_comm m
  loopOut_comm P a := loop_inv φ.left φ.outIso (fun Q => (d.loopOut Q a).hom)
    (fun Q => (d'.loopOut Q a).hom) (fun g => lOut g a) (fun Q => φ.loopOut_comm Q a) P
  loopIn_comm m a := loop_inv φ.right φ.intoIso (fun n => (d.loopIn n a).hom)
    (fun n => (d'.loopIn n a).hom) (fun g => lIn g a) (fun n => φ.loopIn_comm n a) m

end AttachmentPair.Map

end FactorizationHomology.Bridge

end
