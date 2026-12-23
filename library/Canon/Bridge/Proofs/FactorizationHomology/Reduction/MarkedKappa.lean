/-
The shift at every union of discs of the plane without its origin.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Postcompose
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftData
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitNatIso
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitTurn

/-!
# The shift on the plane without its origin

Let the unions of discs of the plane without its origin act on two categories, a disc at the slit
at zero by the attachments of a pair and two nested discs there by two discs in turn, the inner
going round once by its loop. A shift for the pair is then that of a natural isomorphism of the
cocones which attach unions of discs to either argument of the bifunctor, and of only one.

* `FactorizationHomology.Bridge.RoundAttachments`: the two actions; `RoundAttachments.HasTurns`:
  the inner of two discs turns by its loop and an endomorphism of the disc, the same on both sides.
* `MarkedShift.intoCocone`, `outCocone`: the cocones; `slitShift`: the shift at the slit at zero.
* `MarkedShift.exists_kappa`: the isomorphism.
* `MarkedShift.kappaHom`: its values; `kappaHom_slit`, `kappaHom_move`, `kappaHom_natural_left`,
  `kappaHom_natural_right`.
-/

universe uA uE uM uT uT' w' w

open CategoryTheory
open scoped Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface DiskFunctor DiskFunctor.SliceCocone

variable {A : Type uA} [Category.{w} A] {E : Type uE} [Category.{w} E] {M : Type uM}
  [Category.{w} M] (d : AttachmentPair A E M)
  (F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false))
  {inner outer : IncreasingMap}

section Discs

variable {F} {U : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
  {u : U.1 ⟶ Surface.plane false} {h : U.1 ⟶ puncturedPlane} (hu : u ≫ slitHom 0 = h)
  (disc : F.obj planeDisks ⥤ A) (y : F.obj U)

/-- Discs in the slit at zero attached to the first category are their union attached. -/
def discOutIso (out : F.PathCocone puncturedPlane (E ⥤ E))
    (outIso : out.cocone.leg planeDisks (slitHom 0) ≅ disc ⋙ d.out) (P : E) :
    ((out.cocone.leg U h).obj y).obj P ≅
      (d.out.obj (disc.obj (((F.map U planeDisks).obj ⟨u⟩).obj y))).obj P :=
  ((out.cocone.cell (D' := planeDisks) u (slitHom 0) h hu).app y).app P ≪≫
    (outIso.app (((F.map U planeDisks).obj ⟨u⟩).obj y)).app P

/-- Discs in the slit at zero attached to the second category are their union attached. -/
def discIntoIso (into : F.PathCocone puncturedPlane (M ⥤ M))
    (intoIso : into.cocone.leg planeDisks (slitHom 0) ≅ disc ⋙ d.into) (m : M) :
    ((into.cocone.leg U h).obj y).obj m ≅
      (d.into.obj (disc.obj (((F.map U planeDisks).obj ⟨u⟩).obj y))).obj m :=
  ((into.cocone.cell (D' := planeDisks) u (slitHom 0) h hu).app y).app m ≪≫
    (intoIso.app (((F.map U planeDisks).obj ⟨u⟩).obj y)).app m

theorem discIntoIso_natural (into : F.PathCocone puncturedPlane (M ⥤ M))
    (intoIso : into.cocone.leg planeDisks (slitHom 0) ≅ disc ⋙ d.into) {m m' : M} (g : m ⟶ m') :
    ((into.cocone.leg U h).obj y).map g ≫ (discIntoIso d hu disc y into intoIso m').hom =
      (discIntoIso d hu disc y into intoIso m).hom ≫ (d.into.obj _).map g := by
  simp [discIntoIso]

variable {a b : A} (α : disc.obj (((F.map U planeDisks).obj ⟨u⟩).obj y) ≅ (d.mul.obj a).obj b)

/-- Discs whose union is a product attached one after the other. -/
def splitOutIso (out : F.PathCocone puncturedPlane (E ⥤ E))
    (outIso : out.cocone.leg planeDisks (slitHom 0) ≅ disc ⋙ d.out) (P : E) :
    ((out.cocone.leg U h).obj y).obj P ≅ (d.out.obj b).obj ((d.out.obj a).obj P) :=
  discOutIso d hu disc y out outIso P ≪≫ (d.out.mapIso α).app P ≪≫ (d.assocOut P a b).symm

/-- Discs whose union is a product attached to the other side, the inner one first. -/
def splitIntoIso (into : F.PathCocone puncturedPlane (M ⥤ M))
    (intoIso : into.cocone.leg planeDisks (slitHom 0) ≅ disc ⋙ d.into) (m : M) :
    ((into.cocone.leg U h).obj y).obj m ≅ (d.into.obj a).obj ((d.into.obj b).obj m) :=
  discIntoIso d hu disc y into intoIso m ≪≫ (d.into.mapIso (α ≪≫ d.braid a b)).app m ≪≫
    (d.assocIn m b a).symm

end Discs

/-- Actions of the unions of discs of the plane without its origin on two categories, which at
the slit at zero are the attachments. -/
structure RoundAttachments where
  /-- The discs of the attachments. -/
  disc : F.obj planeDisks ⥤ A
  /-- The action on the first category. -/
  out : F.PathCocone puncturedPlane (E ⥤ E)
  /-- The action on the second category. -/
  into : F.PathCocone puncturedPlane (M ⥤ M)
  /-- A disc at the slit at zero is attached to the first category. -/
  outIso : out.cocone.leg planeDisks (slitHom 0) ≅ disc ⋙ d.out
  /-- A disc at the slit at zero is attached to the second category. -/
  intoIso : into.cocone.leg planeDisks (slitHom 0) ≅ disc ⋙ d.into

variable {d F} in
/-- Carrying the inner of two discs in the slit at zero once round is the loop on it followed by
an endomorphism of the disc, the same on both sides, for the pairs of discs in a set: the slit
turns the disc itself as well. -/
def RoundAttachments.HasTurns (R : RoundAttachments d F) (hab : ∀ x y, inner x ≠ outer y)
    (pairs : Set (F.obj twoDisks)) : Prop :=
  ∀ (u : twoDisks.{w}.1 ⟶ Surface.plane false)
    (hu : u ≫ slitHom 0 = nestedHom hab (slitHom 0) (slitHom 0)), ∀ y ∈ pairs,
    ∃ (a b : A) (τ : b ⟶ b)
      (α : R.disc.obj (((F.map twoDisks planeDisks).obj ⟨u⟩).obj y) ≅ (d.mul.obj a).obj b),
      (∀ P, ((R.out.action.move twoDisks (nestedTurn hab)).app y).app P ≫
          (splitOutIso d hu R.disc y α R.out R.outIso P).hom =
        (splitOutIso d hu R.disc y α R.out R.outIso P).hom ≫
          (d.loopOut ((d.out.obj a).obj P) b).hom ≫
            (d.out.map τ).app ((d.out.obj a).obj P)) ∧
      ∀ m, ((R.into.action.move twoDisks (nestedTurn hab)).app y).app m ≫
          (splitIntoIso d hu R.disc y α R.into R.intoIso m).hom =
        (splitIntoIso d hu R.disc y α R.into R.intoIso m).hom ≫
          (d.into.obj a).map ((d.loopIn m b).hom ≫ (d.into.map τ).app m)

namespace MarkedShift

variable {d F} {k : Type w'} [CommRing k] [Preadditive E] [Linear k E] [Preadditive M]
  [Linear k M] {T : Type uT} [Category.{w} T] [Preadditive T] [Linear k T]
  (Q : MarkedShift d k T) (R : RoundAttachments d F)

/-- An endofunctor applied in the first argument of the bifunctor. -/
@[simps]
def outEval : E × M ⥤ (E ⥤ E) ⥤ T where
  obj p := (evaluation E E).obj p.1 ⋙ Q.functor.flip.obj p.2
  map g := (evaluation E E).map g.1 ◫ Q.functor.flip.map g.2

/-- An endofunctor applied in the second argument of the bifunctor. -/
@[simps]
def intoEval : E × M ⥤ (M ⥤ M) ⥤ T where
  obj p := (evaluation M M).obj p.2 ⋙ Q.functor.obj p.1
  map g := (evaluation M M).map g.2 ◫ Q.functor.map g.1

/-- Unions of discs attached in the first argument of the bifunctor. -/
abbrev outCocone : E × M ⥤ F.PathCocone puncturedPlane.{w + 1} T :=
  Q.outEval ⋙ R.out.postcompose

/-- Unions of discs attached in the second argument of the bifunctor. -/
abbrev intoCocone : E × M ⥤ F.PathCocone puncturedPlane.{w + 1} T :=
  Q.intoEval ⋙ R.into.postcompose

/-- The shift of a disc at the slit at zero. -/
def slitShiftApp (p : E × M) (x : F.obj planeDisks) :
    (Q.functor.obj p.1).obj (((R.into.cocone.leg planeDisks (slitHom 0)).obj x).obj p.2) ≅
      (Q.functor.obj (((R.out.cocone.leg planeDisks (slitHom 0)).obj x).obj p.1)).obj p.2 :=
  (Q.functor.obj p.1).mapIso ((R.intoIso.app x).app p.2) ≪≫ Q.shift p.1 (R.disc.obj x) p.2 ≪≫
    (Q.functor.mapIso ((R.outIso.app x).app p.1).symm).app p.2

/-- The shift at the slit at zero for two fixed arguments. -/
def slitShiftAt (p : E × M) :
    (R.into.postcomp (Q.intoEval.obj p)).cocone.leg planeDisks (slitHom 0) ≅
      (R.out.postcomp (Q.outEval.obj p)).cocone.leg planeDisks (slitHom 0) :=
  NatIso.ofComponents (fun x => Q.slitShiftApp R p x) fun {x x'} φ => by
    change (Q.functor.obj p.1).map (((R.into.cocone.leg _ _).map φ).app p.2) ≫ _ =
      _ ≫ (Q.functor.map (((R.out.cocone.leg _ _).map φ).app p.1)).app p.2
    have hi := congr_app (R.intoIso.hom.naturality φ) p.2
    have ho := congr_app (R.outIso.inv.naturality φ) p.1
    simp only [NatTrans.comp_app, Functor.comp_map, Functor.comp_obj] at hi ho
    simp only [slitShiftApp, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
      Iso.app_inv, Category.assoc, Functor.comp_obj]
    rw [← Functor.map_comp_assoc, hi, Functor.map_comp_assoc, shift_natural_middle_assoc]
    rw [← NatTrans.comp_app, ← Functor.map_comp, ho, Functor.map_comp, NatTrans.comp_app]

/-- The shift at the slit at zero, natural in the two arguments and the disc. -/
def slitShift : Q.intoCocone R ⋙ PathCocone.legFunctor planeDisks (slitHom 0) ≅
    Q.outCocone R ⋙ PathCocone.legFunctor planeDisks (slitHom 0) :=
  NatIso.ofComponents (Q.slitShiftAt R) fun {p p'} g => NatTrans.ext (funext fun x => by
    change ((Q.functor.map g.1).app _ ≫ (Q.functor.obj p'.1).map
        (((R.into.cocone.leg planeDisks (slitHom 0)).obj x).map g.2)) ≫
          (Q.slitShiftApp R p' x).hom =
      (Q.slitShiftApp R p x).hom ≫ (Q.functor.obj _).map g.2 ≫
        (Q.functor.map (((R.out.cocone.leg planeDisks (slitHom 0)).obj x).map g.1)).app p'.2
    have hi := (R.intoIso.app x).hom.naturality g.2
    have ho := (R.outIso.app x).inv.naturality g.1
    simp only [slitShiftApp, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
      Iso.app_inv, Category.assoc, Functor.comp_obj]
    simp only [Iso.app_hom, Iso.app_inv, Functor.comp_obj] at hi ho
    rw [← Functor.map_comp_assoc, hi, Functor.map_comp_assoc, ← NatTrans.naturality_assoc,
      shift_natural_right_assoc, shift_natural_left_assoc]
    simp only [NatTrans.naturality]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ho, Functor.map_comp,
      NatTrans.comp_app_assoc])

/-- The shift at a product is the shifts of the first and of the second factor. -/
theorem shift_eq_of_iso (P : E) (m : M) {c a b : A} (α : c ≅ (d.mul.obj a).obj b) :
    (Q.shift P c m).hom =
      (Q.functor.obj P).map ((d.into.map (α ≪≫ d.braid a b).hom).app m ≫ (d.assocIn m b a).inv) ≫
        (Q.shift P a ((d.into.obj b).obj m)).hom ≫
        (Q.shift ((d.out.obj a).obj P) b m).hom ≫
        (Q.functor.map ((d.assocOut P a b).hom ≫ (d.out.map α.inv).app P)).app m := by
  simp only [Iso.trans_hom, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [shift_tensor_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [Iso.map_inv_hom_id_assoc,
    ← Functor.map_comp_assoc _ ((d.into.map (d.braid a b).hom).app m),
    ← NatTrans.comp_app (d.into.map _) (d.into.map _), ← Functor.map_comp d.into, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, ← shift_natural_middle, ← Functor.map_comp_assoc, ← NatTrans.comp_app,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The shift of discs in the slit at zero is the shift of their union. -/
theorem crossPush_slitShiftAt (p : E × M) {U : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    {u : U.1 ⟶ Surface.plane false} {h : U.1 ⟶ puncturedPlane} (hu : u ≫ slitHom 0 = h)
    (y : F.obj U) :
    (crossPush (R.into.postcomp (Q.intoEval.obj p)).cocone
        (R.out.postcomp (Q.outEval.obj p)).cocone u (Q.slitShiftAt R p) hu).hom.app y =
      (Q.functor.obj p.1).map (discIntoIso d hu R.disc y R.into R.intoIso p.2).hom ≫
        (Q.shift p.1 (R.disc.obj (((F.map U planeDisks).obj ⟨u⟩).obj y)) p.2).hom ≫
        (Q.functor.map (discOutIso d hu R.disc y R.out R.outIso p.1).inv).app p.2 := by
  rw [crossPush_app]
  change ((Q.functor.obj p.1).map _ ≫ 𝟙 _) ≫ (Q.slitShiftApp R p _).hom ≫
    (𝟙 _ ≫ (Q.functor.map _).app p.2) = _
  simp only [Category.comp_id, Category.id_comp, slitShiftApp, discIntoIso, discOutIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    evaluation_obj_map, Functor.map_comp, NatTrans.comp_app, Category.assoc, Functor.comp_obj]

/-- The shift of discs whose union is a product is the shifts of the factors in turn. -/
theorem crossPush_slitShiftAt_split (p : E × M)
    {U : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    {u : U.1 ⟶ Surface.plane false} {h : U.1 ⟶ puncturedPlane} (hu : u ≫ slitHom 0 = h)
    (y : F.obj U) {a b : A}
    (α : R.disc.obj (((F.map U planeDisks).obj ⟨u⟩).obj y) ≅ (d.mul.obj a).obj b) :
    (crossPush (R.into.postcomp (Q.intoEval.obj p)).cocone
        (R.out.postcomp (Q.outEval.obj p)).cocone u (Q.slitShiftAt R p) hu).hom.app y =
      (Q.functor.obj p.1).map (splitIntoIso d hu R.disc y α R.into R.intoIso p.2).hom ≫
        (Q.shift p.1 a ((d.into.obj b).obj p.2)).hom ≫
        (Q.shift ((d.out.obj a).obj p.1) b p.2).hom ≫
        (Q.functor.map (splitOutIso d hu R.disc y α R.out R.outIso p.1).inv).app p.2 := by
  rw [crossPush_slitShiftAt Q R p hu y, shift_eq_of_iso Q p.1 p.2 α]
  simp only [splitIntoIso, splitOutIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
    NatTrans.comp_app, Category.assoc]
  rfl

/-- Two discs shifted in turn commute with the inner one going once round. -/
theorem crossPush_slitShiftAt_turn {hab : ∀ x y, inner x ≠ outer y} {pairs : Set (F.obj twoDisks)}
    (hR : R.HasTurns hab pairs) (p : E × M) {u : twoDisks.{w}.1 ⟶ Surface.plane false}
    (hu : u ≫ slitHom 0 = nestedHom hab (slitHom 0) (slitHom 0)) {y : F.obj twoDisks}
    (hy : y ∈ pairs) :
    ((R.into.postcomp (Q.intoEval.obj p)).action.move twoDisks (nestedTurn hab) ≫
        (crossPush (R.into.postcomp (Q.intoEval.obj p)).cocone
          (R.out.postcomp (Q.outEval.obj p)).cocone u (Q.slitShiftAt R p) hu).hom).app y =
      ((crossPush (R.into.postcomp (Q.intoEval.obj p)).cocone
          (R.out.postcomp (Q.outEval.obj p)).cocone u (Q.slitShiftAt R p) hu).hom ≫
        (R.out.postcomp (Q.outEval.obj p)).action.move twoDisks (nestedTurn hab)).app y := by
  obtain ⟨a, b, τ, α, ho, hi⟩ := hR u hu y hy
  rw [NatTrans.comp_app, NatTrans.comp_app, crossPush_slitShiftAt_split Q R p hu y α]
  change (Q.functor.obj p.1).map (((R.into.action.move _ _).app y).app p.2) ≫ _ =
    _ ≫ (Q.functor.map (((R.out.action.move _ _).app y).app p.1)).app p.2
  have ho' : (splitOutIso d hu R.disc y α R.out R.outIso p.1).inv ≫
      ((R.out.action.move twoDisks (nestedTurn hab)).app y).app p.1 =
      ((d.loopOut ((d.out.obj a).obj p.1) b).hom ≫ (d.out.map τ).app ((d.out.obj a).obj p.1)) ≫
        (splitOutIso d hu R.disc y α R.out R.outIso p.1).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact ho p.1
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hi, Functor.map_comp_assoc, shift_natural_right_assoc,
    Functor.map_comp_assoc (Q.functor.obj _), shift_natural_middle_assoc, shift_loop_assoc]
  simp only [← NatTrans.comp_app, ← Functor.map_comp, ho', Category.assoc]

/-- A shift is that of an isomorphism of the cocones on the plane without its origin, as soon as
enough pairs of discs turn by the loops to detect maps between the values at two nested ones. -/
theorem exists_kappa {hab : ∀ x y, inner x ≠ outer y} {pairs : Set (F.obj twoDisks)}
    (hR : R.HasTurns hab pairs)
    (hdet : ∀ (p : E × M)
      (α β : (R.into.postcomp (Q.intoEval.obj p)).cocone.leg twoDisks
          (nestedHom hab (slitHom 0) (slitHom 0)) ⟶
        (R.out.postcomp (Q.outEval.obj p)).cocone.leg twoDisks
          (nestedHom hab (slitHom 0) (slitHom 0))),
      (∀ y ∈ pairs, α.app y = β.app y) → α = β) :
    ∃ κ : Q.intoCocone R ≅ Q.outCocone R,
      Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) = Q.slitShift R :=
  exists_natIso_of_slit (Q.slitShift R) fun p =>
    crossPush_eq_of_turn hab (Q.slitShiftAt R p) fun _ hu =>
      hdet p _ _ fun _ hy => crossPush_slitShiftAt_turn Q R hR p hu hy

section Values

variable {Q R} (κ : Q.intoCocone R ≅ Q.outCocone R)
  {U : {D : Surface.{w + 1} false // D.IsDiskUnion false}}

/-- The value of an isomorphism of the cocones of a shift at discs of the plane without its
origin. -/
def kappaHom (h : U.1 ⟶ puncturedPlane) (y : F.obj U) (P : E) (m : M) :
    (Q.functor.obj P).obj (((R.into.cocone.leg U h).obj y).obj m) ⟶
      (Q.functor.obj (((R.out.cocone.leg U h).obj y).obj P)).obj m :=
  ((κ.hom.app (P, m)).hom.app U h).app y

instance (h : U.1 ⟶ puncturedPlane) (y : F.obj U) (P : E) (m : M) :
    IsIso (kappaHom κ h y P m) :=
  ((PathCocone.appIso (κ.app (P, m)) U h).app y).isIso_hom

/-- At discs in the slit at zero the value is the shift of their union. -/
theorem kappaHom_slit
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) = Q.slitShift R)
    {u : U.1 ⟶ Surface.plane false} {h : U.1 ⟶ puncturedPlane} (hu : u ≫ slitHom 0 = h)
    (y : F.obj U) (P : E) (m : M) :
    kappaHom κ h y P m =
      (Q.functor.obj P).map (discIntoIso d hu R.disc y R.into R.intoIso m).hom ≫
        (Q.shift P (R.disc.obj (((F.map U planeDisks).obj ⟨u⟩).obj y)) m).hom ≫
        (Q.functor.map (discOutIso d hu R.disc y R.out R.outIso P).inv).app m := by
  refine Eq.trans (congrArg (fun t => NatTrans.app t y) ?_) (crossPush_slitShiftAt Q R (P, m) hu y)
  have e : PathCocone.appIso (κ.app (P, m)) planeDisks (slitHom 0) = Q.slitShiftAt R (P, m) :=
    Iso.ext (congr_app (congrArg Iso.hom hκ) (P, m))
  rw [← e]
  refine (cancel_mono ((R.out.postcomp (Q.outEval.obj (P, m))).cocone.cell (D' := planeDisks) u
    (slitHom 0) h hu).hom).1 ?_
  exact ((κ.hom.app (P, m)).hom.comm (D' := planeDisks) u (slitHom 0) h hu).trans
    (crossPush_comm _ _ u (PathCocone.appIso (κ.app (P, m)) planeDisks (slitHom 0)) hu).symm

/-- The values commute with isotopies. -/
theorem kappaHom_move {h h' : U.1 ⟶ puncturedPlane} (γ : Path h h') (y : F.obj U) (P : E) (m : M) :
    (Q.functor.obj P).map (((R.into.action.move U γ).app y).app m) ≫ kappaHom κ h' y P m =
      kappaHom κ h y P m ≫ (Q.functor.map (((R.out.action.move U γ).app y).app P)).app m :=
  congr_app ((κ.hom.app (P, m)).move_comm U γ) y

/-- The values are natural in the first category. -/
theorem kappaHom_natural_left (h : U.1 ⟶ puncturedPlane) (y : F.obj U) {P P' : E} (g : P ⟶ P')
    (m : M) :
    (Q.functor.map g).app _ ≫ kappaHom κ h y P' m =
      kappaHom κ h y P m ≫ (Q.functor.map (((R.out.cocone.leg U h).obj y).map g)).app m := by
  have := congr_app (congrArg (fun t => t.hom.app U h) (κ.hom.naturality
    (show ((P, m) : E × M) ⟶ (P', m) from (g, 𝟙 m)))) y
  change ((Q.functor.map g).app (((R.into.cocone.leg U h).obj y).obj m) ≫
      (Q.functor.obj P').map (((R.into.cocone.leg U h).obj y).map (𝟙 m))) ≫ kappaHom κ h y P' m =
    kappaHom κ h y P m ≫ (Q.functor.obj (((R.out.cocone.leg U h).obj y).obj P)).map (𝟙 m) ≫
      (Q.functor.map (((R.out.cocone.leg U h).obj y).map g)).app m at this
  simpa using this

/-- The values are natural in the second category. -/
theorem kappaHom_natural_right (h : U.1 ⟶ puncturedPlane) (y : F.obj U) (P : E) {m m' : M}
    (g : m ⟶ m') :
    (Q.functor.obj P).map (((R.into.cocone.leg U h).obj y).map g) ≫ kappaHom κ h y P m' =
      kappaHom κ h y P m ≫ (Q.functor.obj (((R.out.cocone.leg U h).obj y).obj P)).map g := by
  have := congr_app (congrArg (fun t => t.hom.app U h) (κ.hom.naturality
    (show ((P, m) : E × M) ⟶ (P, m') from (𝟙 P, g)))) y
  change ((Q.functor.map (𝟙 P)).app (((R.into.cocone.leg U h).obj y).obj m) ≫
      (Q.functor.obj P).map (((R.into.cocone.leg U h).obj y).map g)) ≫ kappaHom κ h y P m' =
    kappaHom κ h y P m ≫ (Q.functor.obj (((R.out.cocone.leg U h).obj y).obj P)).map g ≫
      (Q.functor.map (((R.out.cocone.leg U h).obj y).map (𝟙 P))).app m' at this
  simpa using this

attribute [reassoc] kappaHom_move kappaHom_natural_left kappaHom_natural_right

end Values

end MarkedShift

end FactorizationHomology.Bridge

end
