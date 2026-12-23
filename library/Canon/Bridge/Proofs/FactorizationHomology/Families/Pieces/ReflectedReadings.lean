/-
Identifications of reflected data from readings of data on planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.RetractReadings
import Canon.Bridge.Proofs.FactorizationHomology.Families.Selections
import Canon.Lemmas.PrOperad.CellMap.EdgeGauge

/-!
# Identifications from readings

When the value of data on planes at a morphism is read by a functor, and that functor between the
parts is identified with the functor of a morphism of families, the restricted data are identified
with that morphism.  At a composite the identification is the reflected reading of the composite,
followed by those of the parts.

* `castTuple`, `functor_readFamHom`: morphisms read between equal families.
* `Parts.readingCell`: the identification; `Parts.cellApp_readingCell_comp` at composites.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable {k : Type w} [CommRing k]

/-- Tuples in equal categories. -/
def castTuple {m : ℕ} {c c' : Fin m → Pr.{w, w, w+1} k} (h : c = c') :
    (PrOp.Fam.of c).total ⥤ (PrOp.Fam.of c').total :=
  Functor.pi' fun i => Pi.eval (fun i => (PrOp.Fam.of c).cat i) i ⋙ castCat (congrFun h i)

theorem functor_readFamHom {m n : ℕ} {c c' : Fin m → Pr.{w, w, w+1} k}
    {d d' : Fin n → Pr.{w, w, w+1} k} (hc : c = c') (hd : d = d')
    (R : PrOp.Fam.of c ⟶ PrOp.Fam.of d) :
    Hom.functor ((CellMap.readHom (congrArg PrOp.Fam.of hc) (congrArg PrOp.Fam.of hd)).obj R) =
      castTuple hc.symm ⋙ Hom.functor R ⋙ castTuple hd := by
  subst hc hd
  rfl

theorem index_readFamHom {m n : ℕ} {c c' : Fin m → Pr.{w, w, w+1} k}
    {d d' : Fin n → Pr.{w, w, w+1} k} (hc : c = c') (hd : d = d')
    (R : PrOp.Fam.of c ⟶ PrOp.Fam.of d) :
    Hom.index ((CellMap.readHom (congrArg PrOp.Fam.of hc) (congrArg PrOp.Fam.of hd)).obj R) =
      Hom.index R := by
  subst hc hd
  rfl

namespace Parts

variable {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {κ : Type}
  {B : Pr.{w, w, w+1} k} {A : κ → Pr.{w, w, w+1} k} {S : Parts B A} {Q : FamClass U hC}
  {piece : κ → C} {F : PlanesForget Q piece} {V : PlanesPseudo B} (hV : S.IsStable F V)
  {l m n : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ}

/-- The identification from a reading and an identification of the reflected functor. -/
def readingCell (f : Q.pieces piece a ⟶ Q.pieces piece b)
    {R : piecesValue A a ⟶ piecesValue A b}
    (hi : Hom.index R = OperadicNerve.Fam.Hom.index f.1)
    {L : (planesPower B l).total ⥤ (planesPower B m).total}
    (r : Hom.functor ((V.val l m).obj ⟨F.map a b f⟩) ≅ L)
    (e : Hom.functor (S.inclHom a) ⋙ L ⋙ Hom.functor (S.projHom b) ≅ Hom.functor R) :
    ((toPieces hV).val a b).obj ⟨f⟩ ⟶ R :=
  cellOfIso (((toPieces hV).index_val f).trans hi.symm)
    (Functor.isoWhiskerLeft (Hom.functor (S.inclHom a))
      (Functor.isoWhiskerRight r (Hom.functor (S.projHom b))) ≪≫ e)

theorem cellApp_readingCell (f : Q.pieces piece a ⟶ Q.pieces piece b)
    {R : piecesValue A a ⟶ piecesValue A b}
    (hi : Hom.index R = OperadicNerve.Fam.Hom.index f.1)
    {L : (planesPower B l).total ⥤ (planesPower B m).total}
    (r : Hom.functor ((V.val l m).obj ⟨F.map a b f⟩) ≅ L)
    (e : Hom.functor (S.inclHom a) ⋙ L ⋙ Hom.functor (S.projHom b) ≅ Hom.functor R)
    (x : (piecesValue A a).total) :
    cellApp (readingCell hV f hi r e) x =
      (Hom.functor (S.projHom b)).map (r.hom.app ((Hom.functor (S.inclHom a)).obj x)) ≫
        e.hom.app x :=
  rfl

/-- At a composite, the reflected reading of the composite and those of the parts. -/
theorem cellApp_readingCell_comp (f : Q.pieces piece a ⟶ Q.pieces piece b)
    (g : Q.pieces piece b ⟶ Q.pieces piece c) (h : Q.pieces piece a ⟶ Q.pieces piece c)
    (hfg : f ≫ g = h)
    {R : piecesValue A a ⟶ piecesValue A b} {T : piecesValue A b ⟶ piecesValue A c}
    (hi : Hom.index R = OperadicNerve.Fam.Hom.index f.1)
    (hi' : Hom.index T = OperadicNerve.Fam.Hom.index g.1)
    {L : (planesPower B l).total ⥤ (planesPower B m).total}
    {M : (planesPower B m).total ⥤ (planesPower B n).total}
    (r : Hom.functor ((V.val l m).obj ⟨F.map a b f⟩) ≅ L)
    (r' : Hom.functor ((V.val m n).obj ⟨F.map b c g⟩) ≅ M)
    (e : Hom.functor (S.inclHom a) ⋙ L ⋙ Hom.functor (S.projHom b) ≅ Hom.functor R)
    (e' : Hom.functor (S.inclHom b) ⋙ M ⋙ Hom.functor (S.projHom c) ≅ Hom.functor T)
    (x : (piecesValue A a).total) :
    cellApp ((toPieces hV).comp f g h hfg ≫
        hcomp (readingCell hV f hi r e) (readingCell hV g hi' r' e')) x =
      (Hom.functor (S.projHom c)).map
          (cellApp (V.comp (F.map a b f) (F.map b c g) (F.map a c h)
              ((F.map_comp f g).symm.trans (congrArg (F.map a c) hfg)))
              ((Hom.functor (S.inclHom a)).obj x) ≫
            (Hom.functor ((V.val m n).obj ⟨F.map b c g⟩)).map
              (r.hom.app ((Hom.functor (S.inclHom a)).obj x)) ≫
            r'.hom.app (L.obj ((Hom.functor (S.inclHom a)).obj x))) ≫
        (Hom.functor (S.projHom c)).map
            (M.map ((S.adjunction b).unit.app (L.obj ((Hom.functor (S.inclHom a)).obj x)) ≫
              (Hom.functor (S.inclHom b)).map (e.hom.app x))) ≫
          e'.hom.app ((Hom.functor R).obj x) := by
  refine (cellApp_comp _ _ x).trans ((congrArg (_ ≫ ·) (cellApp_hcomp' _ _ x)).trans ?_)
  exact cellApp_compCell_read hV f g h hfg x r'.hom
    (r.hom.app ((Hom.functor (S.inclHom a)).obj x)) (e.hom.app x)
    (e'.hom.app ((Hom.functor R).obj x))

end Parts

end FactorizationHomology.Bridge

end
