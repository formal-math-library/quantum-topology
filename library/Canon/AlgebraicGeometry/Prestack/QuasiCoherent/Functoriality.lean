import Canon.AlgebraicGeometry.Prestack.QuasiCoherent
import Canon.AlgebraicGeometry.Prestack.Passable
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Pushforward


universe w v u

open CategoryTheory Limits Opposite Simplicial SSet

noncomputable section

namespace AlgebraicGeometry

def Scheme.toPrestack : Scheme.{u} ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj AffineScheme.forgetToScheme.op

def Scheme.separatedFiniteType : MorphismProperty Scheme.{u} :=
  fun _ _ f => LocallyOfFiniteType f ∧ QuasiCompact f ∧ IsSeparated f

abbrev SchAft (k : Type u) [Field k] :=
  Scheme.separatedFiniteType.{u}.Over ⊤ (Spec (CommRingCat.of k))

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ) (k : Type u) [Field k]

def qcohStarSchAft : (SchAft k)ᵒᵖ ⥤ SSet.{u + 1} :=
  (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _ ⋙ Scheme.toPrestack).op ⋙ Q.qcohFunctor

variable {Q} in
def directImagesComap {Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y₁ ⟶ Y₂)
    (R : RightAdjointDiagram (Q.diagramQCat Y₂)) : RightAdjointDiagram (Q.diagramQCat Y₁) where
  right g := R.right ((CategoryOfElements.map f).map g)
  adj g := R.adj ((CategoryOfElements.map f).map g)

variable {Q} in
structure QCohCo.Pushforward {Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y₁ ⟶ Y₂)
    {R : RightAdjointDiagram (Q.diagramQCat Y₂)} (C₁ : Q.QCohCo Y₁ (directImagesComap f R))
    (C₂ : Q.QCohCo Y₂ R) where
  functor : C₁.cat.carrier ⟶ C₂.cat.carrier
  continuous : PreservesSmallColimits.{w} functor
  ins_functor (i : Y₁.Elements) : ∃ H : Homotopy (C₁.ins i ≫ functor)
    (C₂.ins ((CategoryOfElements.map f).obj i)), H.ComponentwiseInvertible

def compacts (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : (Q.qcoh Y).Subcomplex :=
  fullSubcomplex _ fun F => IsCompactObject.{w} F

variable [∀ Y : AffineScheme.{u}ᵒᵖ ⥤ Type u, (Q.qcoh Y).Quasicategory]

abbrev qcohStarSchAftQCat : (SchAft k)ᵒᵖ ⥤ QCat.{u + 1} :=
  ObjectProperty.lift _ (Q.qcohStarSchAft k) fun X =>
    (inferInstance : (Q.qcoh (Scheme.toPrestack.obj X.unop.left)).Quasicategory)

structure QCohSchAft extends RightAdjointDiagram (Q.qcohStarSchAftQCat k) where
  continuous {X X' : SchAft k} (f : X ⟶ X') : PreservesSmallColimits.{w} (right f.op).hom

variable {Q k} in
def QCohSchAft.push (P : Q.QCohSchAft k) {X X' : SchAft k} (f : X ⟶ X') :
    Q.qcoh (Scheme.toPrestack.obj X.left) ⟶ Q.qcoh (Scheme.toPrestack.obj X'.left) :=
  (P.right f.op).hom

structure IndExtendedPushforward {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (e : Y ⟶ Z) {ι : Type v}
    [Preorder ι] (U : ι ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u) (j : U ⟶ (Functor.const ι).obj Y)
    (E : DGCat.{w} V μ) (B : (Q.qcoh Z).Subcomplex) (κ : (B : SSet.{u + 1}) ⟶ E.carrier) where
  push (a : ι) : Q.Pushforward (j.app a ≫ e)
  restrictPush (a : ι) : ((Q.compacts (U.obj a) : SSet.{u + 1})) ⟶ (B : SSet.{u + 1})
  restrictPush_ι (a : ι) : restrictPush a ≫ B.ι = (Q.compacts (U.obj a)).ι ≫ (push a).push
  generated (a : ι) (G₁ G₂ : Q.qcoh (U.obj a) ⟶ E.carrier) : PreservesSmallColimits.{w} G₁ →
    PreservesSmallColimits.{w} G₂ → (∃ H : Homotopy ((Q.compacts (U.obj a)).ι ≫ G₁)
      ((Q.compacts (U.obj a)).ι ≫ G₂), H.ComponentwiseInvertible) →
    ∃ H : Homotopy G₁ G₂, H.ComponentwiseInvertible
  functor (a : ι) : Q.qcoh (U.obj a) ⟶ E.carrier
  continuous (a : ι) : PreservesSmallColimits.{w} (functor a)
  compacts_functor (a : ι) : ∃ H : Homotopy ((Q.compacts (U.obj a)).ι ≫ functor a)
    (restrictPush a ≫ κ), H.ComponentwiseInvertible
  transition {a b : ι} (h : a ⟶ b) : Q.Pushforward (U.map h)
  transition_functor {a b : ι} (h : a ⟶ b) :
    ∃ H : Homotopy ((transition h).push ≫ functor b) (functor a), H.ComponentwiseInvertible

end AffineQCoh

end AlgebraicGeometry

end
