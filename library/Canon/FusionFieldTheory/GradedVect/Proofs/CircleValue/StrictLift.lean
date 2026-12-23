/-
The rows of a theory of curves, as strict maps.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.BaseTrack
import Canon.FusionFieldTheory.Proofs.Components.StrictHom
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# The strict rows of a theory of curves

A homotopy coherent theory is a natural family of maps into the replacement of its target. So the
rows of a theory of curves, filled to simplices of the total simplicial space, are strict natural
maps, in one component of maps of diagrams with the rows collapsed onto the squares.

## Main definitions

* `FusionFieldTheory.CircleValue.rowsTheory`: the first rows of a theory.
* `FusionFieldTheory.CircleValue.rowValue`: the first rows of strict values, filled.

## Main results

* `FusionFieldTheory.CircleValue.evalAt_rowsTheory`: the value of the first rows at a point.
* `FusionFieldTheory.CircleValue.π₀_mk_ofHom_strictHom_rowsTheory`: rows as strict values.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism CobordismLow
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Codiagonal (rowCells baseUnit)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Curves read in two directions at the index of a first row. -/
def toRowLevel : curves ⟶ rowLevel ⋙ forgetLast ⋙ curves :=
  (Functor.leftUnitor curves).inv ≫ Functor.whiskerRight rowUnit curves

/-- The first rows of a theory of curves read in two directions. -/
def rowsTheory (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌) :
    (coherentNat curves (Functor.uncurry.obj (rowCells C))) _⦋0⦌ :=
  (coherentNat.precomp toRowLevel _).app (op ⦋0⦌)
    ((coherentNat.reindex rowLevel _ _).app (op ⦋0⦌) u)

/-- The rows at a point have the value of the theory there, read in two directions. -/
theorem evalAt_rowsTheory (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌)
    (d : Local.Index 1) (y : curves.obj d _⦋0⦌) :
    (coherentNat.evalAt d y).app (op ⦋0⦌) (rowsTheory u) =
      (coherentNat.evalAt (rowLevel.obj d) ((toRowLevel.app d).app (op ⦋0⦌) y)).app (op ⦋0⦌) u := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNat.precomp_evalAt
    (G := rowLevel ⋙ Functor.uncurry.obj C) toRowLevel d y) (op ⦋0⦌)) _).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNat.reindex_evalAt rowLevel
    (forgetLast ⋙ curves) (Functor.uncurry.obj C) d ((toRowLevel.app d).app (op ⦋0⦌) y))
      (op ⦋0⦌)) u

variable (C) in
/-- The diagram of the total simplicial space, curried and uncurried. -/
def toTotal : Codiagonal.diagram C ⟶ Functor.uncurry.obj (Codiagonal.obj C) :=
  (Functor.currying.counitIso.app (Codiagonal.diagram C)).inv

/-- The first rows of strict values, filled to simplices of the total simplicial space. -/
def rowValue (φ : forgetLast ⋙ curves ⟶ Local.model C) :
    curves ⟶ Functor.uncurry.obj (Codiagonal.obj C) :=
  toRowLevel ≫ Functor.whiskerLeft rowLevel φ ≫ rowFill C ≫ toTotal C

/-- The collapsed rows of a theory, as strict values, are in the component of its filled rows. -/
theorem π₀_mk_ofHom_strictHom_rowsTheory (hC : Local.IsTarget C)
    (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (strictHom (rowsTheory u) ≫
        Canon.InjectiveReplacement.map (Functor.uncurry.map
          (baseUnit (rowCells C) ≫ Codiagonal.map (collapseCells C))))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (rowValue (strictHom u) ≫
        Canon.InjectiveReplacement.unit _)) := by
  let ρ : rowLevel ⋙ Functor.uncurry.obj C ⟶ Functor.uncurry.obj (Codiagonal.obj C) :=
    Functor.uncurry.map (baseUnit (rowCells C) ≫ Codiagonal.map (collapseCells C))
  have hT : Canon.IsInjectivelyFibrant
      (Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj C))) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦
      Canon.mapSpace.kanComplex (Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hC.kan d)
  let R₁ := Canon.InjectiveReplacement.reindex rowLevel (Functor.uncurry.obj C) ≫
    Canon.InjectiveReplacement.map ρ
  let R₂ := rowFill C ≫ toTotal C ≫
    Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj C))
  let η := Functor.whiskerLeft rowLevel (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  have hρ : η ≫ rowFill C ≫ toTotal C = ρ :=
    NatTrans.ext (funext fun x ↦ ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (baseUnit_map_collapseCells x).symm))
  have hη : η ≫ R₁ = η ≫ R₂ := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [Canon.InjectiveReplacement.whiskerLeft_unit_reindex]
    refine (Canon.InjectiveReplacement.unit_map ρ).trans ?_
    conv_lhs => rw [← hρ]
    simp only [R₂, Category.assoc]
  have hR : SSet.π₀.mk (Canon.mapSpace.ofHom R₁) = SSet.π₀.mk (Canon.mapSpace.ofHom R₂) := by
    refine ((Bridge.isWeakEquivalence_iff _).1
      (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise (f := η)
        (fun x ↦ Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (rowLevel.obj x))
        hT)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ?_
    refine NatTrans.ext (funext fun x ↦ ?_)
    refine (whiskerRight_fst_assoc _ _ _).trans
      (Eq.trans ?_ (whiskerRight_fst_assoc _ _ _).symm)
    exact congrArg (fun t ↦ fst _ _ ≫ NatTrans.app t x) hη
  have e' := congrArg (SSet.mapπ₀ (Canon.mapSpace.precomp
    (toRowLevel ≫ Functor.whiskerLeft rowLevel (strictHom u)) _)) hR
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e'
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (e'.trans (congrArg SSet.π₀.mk ?_))
  · refine NatTrans.ext (funext fun x ↦ ?_)
    refine Eq.trans ?_ (whiskerRight_fst_assoc _ _ _).symm
    refine congrArg (fst _ _ ≫ ·) ?_
    have h₁ : strictHom (G := rowLevel ⋙ Functor.uncurry.obj C) (rowsTheory u) =
        toRowLevel ≫ Functor.whiskerLeft rowLevel (strictHom u) ≫
          Canon.InjectiveReplacement.reindex rowLevel (Functor.uncurry.obj C) :=
      (strictHom_precomp (G := rowLevel ⋙ Functor.uncurry.obj C) toRowLevel _).trans
        (congrArg (toRowLevel ≫ ·) (strictHom_reindex rowLevel u))
    refine (congrArg (fun t ↦ NatTrans.app t x ≫ (Canon.InjectiveReplacement.map ρ).app x)
      h₁).trans ?_
    exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)
  · refine NatTrans.ext (funext fun x ↦ ?_)
    refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    simp only [rowValue, R₂, NatTrans.comp_app, Category.assoc]

end FusionFieldTheory.CircleValue
