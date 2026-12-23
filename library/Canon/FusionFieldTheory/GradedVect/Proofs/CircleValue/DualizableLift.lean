/-
Dualizable objects of the undercategory over the value of a theory of curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ObjectEvaluation
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.StrictLift
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisationBase
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisedDualizable
import Canon.FusionFieldTheory.Proofs.LaxCoslice.BendingLift
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PairingCap

/-!
# Dualizable objects over the value of a theory

A 1-morphism out of the unit is an object under the unit.  The object of the undercategory
realising it lies over the value of a theory of curves as soon as its end does, and it is
dualizable as soon as it is, up to isomorphism, the first component of a pairing with folded
snakes.

## Main results

* `FusionFieldTheory.CircleValue.π₀_proj_realiseUnder_rowsTheory`: the base of a realised object.
* `FusionFieldTheory.CircleValue.exists_foldedSnake_under`: the pairing at a 1-morphism out of the
  unit.
* `FusionFieldTheory.CircleValue.exists_dualizableLift_of_snake`: the dualizable object.
* `FusionFieldTheory.CircleValue.exists_dualizableLift`: the same in a target with duals.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.Slices (forgetLast)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Codiagonal (decalage proj rowCells rowObject baseUnit pointIndex unitLabel
  labelMap_unitPoint realiseUnder)
open HigherCat.NUpleSimplicialSpace (objMap)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} (hC : IsSymmetricMonoidalComplete C)

/-- **The base of a realised object over the value of a theory.** An object under the unit ending
at the value of a theory is realised over that value. -/
theorem π₀_proj_realiseUnder_rowsTheory
    (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌)
    (X : BicatCoslice (unitLabel e hC oneLabel))
    (hu : SSet.π₀.mk (rowObject C oneLabel X.obj.mark) = SSet.π₀.mk
      ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌) (rowsTheory u))) :
    SSet.π₀.mk ((((proj C).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        ((realiseUnder e hC oneLabel).obj X).as) =
      SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
        ((coherentNat.postcomp curves (Functor.uncurry.map (baseUnit (rowCells C)))).app
          (op ⦋0⦌) (rowsTheory u))) := by
  refine (Codiagonal.π₀_proj_realiseUnder hC X).trans ?_
  let φ := ((baseUnit (rowCells C)).app oneLabel).app (op (zeroIndex 1))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNat.postcomp_evalAt
    (Functor.uncurry.map (baseUnit (rowCells C))) (objectIndex 1) (framesPoint 1)) (op ⦋0⦌))
      (rowsTheory u)
  have e' : (Functor.uncurry.map (baseUnit (rowCells C))).app (objectIndex 1) = φ :=
    Functor.uncurry_map_app _ _
  rw [e'] at h
  refine Eq.trans ?_ (congrArg SSet.π₀.mk h).symm
  exact (SSet.mapπ₀_mk φ _).symm.trans ((congrArg (SSet.mapπ₀ φ) hu).trans (SSet.mapπ₀_mk φ _))

/-- **The dualizable object over the value.** An object under the unit ending at the value of a
theory, and isomorphic to the first component of a pairing with folded snakes, is realised by a
dualizable object of the undercategory over that value. -/
theorem exists_dualizableLift_of_snake
    (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌)
    {X : BicatCoslice (unitLabel e hC oneLabel)}
    (hu : SSet.π₀.mk (rowObject C oneLabel X.obj.mark) = SSet.π₀.mk
      ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌) (rowsTheory u)))
    {P : BicatCoslice (unitLabel e hC twoLabel)}
    {ε : (UnderUnits.push (labelMap_unitPoint e hC) gammaFold).obj P ⟶
      UnderUnits.base (U := unitLabel e hC) oneLabel}
    (hP : UnderUnits.HasFoldedSnake (labelMap_unitPoint e hC) P ε)
    (hP' : UnderUnits.HasFoldedSnake (labelMap_unitPoint e hC)
      ((UnderUnits.push (labelMap_unitPoint e hC) TensorObj.swapLabel).obj P)
      (eqToHom (UnderUnits.push_swap_gammaFold (labelMap_unitPoint e hC) P) ≫ ε))
    (k : (UnderUnits.push (labelMap_unitPoint e hC) fstLabel).obj P ≅ X) :
    ∃ (x : ((Codiagonal.obj (decalage C)).obj (1 : ℕ)).Obj)
      (_ : IsDualizable (Codiagonal.isSymmetricMonoidalComplete_under hC).1 x),
      SSet.π₀.mk ((((proj C).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) x) =
          SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
            ((coherentNat.postcomp curves (Functor.uncurry.map (baseUnit (rowCells C)))).app
              (op ⦋0⦌) (rowsTheory u))) ∧
        hoCat.mk x = (realiseUnder e hC oneLabel).obj X :=
  ⟨((realiseUnder e hC oneLabel).obj X).as,
    Codiagonal.isDualizable_realiseUnder e hC hP hP' ((realiseUnder e hC oneLabel).mapIso k.symm),
    π₀_proj_realiseUnder_rowsTheory hC u X hu, rfl⟩

/-- **The pairing at an object under the unit.** In a target with duals a 1-morphism out of the
unit is, up to isomorphism, the first component of a pairing with folded snakes on both sides. -/
theorem exists_foldedSnake_under (hd : HasDuals C) {a : LabelBicat hC oneLabel}
    (f : unitLabel e hC oneLabel ⟶ a) :
    ∃ (P : BicatCoslice (unitLabel e hC twoLabel))
      (ε : (UnderUnits.push (labelMap_unitPoint e hC) gammaFold).obj P ⟶
        UnderUnits.base (U := unitLabel e hC) oneLabel),
      Nonempty ((⟨a, f⟩ : BicatCoslice (unitLabel e hC oneLabel)) ≅
        (UnderUnits.push (labelMap_unitPoint e hC) fstLabel).obj P) ∧
      UnderUnits.HasFoldedSnake (labelMap_unitPoint e hC) P ε ∧
      UnderUnits.HasFoldedSnake (labelMap_unitPoint e hC)
        ((UnderUnits.push (labelMap_unitPoint e hC) TensorObj.swapLabel).obj P)
        (eqToHom (UnderUnits.push_swap_gammaFold (labelMap_unitPoint e hC) P) ≫ ε) := by
  obtain ⟨p, j, ev, hj, hev, hev'⟩ :=
    exists_isEvaluation_both hC hd.1 a (unitLabel e hC noLabel)
  obtain ⟨j', ⟨η'⟩, ⟨η⟩⟩ := id hj
  have key : ∀ {x y : LabelBicat hC oneLabel} (h : x = y), IsInvertible (eqToHom h) := by
    rintro x _ rfl
    exact ⟨𝟙 x, ⟨(Bicategory.leftUnitor _).symm⟩, ⟨Bicategory.leftUnitor _⟩⟩
  let v := eqToHom (labelMap_unitPoint e hC (SegalGamma.unitHom oneLabel))
  obtain ⟨l, ⟨adj⟩⟩ := exists_leftAdjoint_of_hasDuals hC hd (f ≫ j')
  obtain ⟨P, ε, -, ⟨k⟩, hP, hP'⟩ :=
    UnderUnits.exists_hasFoldedSnake (labelMap_unitPoint e hC) (ownPair p) (ev ≫ v)
      (isEvaluation_comp hev (key _)) (isEvaluation_comp hev' (key _)) adj
      (fun h ↦ exists_leftAdjoint_of_hasDuals hC hd h)
  let α : (f ≫ j') ≫ j ≅ f :=
    Bicategory.associator f j' j ≪≫ Bicategory.whiskerLeftIso f η ≪≫ Bicategory.rightUnitor f
  have hr := BicatCoslice.isIso_homMk
    (X := (⟨_, f ≫ j'⟩ : BicatCoslice (unitLabel e hC oneLabel))) (Y := ⟨a, f⟩) j j' η'.symm η α.hom
  exact ⟨P, ε, ⟨(@asIso _ _ _ _ _ hr).symm ≪≫ k⟩, hP, hP'⟩

/-- **The dualizable lift.** In a target with duals the object under the unit of a 1-morphism into
the value of a theory is realised by a dualizable object of the undercategory over that value. -/
theorem exists_dualizableLift (hd : HasDuals C)
    (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌)
    {a : LabelBicat hC oneLabel} (f : unitLabel e hC oneLabel ⟶ a)
    (hu : SSet.π₀.mk (rowObject C oneLabel a.mark) = SSet.π₀.mk
      ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌) (rowsTheory u))) :
    ∃ (x : ((Codiagonal.obj (decalage C)).obj (1 : ℕ)).Obj)
      (_ : IsDualizable (Codiagonal.isSymmetricMonoidalComplete_under hC).1 x),
      SSet.π₀.mk ((((proj C).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) x) =
          SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
            ((coherentNat.postcomp curves (Functor.uncurry.map (baseUnit (rowCells C)))).app
              (op ⦋0⦌) (rowsTheory u))) ∧
        hoCat.mk x = (realiseUnder e hC oneLabel).obj ⟨a, f⟩ := by
  obtain ⟨P, ε, ⟨k⟩, hP, hP'⟩ := exists_foldedSnake_under hC hd f
  exact exists_dualizableLift_of_snake hC u (X := ⟨a, f⟩) hu hP hP' k.symm

end FusionFieldTheory.CircleValue
