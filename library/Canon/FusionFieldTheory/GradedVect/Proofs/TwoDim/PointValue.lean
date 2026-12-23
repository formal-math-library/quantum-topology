/-
The value of a strict theory of curves at the point, read in the model.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SeparableTarget
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.NonEmpty
import Canon.FusionFieldTheory.Proofs.Components.StrictHom

/-!
# The value at the point in the model

A theory of curves, read as a strict theory in the model, has at a point of one colour the
value of the theory at the point. If that is the truncation of an object of the target, it is
the mark of the object in the model.

## Main results

* `FusionFieldTheory.TwoDim.counit_objectCell_toModelCells`: the mark of an object in the model.
* `FusionFieldTheory.TwoDim.π₀_mk_curveCell_strictHom`: the value of a strict theory at the point.
* `FusionFieldTheory.TwoDim.π₀_mk_curveCell_strictHom_objMark`: at the truncation of an object.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism HigherCat.NUpleSimplicialSpace
open CobordismLow (objectIndex)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions forgetLast colouredPairing plainColour colourVertex curveCell)
open CobordismLow.Local (model)
open CobordismLow.DimensionTwo.DualPart (labelCells)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- The mark of an object read in the model has in the target the object in two directions. -/
theorem counit_objectCell_toModelCells (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (d : (D.obj (1 : ℕ)).Obj) :
    (Canon.InjectiveReplacement.counit (Functor.uncurry.obj (D ⋙ truncation 2 1))
        (objectIndex 2)).app (op ⦋0⦌)
      (((model (D ⋙ truncation 2 1)).map objectCell).app (op ⦋0⦌)
        (Bridge.mapPoint (SeparablePart.toModelCells D)
          (Dualizable.objMark (D.obj (1 : ℕ)) d))) =
      ((D.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app
        (op ⦋0⦌) d := by
  let G := Functor.uncurry.obj (D ⋙ truncation 2 1)
  let K := CobordismLow.Local.Index.mk 1 (CobordismLow.DimensionTwo.DualPart.cellIndex 0 0)
  let m : (G.obj K) _⦋0⦌ :=
    Bridge.mapPoint (Dualizable.truncationCells (D.obj (1 : ℕ))).hom
      (Dualizable.objMark (D.obj (1 : ℕ)) d)
  show (Canon.InjectiveReplacement.counit G (objectIndex 2)).app (op ⦋0⦌)
    (((model (D ⋙ truncation 2 1)).map objectCell).app (op ⦋0⦌)
      (((Canon.InjectiveReplacement.unit G).app K).app (op ⦋0⦌) m)) = _
  rw [← NatTrans.comp_app_apply ((Canon.InjectiveReplacement.unit G).app K),
    ← (Canon.InjectiveReplacement.unit G).naturality, NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply ((Canon.InjectiveReplacement.unit G).app (objectIndex 2)),
    Canon.InjectiveReplacement.unit_counit]
  have h : ∀ {a b c : Fin 3 → SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
      (z : ((D.obj (1 : ℕ)).obj (op c)) _⦋0⦌),
      ((D.obj (1 : ℕ)).map f.op).app (op ⦋0⦌) (((D.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) z) =
        ((D.obj (1 : ℕ)).map (f ≫ g).op).app (op ⦋0⦌) z := fun f g z => by
    rw [op_comp, Functor.map_comp]
    rfl
  show ((G.map objectCell).app (op ⦋0⦌)) m = _
  dsimp only [m, Dualizable.truncationCells]
  simp only [G, objectCell, Functor.uncurry_obj_map]
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  refine (h _ _ _).trans ((h _ _ _).trans ?_)
  exact congrArg (fun φ => ((D.obj (1 : ℕ)).map (Quiver.Hom.op φ)).app (op ⦋0⦌) d)
    (funext fun i => Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)

/-- Without colours the plain point of one colour is the continuous point. -/
theorem forgetColour_plainColour (y : Directions) :
    (RotationSphere.forgetColour.app (objectIndex 2)).app (op ⦋0⦌)
        (((colouredPairing Directions).app (forgetLast.obj (objectIndex 2))).app (op ⦋0⦌)
          (PBordFrGamma.point 1, colourVertex y)) =
      (RotationSphere.continuousCurves.app (objectIndex 2)).app (op ⦋0⦌)
        (PBordFrGamma.point 1) :=
  congrArg (fun t => (t.app (objectIndex 2)).app (op ⦋0⦌) (PBordFrGamma.point 1, colourVertex y))
    RotationSphere.smoothToColoured_forgetColour

/-- **The value at the point.** A theory of curves, read strictly in the model, has at a point of
one colour, in the target, its value at the point. -/
theorem counit_curveCell_strictHom (y : Directions) :
    (Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) (objectIndex 2)).app (op ⦋0⦌)
      (((model C).map objectCell).app (op ⦋0⦌)
        (curveCell (RotationSphere.forgetColour ≫ strictHom u)
          (((plainColour y).app _).app (op ⦋0⦌) CobordismLow.DimensionOne.openPoint))) =
      (evalBase C).app (op ⦋0⦌) ((constantColour C).app (op ⦋0⦌)
        ((RotationSphere.smoothTheory C).app (op ⦋0⦌) u)) := by
  have hid : CobordismLow.Slices.cellRead 1 0 ≫ forgetLast.map objectCell =
      𝟙 (CobordismLow.DimensionOne.Index.mk 1 0) :=
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun _ ↦
      Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _))
  have e : ((model C).map objectCell).app (op ⦋0⦌)
      (curveCell (RotationSphere.forgetColour ≫ strictHom u)
        (((plainColour y).app _).app (op ⦋0⦌) CobordismLow.DimensionOne.openPoint)) =
      ((strictHom u).app (objectIndex 2)).app (op ⦋0⦌)
        ((RotationSphere.continuousCurves.app (objectIndex 2)).app (op ⦋0⦌)
          (PBordFrGamma.point 1)) := by
    rw [CobordismLow.Slices.curveCell, ← NatTrans.comp_app_apply,
      ← (RotationSphere.forgetColour ≫ strictHom u).naturality, NatTrans.comp_app_apply]
    refine congrArg (((strictHom u).app (objectIndex 2)).app (op ⦋0⦌)) ?_
    refine Eq.trans (congrArg ((RotationSphere.forgetColour.app (objectIndex 2)).app (op ⦋0⦌)) ?_)
      (forgetColour_plainColour y)
    refine Eq.trans ?_ (CobordismLow.Slices.plainColour_openPoint y)
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (((fieldBord
        (CobordismLow.Slices.colouredFrameType Directions)).map_comp _ _).symm.trans
          ((congrArg _ hid).trans (CategoryTheory.Functor.map_id _ _))) (op ⦋0⦌)) _)
  rw [e, counit_app_coherentNatIso (f := strictHom u) (ofHom_strictHom u).symm,
    ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, constantColour_evalBase]
  exact congrArg (fun t => t.app (op ⦋0⦌) u)
    (coherentNat.precomp_evalAt RotationSphere.continuousCurves (objectIndex 2)
      (PBordFrGamma.point 1)).symm

/-- **The value of a strict theory at the point in the model** is every object of the model with
the same value in the target. -/
theorem π₀_mk_curveCell_strictHom (y : Directions)
    {x : Bridge.levelPoint (labelCells (model C) 1) 0}
    (hx : SSet.π₀.mk ((evalBase C).app (op ⦋0⦌) ((constantColour C).app (op ⦋0⦌)
        ((RotationSphere.smoothTheory C).app (op ⦋0⦌) u))) =
      SSet.π₀.mk ((Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) (objectIndex 2)).app
        (op ⦋0⦌) (((model C).map objectCell).app (op ⦋0⦌) x))) :
    SSet.π₀.mk (curveCell (RotationSphere.forgetColour ≫ strictHom u)
        (((plainColour y).app _).app (op ⦋0⦌) CobordismLow.DimensionOne.openPoint)) =
      SSet.π₀.mk x := by
  have := isIso_objectCell
  refine (Canon.IsWeakEquivalence.of_isIso ((model C).map objectCell)).bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine (CobordismLow.DimensionOne.isWeakEquivalence_counit
    (Functor.uncurry.obj C) (objectIndex 2)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, counit_curveCell_strictHom u y]
  exact hx

/-- **At the truncation of an object the value at the point is the mark of the object.** -/
theorem π₀_mk_curveCell_strictHom_objMark {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌)
    {d : (D.obj (1 : ℕ)).Obj}
    (hu : SSet.π₀.mk ((evalBase _).app (op ⦋0⦌) ((constantColour _).app (op ⦋0⦌)
        ((RotationSphere.smoothTheory _).app (op ⦋0⦌) u))) =
      SSet.π₀.mk (((D.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d))
    (y : Directions) :
    SSet.π₀.mk (curveCell (RotationSphere.forgetColour ≫ strictHom u)
        (((plainColour y).app _).app (op ⦋0⦌) CobordismLow.DimensionOne.openPoint)) =
      SSet.π₀.mk (Bridge.mapPoint (SeparablePart.toModelCells D)
        (Dualizable.objMark (D.obj (1 : ℕ)) d)) :=
  π₀_mk_curveCell_strictHom u y
    (hu.trans (congrArg SSet.π₀.mk (counit_objectCell_toModelCells D d)).symm)

end FusionFieldTheory.TwoDim
