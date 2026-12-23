/-
Fixed points of the rotations of space over the fixed theories of a cap.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RightGlue
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.PositiveRegular

/-!
# The strong step

An oriented theory whose constant fixed point has the class of the fixed theory of a fixed point
over a cap `v` of `u` can be moved to one which cuts to `u` exactly, is the point of `u` on the
bordisms without points and whose positive half lies in the component of `v`. If for every such
theory the upper short edge of the boundary carries the only counit over the triangles on which
the lower one carries a unit, then in a part of a presentation there is a fixed point of the
rotations of space over the boundary.

* `FusionFieldTheory.exists_spatialFixedPoint_of_sides`: **the strong step.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
  TensorCat
open HigherCat.Bridge CobordismGeneral.Values CobordismLow.DimensionTwo.DualPart
open CobordismLow (Opens.fieldBord)
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open scoped Bicategory
open FusionFieldTheory.TwoDim (constantFibre constantFibreModObj planeRotations fixedTheories
  fromFieldModel positiveVertices)
open FusionFieldTheory.RotationSphere (fieldsFibre fibreComparison smoothTheory)

noncomputable section

namespace FusionFieldTheory

/-- **The strong step.** Let `D` have duals and include componentwise in a presentation. If, for
every oriented theory which cuts to `u`, is the point of `u` on empty curves on all bordisms
without points and has positive half in the component of the cap `v`, and
every triangle on which the lower short edge of its boundary carries a unit, the counits over the
triangle of right adjoints of that edge are joined to the upper edge, then every oriented
theory with the class of the fixed theory of a fixed point over `v` has a fixed point of the
rotations of space over its boundary. -/
theorem exists_spatialFixedPoint_of_sides {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
    (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    (u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    {p : (Canon.mapSpace TwoDim.pointDiagram
      (model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    (hp : (Canon.mapSpace.precomp TwoDim.emptyCurves.ι (model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) =
      (Canon.mapSpace.precomp (toPoint TwoDim.emptyCurves.toDiagram) (model _)).app
        (op ⦋0⦌) p)
    (v : (fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u) _⦋0⦌)
    (hsides : ∀ (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
          (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
        (v' : (fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u) _⦋0⦌),
      (Canon.mapSpace.precomp Extension.levelInclusion (model _)).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
        (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast Extension.orientedSlice)
          (model _)).app (op ⦋0⦌) ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) →
      (Canon.mapSpace.precomp TwoDim.orientedEmpty.ι (model _)).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
        (Canon.mapSpace.precomp (toPoint TwoDim.orientedEmpty.toDiagram) (model _)).app
          (op ⦋0⦌) p →
      (fibreInclusion (RotationSphere.restrictFields _)
          (RotationSphere.forgetColourTheory _) u).app (op ⦋0⦌) v' =
        (positiveVertices _).app (op ⦋0⦌) W →
      SSet.π₀.mk v' = SSet.π₀.mk v →
      ∀ z : levelPoint (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ lastThree 0 ⋙
          model D)) 2,
      IsUnitSquare (edgeRows (Extension.isSymmetricMonoidalComplete_plane_model hD))
        (edgeColumns (Extension.isSymmetricMonoidalComplete_plane_model hD))
        (planeEdge (Extension.lowerEdge (Extension.boundarySlices W))) z →
      ∀ (e : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ model D)) 1)
        (hey : startOf e = endOf (Extension.lowerEdge (Extension.boundarySlices W)))
        (hex : endOf e = startOf (Extension.lowerEdge (Extension.boundarySlices W))),
      IsCounitSquare (edgeRows (Extension.isSymmetricMonoidalComplete_plane_model hD))
        (edgeColumns (Extension.isSymmetricMonoidalComplete_plane_model hD)) (planeEdge e) z →
      Nonempty (valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
          (Extension.lowerEdge (Extension.boundarySlices W)) rfl rfl ⊣
        valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD)) e hey hex) →
      ∃ R : (Δ[1] : SSet.{0}) ⟶ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙
          lastThree 0 ⋙ model D) _⦋1⦌) _⦋1⦌,
        intervalVertex 0 ≫ R = SSet.const (planeEdge e) ∧
        intervalVertex 1 ≫ R =
          SSet.const (planeEdge (Extension.upperEdge (Extension.boundarySlices W))) ∧
        R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ lastThree 0 ⋙
            model D) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
          SSet.const (((lastThree 0 ⋙ model D).map (eqToHom planePointIndex)).app
            (op ⦋0⦌) (endOf (Extension.lowerEdge (Extension.boundarySlices W)))) ∧
        R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ lastThree 0 ⋙
            model D) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
          SSet.const (((lastThree 0 ⋙ model D).map (eqToHom planePointIndex)).app
            (op ⦋0⦌) (startOf (Extension.lowerEdge (Extension.boundarySlices W))))) :
    letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
      ((smoothTheory _).app (op ⦋0⦌) u)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
      (Matrix.rotationGroup.inclusion 3)
    ∀ (h : (homotopyFixedPoints planeRotations
        (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1)
          ((smoothTheory _).app (op ⦋0⦌) u))) _⦋0⦌),
      (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h =
        (fibreComparison _ u).app (op ⦋0⦌) v →
      ∀ (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
          (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
        (b : (homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2)
          (D ⋙ NUpleSimplicialSpace.truncation 2 1)).core) _⦋0⦌),
        b.1 = Functor.HomObj.ofNatTrans (SSet.const ((fromFieldModel _).app (op ⦋0⦌)
          ((coherentNat.precomp (Extension.frameAt (n := 2)
            (QuotientGroup.mk 1 : Extension.Signs 2)) _).app (op ⦋0⦌) W))) →
        SSet.π₀.mk b = SSet.π₀.mk
          ((fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u)).app (op ⦋0⦌) h) →
        ∃ h₃ : (homotopyFixedPoints
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
            (symmMonoidalFun (PBordFrGamma 3 3) A).core) _⦋0⦌,
          SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
              ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h₃)) =
            SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
              ((Extension.boundaryValue D).app (op ⦋0⦌) W)) := by
  intro h hh W b hb hclass
  obtain ⟨W', v', hW, hcut, hempty, hvertex, hv⟩ := TwoDim.exists_positiveLift_empty
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD)
    (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd) u hp v W h hh b hb hclass
  obtain ⟨h₃, hh₃⟩ := Extension.exists_spatialFixedPoint_of_counit P hι hD hd W'
    (Extension.endOf_upperEdge_eq W' hempty) (hsides W' v' hcut hempty hvertex hv)
  refine ⟨h₃, hh₃.trans ?_⟩
  have e := congrArg (SSet.mapπ₀ (Extension.boundaryValue D ≫
    (ι.app (1 : ℕ)).app (op (zeroIndex 3)))) hW
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e

end FusionFieldTheory
