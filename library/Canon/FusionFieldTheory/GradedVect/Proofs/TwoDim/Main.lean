/-
From caps over a constant colour to rotation fixed points among two-dimensional theories.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.Fillers
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.Target
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Circle

/-!
# The two-dimensional step

Let `D` be a union of components of a target in three directions whose objects form a 3-truncated
space, and let the truncation of `D` in two directions have duals. A cap over a constant colour
whose translate along the loop of one turn is null, after some weak equivalence out of the fibre
over that colour, underlies a homotopy fixed point of the rotations on the fibre. Homotopy fixed
points of the fibre give homotopy fixed points among the framed theories of the plane, with the
same value at the point.

* `FusionFieldTheory.TwoDim.exists_constantFibreFixedPoint_of_rotationLoop`: the fixed cap.
* `FusionFieldTheory.TwoDim.fixedTheories`: the fixed theories under fixed caps.
* `FusionFieldTheory.TwoDim.evalPoint_fixedTheories`: their value at the point.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismGeneral.Assembly (framesPoint)
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}

/-- **The two-dimensional step.** In the truncation of a union of components of a target with
3-truncated objects, a cap over a constant colour whose translate along the loop of one turn is
null after some weak equivalence out of the fibre underlies a homotopy fixed point of the
rotations on the fibre. -/
theorem exists_constantFibreFixedPoint_of_rotationLoop
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hA : IsTruncatedSpace 3 (A.obj (1 : ℕ)).core)
    (hC : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1))
    (hD : HasDuals (D ⋙ NUpleSimplicialSpace.truncation 2 1))
    (z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (w : (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) z) _⦋0⦌)
    {K : SSet.{0}} [SSet.KanComplex K]
    (Φ : constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) z ⟶ K)
    (hΦ : HigherCat.IsWeakEquivalence Φ)
    (hθ : letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1) z
      ∃ s : K _⦋2⦌, K.δ 0 s = K.σ 0 (Φ.app _ w) ∧
        K.δ 1 s = Φ.app _ (smulApp planeRotations _ rotationLoop
          ((constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) z).σ 0 w)) ∧
        K.δ 2 s = K.σ 0 (Φ.app _ w)) :
    letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1) z
    ∃ h : (homotopyFixedPoints planeRotations
        (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) z)) _⦋0⦌,
      (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h = w := by
  let C := D ⋙ NUpleSimplicialSpace.truncation 2 1
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := HigherCat.Bridge.kanComplex_coherentNat
    (CobordismLow.Opens.fieldBord (frameType 2 2)) hK
  have := HigherCat.Bridge.kanComplex_coherentNat curveSource hK
  let _ := planeTheoryModObj C
  let _ := curveTheoryModObj C
  have := isModHom_restrictCurves C
  exact exists_fixedPoint_fixedVertexFibre_of_rotationLoop (restrictCurves C) _
    (smulApp_constantColour_vertex C z) w
    (fun n hn F _ ↦ exists_filler_constantFibre hC hD (exists_filler_objectIndex hι hA) z n hn F)
    Φ hΦ hθ

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
  (z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
    (Functor.uncurry.obj C)) _⦋0⦌)

/-- The framed theory under a vertex of the fibre over a constant colour. -/
def fibreTheory : constantFibre C z ⟶ (symmMonoidalFun (PBordFrGamma 2 2) C).core :=
  hoPullback.fst (restrictCurves C) (SSet.const _) ≫ fromFieldModel C

/-- Taking the framed theory under a vertex of the fibre commutes with the rotations. -/
theorem isModHom_fibreTheory :
    letI := constantFibreModObj C z
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    IsModHom planeRotations (fibreTheory C z) := by
  let _ := planeTheoryModObj C
  let _ := curveTheoryModObj C
  let _ := constantFibreModObj C z
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  have := isModHom_restrictCurves C
  have := isModHom_fixedVertexFibre_fst (restrictCurves C) _ (smulApp_constantColour_vertex C z)
  have := isModHom_fromFieldModel_plane C
  exact inferInstanceAs (IsModHom planeRotations (_ ≫ fromFieldModel C))

/-- **The fixed theories under fixed caps.** -/
def fixedTheories :
    letI := constantFibreModObj C z
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    homotopyFixedPoints planeRotations (constantFibre C z) ⟶
      homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2) C).core :=
  letI := constantFibreModObj C z
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  homotopyFixedPoints.map
    ⟨_, (ofNatTrans_mem_equivariantHom_iff planeRotations _ _ (fibreTheory C z) _).2
      (isModHom_fibreTheory C z)⟩

/-- **The value of a fixed theory** at the point is that of its cap. -/
theorem evalPoint_fixedTheories
    (h : letI := constantFibreModObj C z
      (homotopyFixedPoints planeRotations (constantFibre C z)) _⦋0⦌) :
    letI := constantFibreModObj C z
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    (PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) ((fixedTheories C z).app (op ⦋0⦌) h)) =
      (coherentNat.evalAt (G := Functor.uncurry.obj C) (CobordismLow.objectIndex 2)
        (framesPoint 2)).app (op ⦋0⦌)
          ((hoPullback.fst (restrictCurves C) (SSet.const _)).app (op ⦋0⦌)
            ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) := by
  let _ := constantFibreModObj C z
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  refine (congrArg ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌))
    (homotopyFixedPoints.forget_map_app _ (op ⦋0⦌) h)).trans ?_
  rw [← fromFieldModel_evalPoint C]
  rfl

end FusionFieldTheory.TwoDim
