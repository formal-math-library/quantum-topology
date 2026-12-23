/-
Fillers from oriented theories with the class of a fixed theory.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.RotationStep

/-!
# The filler of the rotation step

Every fixed point over a cap comes from an oriented theory whose constant fixed point lies in the
component of its fixed theory. So the filler of the rotation step only needs a fixed point of the
rotations of space over the boundary of such oriented theories.

* `FusionFieldTheory.exists_filler_of_orientedTheories`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (Opens.fieldBord)
open FusionFieldTheory.TwoDim (constantFibre constantFibreModObj planeRotations fixedTheories
  fromFieldModel)

noncomputable section

namespace FusionFieldTheory

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}

/-- **The filler**: if every oriented theory with the constant fixed point in the component of the
fixed theory of a fixed point over the cap `w` has a fixed point of the rotations of space over
its boundary, every such fixed point has an oriented theory in the component of its theory with
such a fixed point. -/
theorem exists_filler_of_orientedTheories (hD : IsSymmetricMonoidalComplete D)
    (z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (w : (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) z) _⦋0⦌)
    (hstrong :
      letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1) z
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      ∀ (h : (homotopyFixedPoints planeRotations
            (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) z)) _⦋0⦌),
        (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h = w →
        ∀ (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
            (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
          (b : (homotopyFixedPoints planeRotations
            (symmMonoidalFun (PBordFrGamma 2 2)
              (D ⋙ NUpleSimplicialSpace.truncation 2 1)).core) _⦋0⦌),
          b.1 = Functor.HomObj.ofNatTrans (SSet.const ((fromFieldModel _).app (op ⦋0⦌)
              ((coherentNat.precomp (Extension.frameAt (n := 2)
                (QuotientGroup.mk 1 : Extension.Signs 2)) _).app (op ⦋0⦌) W))) →
          SSet.π₀.mk b = SSet.π₀.mk
            ((fixedTheories (D ⋙ NUpleSimplicialSpace.truncation 2 1) z).app (op ⦋0⦌) h) →
          ∃ h₃ : (homotopyFixedPoints
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
              (symmMonoidalFun (PBordFrGamma 3 3) A).core) _⦋0⦌,
            SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h₃)) =
              SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
                ((Extension.boundaryValue D).app (op ⦋0⦌) W))) :
    letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1) z
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
    ∀ h, (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h = w →
      ∃ W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
          (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌,
        SSet.π₀.mk ((positiveTheory (D := D)).app (op ⦋0⦌) W) =
            SSet.π₀.mk ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌)
              ((fixedTheories (D ⋙ NUpleSimplicialSpace.truncation 2 1) z).app (op ⦋0⦌) h)) ∧
          ∃ h₃ : (homotopyFixedPoints
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
              (symmMonoidalFun (PBordFrGamma 3 3) A).core) _⦋0⦌,
            SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h₃)) =
              SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
                ((Extension.boundaryValue D).app (op ⦋0⦌) W)) := by
  intro h hh
  obtain ⟨W, b, hb, hclass, hfirst⟩ := Extension.exists_orientedFieldTheory _
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD)
    ((fixedTheories (D ⋙ NUpleSimplicialSpace.truncation 2 1) z).app (op ⦋0⦌) h)
  exact ⟨W, hfirst, hstrong h hh W b hb hclass⟩

end FusionFieldTheory
