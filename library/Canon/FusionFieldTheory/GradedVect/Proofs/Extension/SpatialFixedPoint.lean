/-
Fixed points of the rotations of space from oriented theories of surfaces with a cap.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.BoundaryValue
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CapCriterion
import Canon.FusionFieldTheory.Proofs.Extension.CoherentLift

/-!
# The fixed point of space over a surface theory

An oriented theory of surfaces in a union of components `D` with duals of a target `A` gives a
homotopy fixed point of the rotations of space among the framed theories in `A`, with its value at
the point, as soon as every universal cap over the lower half of its boundary has the right side
of the boundary up to a path that is constant at the ends.

* `FusionFieldTheory.Extension.exists_spatialFixedPoint_of_rightSide`: the statement.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.model Local.part)
open CobordismLow.Local (pairCorner boundary)
open CobordismGeneral.Generation (cubeCorner)
open CobordismGeneral.Values (presentedCaps cubeAll)
open CobordismGeneral.Slices (forgetLast slicedType)
open Canon (mapSpace)
open CobordismGeneral.Values (shearedSides sideRestriction)

noncomputable section

namespace FusionFieldTheory.Extension

/-- **The fixed point of space over a surface theory.** -/
theorem exists_spatialFixedPoint_of_rightSide
    {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
    (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    (hA : IsTruncatedSpace 3 (A.obj (1 : ℕ)).core)
    (W : (coherentNat (CobordismLow.Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (hright : ∀ b : (mapSpace (Local.part (cubeCorner 1)).toDiagram (Local.model D)) _⦋0⦌,
      SSet.π₀.mk b ∈ presentedCaps (B := (Local.part (cubeCorner 1)).toDiagram) hD
        (cubeAll pairCorner 1) →
      (mapSpace.precomp (sidesLeft 0 ≫ sidesCap 0) (Local.model D)).app (op ⦋0⦌) b =
        (mapSpace.precomp (sidesLeft 0 ≫ shearedSides 0) (Local.model D)).app (op ⦋0⦌)
          ((Bridge.coherentNatIso sliceSource (Functor.uncurry.obj D)).hom.app (op ⦋0⦌)
            ((orientedBoundary D).app (op ⦋0⦌) W)) →
      ∃ e : SSet.Edge ((mapSpace.precomp (rightCap 0) (Local.model D)).app (op ⦋0⦌) b)
          ((mapSpace.precomp (rightSliced 0) (Local.model D)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso sliceSource (Functor.uncurry.obj D)).hom.app (op ⦋0⦌)
              ((orientedBoundary D).app (op ⦋0⦌) W))),
        (sideRestriction D (Local.part (boundary 1
            (CobordismGeneral.Generation.cubeIndex (0 + 2)))).ι).app (op ⦋1⦌) e.edge =
          (mapSpace (forgetLast (0 + 2) ⋙ (Local.part (boundary 1
            (CobordismGeneral.Generation.cubeIndex (0 + 2)))).toDiagram) (Local.model D)).σ 0
              ((sideRestriction D (Local.part (boundary 1
                (CobordismGeneral.Generation.cubeIndex (0 + 2)))).ι).app (op ⦋0⦌)
                  ((mapSpace.precomp (rightCap 0) (Local.model D)).app (op ⦋0⦌) b))) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
    ∃ h : (homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (symmMonoidalFun (PBordFrGamma 3 3) A).core) _⦋0⦌,
      SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) =
        SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
          ((boundaryValue D).app (op ⦋0⦌) W)) := by
  obtain ⟨y, hy⟩ := exists_coherentLift sliceInclusion ((orientedBoundary D).app (op ⦋0⦌) W)
    (exists_theory_of_rightSide (j := 0) hD hd _ hright)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
  obtain ⟨h, hh⟩ := exists_fixedPoint_target_of_orientedBoundary hι hD hd hA W y hy
  refine ⟨h, hh.trans ?_⟩
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact congrArg (SSet.mapπ₀ ((ι.app (1 : ℕ)).app (op (zeroIndex 3))))
    (π₀_mk_evalAt_eq_of_boundary D W y hy)

end FusionFieldTheory.Extension
