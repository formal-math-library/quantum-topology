import Canon.CobordismProgram.CalabiYau.Statements
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.Assembly
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DualizableTheories
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FramedOrbits
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundCutExists
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundCutLifts
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsFillers
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsUntilted

/-!
# Proof of the noncompact cobordism hypothesis

Over a reduction of the frames to the rotations, the noncompact surfaces read backwards are
compared with orbits of minima, where theories are the theories with a universal cap; evaluating
them on the caps gives the Calabi–Yau objects.

## Main results

* `CobordismProgram.noncompact_cobordism_hypothesis_proved`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Bundle
open Canon Canon.Bordism HigherCat HigherBord CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.Slices (directionSimplices)

noncomputable section

namespace CobordismProgram

open Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells rotFrameModObj isModHom_noCriticalToMinimum
  isModHom_capBoundaryCells isModHom_minimumCapCells framedModObj isModHom_id_framedSpace
  isModHom_framedFst isModHom_framedSnd

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver in
/-- Proof of `CobordismProgram.noncompact_cobordism_hypothesis`.

Route: the source obtains the theorem as a by-product of its induction over the index of handles:
minima are attached freely, saddles and cancellations are attached to them so that a theory
extends exactly when it is nondegenerate on the minimum, and the stage so reached is the
noncompact part.  Here that stage is the labelled surfaces with minima, saddles and births of
indices zero and one.  Their generation from the minima is
`Sites.isPairAttached_birthZeroOneOld`, and with the extension of adjunctions
`Local.extendsOver_pairLong` it gives `Noncompact.exists_isWeakEquivalence_minimumTheories`:
theories on this stage are theories on minima with a universal cap.  It is compared with the
surfaces all whose points rise by `Noncompact.isLocal_birthSub_risingSub` and these with those
meeting their upper cuts, maxima being removed, by `Noncompact.isLocal_homOfLE_risingSub_upperSub`,
whence `Oriented.liftsTo_precomp_minimum_model`; with structure the latter are the noncompact part
read backwards in the last time (`Oriented.isWeakEquivalence_strNcToUpper_app`).  Passing to
classes of frames, the labels forgotten and the frames reduced to the rotations, is
`Oriented.liftsTo_precomp_rotMinimumToClasses`.  That the minima are attached freely to
one-dimensional bordisms by the cap, so that a theory is one in dimension one with values on the
rotated discs, is `Oriented.isWeakEquivalence_evalFamily_orbitCapDiscs`.  That the universal cap
is the condition on the counit is `Oriented.isCounitCut_evalFamily_iff_universalTheories`.
Departures: the handle stage is compared with the noncompact part by the two deformations above
and a comparison forgetting labels, not by the connectivity and contractibility theorems on spaces
of framed functions; round discs are deformed onto those without tilt
(`Oriented.isWeakEquivalence_homOfLE_untiltedDiscs`) and these are compared with the orbits of
points with frames (`Oriented.isWeakEquivalence_untiltedOrbits`).  That a dualizable object
determines its oriented one-dimensional theory, which the source takes from the one-dimensional
cobordism hypothesis, is `Oriented.exists_equivalence_dualizableTheories`. -/
theorem noncompact_cobordism_hypothesis_proved {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)
    (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E) C).core ⟶
        (calabiYauSpace E C hC : SSet.{0}),
      φ ≫ (calabiYauSpace E C hC).ι =
          evalDiscs E C hC ∧
        HigherCat.IsWeakEquivalence φ ∧
      ∀ (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)),
        ∃ ψ : (symmMonoidalFun
            (PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E ⋙ NUpleSimplicialSpace.truncation 1 1)
            (C ⋙ NUpleSimplicialSpace.truncation 1 1)).core ⟶
            (CobordismLow.dualizableCore (isSymmetricMonoidalComplete_truncationOne hC) :
              SSet.{0}),
          ψ ≫ (CobordismLow.dualizableCore (isSymmetricMonoidalComplete_truncationOne hC)).ι =
              oneDimensional.evalPoint E C x b ∧
            HigherCat.IsWeakEquivalence ψ := by
  obtain ⟨Q, _, _, pr, φ₀, hpr, hQ, hφ₀, hproj, hequiv⟩ := hE.2 two_ne_zero
  have := hpr.continuousSMul
  let φ : C(Q, OrthonormalFrameB 2 E) := ⟨φ₀, hφ₀⟩
  obtain ⟨q⟩ := hQ.1
  let q₀ : (extComplex Q) _⦋0⦌ := ContinuousMap.const _ q
  let s : directionSimplices _⦋0⦌ := ContinuousMap.const _ Slices.straight
  have : Nonempty X := ⟨pr q⟩
  have := kanComplex_orbitSSet_framedSpace hpr
  obtain ⟨F, hF, hFw⟩ := exists_equivalence_of_cutLifts (P := framedSpace Q) φ hequiv
    (snd (extComplex Q) (frameParams 2)) (forgetFrameMinimum Q) hC s hpr hproj hQ.1 hQ.2 q₀
    (smulApp_framedSpace_injective hpr) (isWeakEquivalence_forgetFrameMinimum_app hpr)
    (isWeakEquivalence_homOfLE_untiltedDiscs E)
    (a := untiltedOrbits φ hequiv hpr hproj)
    (isWeakEquivalence_untiltedOrbits (φ := φ) hequiv hpr hproj)
    (untiltedOrbits_movedCaps φ hequiv hpr hproj)
    (exists_roundCut_lift (φ := φ) hequiv hpr hproj hC s hQ.1 hQ.2 q₀)
    (exists_isRoundCut E)
  exact ⟨F, hF, hFw, fun x b ↦ exists_equivalence_dualizableTheories hE hC x b⟩

end CobordismProgram

end
