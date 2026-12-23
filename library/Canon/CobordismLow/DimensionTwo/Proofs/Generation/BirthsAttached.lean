import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.BendMiddle
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.BirthsLocal

/-!
# The two steps of births attach cancelling pairs

The configurations of the standard profiles, with the long boxes moving through one birth, make
steps of pairs from the class before the Morse step to the class of the births, as soon as their
upper left boxes attach the Morse step and the comparison of the cylinder of long boxes is a weak
equivalence at each index.

## Main definitions

* `CobordismLow.Sites.upperLeftRegion`, `longRegion`: the two boxes in the configuration.

## Main results

* `CobordismLow.Sites.PairData.start_bendCylinder`: the moving boxes start at the long boxes.
* `CobordismLow.Sites.PairData.isPairAttached`: a step of pairs from the standard configurations.
* `CobordismLow.Sites.PairData.bendCylinder_mem_birthStepSub`, `bendCylinder_mem_secondStepSub`.
* `CobordismLow.Sites.isPairAttached_birthZeroOneOld`, `isPairAttached_birthOneTwoOld`: the two
  steps of the filtration by pairs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (Sub unitIndex pairIndex boundary part corep pairRegion pairOld pairCell
  pairLong)
open CobordismLow.Local.DiagonalCylinder (start finish)

noncomputable section

namespace CobordismLow.Sites

/-- The upper left box lies in the configuration. -/
theorem upperLeft_mem {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Local.Index.mk 1 unitIndex)).obj d).obj l) :
    (part pairRegion).Mem ((Local.upperLeftBox.app d).app l z) := by
  obtain ⟨-, c, -, hc, -⟩ := Local.exists_isPushout_pairCell
  rw [← hc]
  exact Local.part_mono Local.pairCell_le _ ((c.app d).app l z).2

/-- The long box lies in the configuration. -/
theorem long_mem {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Local.Index.mk 1 unitIndex)).obj d).obj l) :
    (part pairRegion).Mem ((Local.longBox.app d).app l z) := by
  obtain ⟨-, c, -, hc, -⟩ := Local.exists_isPushout_pairLong
  rw [← hc]
  exact Local.part_mono Local.pairLong_le _ ((c.app d).app l z).2

/-- The upper left box as a map into the configuration. -/
def upperLeftRegion : corep (Local.Index.mk 1 unitIndex) ⟶ (part pairRegion).toDiagram :=
  Sub.lift Local.upperLeftBox _ upperLeft_mem

/-- The long box as a map into the configuration. -/
def longRegion : corep (Local.Index.mk 1 unitIndex) ⟶ (part pairRegion).toDiagram :=
  Sub.lift Local.longBox _ long_mem

namespace PairData

variable {P : Type} [TopologicalSpace P] [T2Space P] {ε : ℝ} (A : PairData P ε) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P)

/-- A long box of the configuration is a family of the standard profile. -/
theorem long_pairMap_app {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (y : ((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l) :
    (((Functor.whiskerRight longRegion (tensorRight S) ≫ A.pairMap Rd).app d).app l y :
      StructuredFamily (fieldStructure labelType) _ _ _) =
      (A.isFoldModel_pair ((Local.longBox.app d).app l y.1) (long_mem y.1)).labelled
        A.labelAt.continuous.continuousOn (Rd.read y.2) (a := l.unop) :=
  rfl

/-- **The moving boxes start at the long boxes of the configuration.** -/
theorem start_bendCylinder :
    start _ ≫ A.bendCylinder Rd =
      Functor.whiskerRight longRegion (tensorRight S) ≫ A.pairMap Rd := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  refine (bendCylinder_app A Rd (((start (corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S)).app
    d).app l y)).trans (Eq.trans ?_ (long_pairMap_app A Rd y).symm)
  refine IsFoldModel.labelled_congr _ _ _ _ _ _ (colour_faceHom_comp Local.longVertices y.1).symm
    rfl (fun x s ↦ ?_) fun u s _ ↦ ⟨rfl, rfl⟩
  change pairProfile 0 x = pairProfile (edgeParam _ s) x
  rw [show (edgeParam (((start (corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S)).app d).app l
    y).2 s : ℝ) = 0 from edgeParam_ι₀ y s]

variable {Q₀ Q₁ : CriticalData → Prop} (h₀₁ : ∀ J, Q₀ J → Q₁ J)
  {W : Sub (Opens.fieldBord labelType)}
  (hUW : criticalSub Q₁ ≤ W)
  (hmem : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : (((part pairRegion).toDiagram ⋙ tensorRight S).obj d).obj l),
      (criticalSub Q₁).Mem (((A.pairMap Rd).app d).app l z))
  (hold : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : (((part pairOld).toDiagram ⋙ tensorRight S).obj d).obj l),
      (criticalSub Q₀).Mem (((Functor.whiskerRight (Sub.homOfLE
        (Local.part_mono (Local.pairOld_le.trans Local.pairCell_le))) (tensorRight S) ≫
          A.pairMap Rd).app d).app l z))
  (hW : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      W.Mem (((A.bendCylinder Rd).app d).app l z))
  (hbd : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      (part (boundary 1 unitIndex)).Mem z.1.1 →
        (criticalSub Q₀).Mem (((A.bendCylinder Rd).app d).app l z))
  (hfinish : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (t : ((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
      (criticalSub Q₀).Mem (((finish _ ≫ A.bendCylinder Rd).app d).app l t))
  (hattach : ∃ (Z : Local.Diagram 2)
      (w₀ : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight S ⟶ (criticalSub Q₀).toDiagram)
      (a : (criticalSub Q₀).toDiagram ⟶ Z)
      (c : corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ Z)
      (e : Z ⟶ (criticalSub Q₁).toDiagram),
    IsPushout w₀ (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S)) a c ∧
      Local.IsLocal e ∧ a ≫ e = Sub.homOfLE (criticalSub_mono h₀₁) ∧
        c ≫ e ≫ (criticalSub Q₁).ι =
          Functor.whiskerRight upperLeftRegion (tensorRight S) ≫ A.pairMap Rd)
  (hcomp : ∀ d, Canon.IsWeakEquivalence
    ((Sub.attachComparison (A.bendCylinder Rd) hUW hW).app d))

include hmem hbd hfinish hattach hcomp in
/-- **A step of pairs from the standard configurations.** -/
theorem isPairAttached (hQ₁ : IsKernelDetermined Q₁)
    (hbirth : ∀ M a J, IsFoldData ε 0 3 M a J → ¬ Q₁ J) :
    Local.IsPairAttached
      (Sub.lift (Functor.whiskerRight (Sub.homOfLE
        (Local.part_mono (Local.pairOld_le.trans Local.pairCell_le))) (tensorRight S) ≫
          A.pairMap Rd) (criticalSub Q₀) hold)
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono Local.pairOld_le_long)) (tensorRight S))
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono Local.pairLong_le)) (tensorRight S))
      (Sub.homOfLE ((criticalSub_mono h₀₁).trans hUW)) := by
  obtain ⟨-, cb, -, hcb, -⟩ := Local.exists_isPushout_pairCell
  obtain ⟨-, cl, -, hcl, -⟩ := Local.exists_isPushout_pairLong
  have eb : cb ≫ Sub.homOfLE (Local.part_mono Local.pairCell_le) = upperLeftRegion :=
    (cancel_mono (part pairRegion).ι).1 (((Category.assoc _ _ _).trans
      (congrArg (cb ≫ ·) (Sub.homOfLE_ι _))).trans (hcb.trans (Sub.lift_ι _ _ _).symm))
  have el : cl ≫ Sub.homOfLE (Local.part_mono Local.pairLong_le) = longRegion :=
    (cancel_mono (part pairRegion).ι).1 (((Category.assoc _ _ _).trans
      (congrArg (cl ≫ ·) (Sub.homOfLE_ι _))).trans (hcl.trans (Sub.lift_ι _ _ _).symm))
  refine Local.IsPairAttached.of_cylinder (criticalSub_mono h₀₁) hUW
    (Sub.lift (A.pairMap Rd) (criticalSub Q₁) hmem) rfl hcb
    (Functor.whiskerRight upperLeftRegion (tensorRight S) ≫ A.pairMap Rd) ?_ hattach hcl
    (A.bendCylinder Rd) ?_ hW hbd hfinish (mem_cylinderEnds_of_mem hQ₁ hbirth) hcomp
  · rw [← eb, Functor.whiskerRight_comp, Category.assoc, Sub.lift_ι]
  · rw [start_bendCylinder, ← el, Functor.whiskerRight_comp, Category.assoc, Sub.lift_ι]

end PairData

open DimensionTwo.Generation (minimumSub saddleSub birthSub maximumSub minimumSub_le saddleSub_le
  birthSub_le maximumSub_le noCriticalSub_le)
open CobordismLow.Slices (Directions directionSimplices)

namespace PairData

variable {P : Type} [TopologicalSpace P] [T2Space P] {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P)

/-- The long boxes of sign one make one allowed part of the births of indices zero and one. -/
theorem bendCylinder_mem_birthStepSub (A : PairData P 1) {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l) :
    birthStepSub.Mem (((A.bendCylinder Rd).app d).app l z) :=
  A.bendCylinder_mem_singleSub Rd isPartProperty_birthStep
    isOpenCondition_birthStep.isKernelDetermined (fun _ _ _ _ _ hA hκ hJ ↦ hJ.birthStep hA hκ) z

/-- The long boxes of sign minus one make one allowed part of the last step. -/
theorem bendCylinder_mem_secondStepSub (A : PairData P (-1)) {d : Local.Index 2}
    {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l) :
    secondStepSub.Mem (((A.bendCylinder Rd).app d).app l z) :=
  A.bendCylinder_mem_singleSub Rd isPartProperty_secondStep
    isOpenCondition_secondStep.isKernelDetermined (fun _ _ _ _ _ hA hκ hJ ↦ hJ.secondStep hA hκ) z

end PairData

/-- **The births of indices zero and one attach pairs to the minima**, once the upper left boxes
attach the saddles and the moving long boxes make the step of the births. -/
theorem isPairAttached_birthZeroOneOld
    (hattach : ∃ (Z : Local.Diagram 2)
        (w₀ : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight directionSimplices ⟶
          minimumSub.toDiagram)
        (a : minimumSub.toDiagram ⟶ Z)
        (c : corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight directionSimplices ⟶ Z)
        (e : Z ⟶ saddleSub.toDiagram),
      IsPushout w₀
          (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight directionSimplices))
          a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE minimumSub_le ∧
          c ≫ e ≫ saddleSub.ι = Functor.whiskerRight upperLeftRegion
            (tensorRight directionSimplices) ≫ rotatedFrames.pairMap (stdReading Directions))
    (hcomp : ∀ d, Canon.IsWeakEquivalence
      ((Sub.attachComparison (rotatedFrames.bendCylinder (stdReading Directions))
        saddleSub_le_birthStepSub
        (PairData.bendCylinder_mem_birthStepSub _ rotatedFrames)).app d)) :
    Local.IsPairAttached birthZeroOneOld
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono Local.pairOld_le_long))
        (tensorRight directionSimplices))
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono Local.pairLong_le))
        (tensorRight directionSimplices))
      (Sub.homOfLE (minimumSub_le.trans saddleSub_le)) :=
  (rotatedFrames.isPairAttached (stdReading Directions) (fun _ ↦ Or.inl) saddleSub_le_birthStepSub
    (fun z ↦ ((birthZeroOnePair.app _).app _ z).2) (fun z ↦ ((birthZeroOneOld.app _).app _ z).2)
    (PairData.bendCylinder_mem_birthStepSub _ rotatedFrames)
    (fun _ h ↦ noCriticalSub_le _ (rotatedFrames.bendBoundary_mem_noCriticalSub _ h))
    (fun t ↦ noCriticalSub_le _ (rotatedFrames.bendEnd_mem_noCriticalSub _ t)) hattach hcomp
    isOpenCondition_minimum_saddle.isKernelDetermined
    fun _ _ _ hJ ↦ hJ.not_minimum_saddle).homOfLE_trans isLocal_birthStepSub

/-- **The births of indices one and two attach pairs to the births of indices zero and one**, once
the upper left boxes attach the maxima and the moving long boxes make the last step. -/
theorem isPairAttached_birthOneTwoOld
    (hattach : ∃ (Z : Local.Diagram 2)
        (w₀ : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight signSimplices ⟶
          birthSub.toDiagram)
        (a : birthSub.toDiagram ⟶ Z)
        (c : corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight signSimplices ⟶ Z)
        (e : Z ⟶ maximumSub.toDiagram),
      IsPushout w₀
          (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight signSimplices)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE birthSub_le ∧
          c ≫ e ≫ maximumSub.ι = Functor.whiskerRight upperLeftRegion
            (tensorRight signSimplices) ≫ signFrames.pairMap (stdReading (Bool × Bool)))
    (hcomp : ∀ d, Canon.IsWeakEquivalence
      ((Sub.attachComparison (signFrames.bendCylinder (stdReading (Bool × Bool)))
        maximumSub_le_secondStepSub
        (PairData.bendCylinder_mem_secondStepSub _ signFrames)).app d)) :
    Local.IsPairAttached birthOneTwoOld
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono Local.pairOld_le_long))
        (tensorRight signSimplices))
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono Local.pairLong_le))
        (tensorRight signSimplices))
      (Sub.homOfLE (birthSub_le.trans maximumSub_le)) :=
  (signFrames.isPairAttached (stdReading (Bool × Bool)) (fun _ h ↦ h.imp_right fun h ↦
    h.imp_right Or.inl) maximumSub_le_secondStepSub
    (fun z ↦ ((birthOneTwoPair.app _).app _ z).2) (fun z ↦ ((birthOneTwoOld.app _).app _ z).2)
    (PairData.bendCylinder_mem_secondStepSub _ signFrames)
    (fun _ h ↦ criticalSub_mono (fun _ ↦ False.elim) _
      (signFrames.bendBoundary_mem_noCriticalSub _ h))
    (fun t ↦ criticalSub_mono (fun _ ↦ False.elim) _
      (signFrames.bendEnd_mem_noCriticalSub _ t)) hattach hcomp
    isOpenCondition_maximum.isKernelDetermined
    fun _ _ _ hJ ↦ hJ.not_maximumData).homOfLE_trans isLocal_secondStepSub

end CobordismLow.Sites
