import Canon.CobordismGeneral.Assembly.Proofs.BaseStep
import Canon.CobordismGeneral.Assembly.Proofs.Pairs
import Canon.CobordismGeneral.FramedFunctions.Proofs.RightInverse
import Canon.CobordismGeneral.Generation.Proofs.Cap.Cap
import Canon.CobordismGeneral.Generation.Proofs.Legs.OldLeg
import Canon.CobordismGeneral.Generation.Proofs.Legs.PairLeg
import Canon.CobordismGeneral.Generation.Proofs.Legs.Straightening
import Canon.CobordismGeneral.Generation.Proofs.Pairs.PairInstance
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseSlotEquivalence
import Canon.CobordismGeneral.Values.Proofs.Classes.PairBoxes
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeUnit
import Canon.CobordismGeneral.Values.Proofs.Instances.FirstFamily
import Canon.CobordismGeneral.Values.Proofs.Instances.Reflection
import Canon.CobordismGeneral.Values.Proofs.Instances.Steps

/-!
# The step of the induction

In `j + 3` dimensions the minima are attached by the cap and the configurations of pairs attach
the steps, the slots of Morse points being read by weak equivalences and the star families
straightening.  On these every theory with values in a target with duals has the values that make
evaluation extend: universal caps, a unit on the first standard member, which is forced, and units
on the later ones by the exchange and the reflection.  Evaluation on pairs with a universal cap
being known from the lower dimensions, evaluation at the point is then a weak equivalence and
theories are pairs with the cap of this dimension.

## Main results

* `CobordismGeneral.Assembly.isPairAttached_pairOldMap`: the configurations attach the steps.
* `CobordismGeneral.Assembly.evalPoint_and_isCornerPairsForm`: the step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord CobordismLow
open CobordismLow.Slices (regularSub)
open Canon.Bordism (fieldStructure frameType)
open CobordismGeneral.Generation (filtration monotone_filtration framingSimplices cubeOld cubeLong
  cubeOld_le_long cubeLong_le cubeCornerBoundary_le cubeCorner_le_old pairOldMap cubeCap
  cubeCapBoundary cubeCapBoundary_comp exists_attached_cubeCap pairOldMap_ι)
open CobordismGeneral.Values (cubeAll presentedCaps)

noncomputable section

namespace CobordismGeneral.Assembly

/-- **The configurations attach the steps.** -/
theorem isPairAttached_pairOldMap {j k : ℕ} (hk : k + 1 ≤ j + 2) :
    Local.IsPairAttached (pairOldMap j k)
      (Functor.whiskerRight (Local.Sub.homOfLE (Local.part_mono (cubeOld_le_long j)))
        (tensorRight (framingSimplices (k + 1) (j + 2))))
      (Functor.whiskerRight (Local.Sub.homOfLE (Local.part_mono (cubeLong_le j)))
        (tensorRight (framingSimplices (k + 1) (j + 2))))
      (Local.Sub.homOfLE (monotone_filtration (n := j + 1) (k + 1).le_succ)) := by
  have hstraight := Generation.exists_isStarStraightening (⟨k, hk⟩ : Fin (j + 2))
  refine Generation.isPairAttached_filtration_pairOldMap hk
    (fun _ t ↦ Generation.isWeakEquivalence_morseReading_slotPart hk t _) (fun d ↦ ?_) fun d ↦ ?_
  · obtain ⟨_, _, _, h, horth⟩ := hstraight d
    exact h.isWeakEquivalence_inf_filtration_zero_of_orth (p := (⟨k, hk⟩ : Fin (j + 2))) horth
  · obtain ⟨_, _, _, h, horth⟩ := hstraight d
    exact h.isWeakEquivalence_fromPreimage_pairPart horth

/-- The cap of the step, without labels, is the cap of the pairs form. -/
theorem frameCap_cubeCap (j : ℕ) : frameCap (cubeCap j) = frameCorner j := by
  rw [frameCap, frameCorner, cubeCap, Category.assoc, Category.assoc,
    reassoc_of% (pairOldMap_ι j 0 (Nat.le_add_left 1 (j + 1))),
    ← Category.assoc (Local.insertParam _ _), ← Local.insertParam_naturality, Category.assoc,
    ← Category.assoc (Local.Sub.homOfLE _)]
  rfl

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **The step.** If, for targets with duals, evaluation at the point is a weak equivalence in the
dimensions from one to `j + 2` and theories are pairs with the cap in `j + 2` dimensions, both
hold in `j + 3` dimensions. -/
theorem evalPoint_and_isCornerPairsForm (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (hframed : ∀ m, 1 ≤ m → m ≤ j + 2 → ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} m,
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint m D))
    (hprev : ∀ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
      (hD : IsSymmetricMonoidalComplete D), HasDuals D → IsCornerPairsForm j D hD) :
    HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (j + 3) C) ∧
      IsCornerPairsForm (j + 1) C hC := by
  have hbase := isWeakEquivalence_base hC hd hframed hprev
  have hclasses := Values.classesOver_boundaryUnitClasses_eq_caps hC (pairOldMap (j + 1) 0)
    (Values.hasRegularBoxes_pairOldMap (j + 1) 0)
  have hforced := Values.mk_mem_classesOver_boundaryUnitClasses_minimum hC (pairOldMap (j + 1) 0)
    (Values.classesOver_unitClasses_eq_univ_pairOldMap hC hd.2 _)
  have hlater := Values.mk_mem_classesOver_boundaryUnitClasses_of_standardMembers hC
    (pairOldMap (j + 1)) (Values.classesOver_pairOldMap_eq_univ_exchange j C hC hd)
    (Values.exists_reflection_of_pairFamilies _ (pairOldMap_ι (j + 1) (j + 2) le_rfl))
  have heval : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (j + 3) C) :=
    FramedFunctions.isWeakEquivalence_evalPoint_of_framedSub C hC _
      Slices.regularMap_slicedPoint
      (isWeakEquivalence_precomp_of_generators
        (S := fun k ↦ framingSimplices (k + 1) (j + 3)) (x := Slices.labelledPoint (j + 2))
        (Local.isTarget_of_isSymmetricMonoidalComplete hC)
        (exists_attached_cubeCap (j + 1)
          fun _ t ↦ Generation.isWeakEquivalence_morseReading_slotPart (Nat.zero_le _) t _)
        (fun _ hk ↦ isPairAttached_pairOldMap (Nat.succ_le_succ hk))
        (presentedCaps (B := (Local.part (Generation.cubeCorner (j + 1))).toDiagram) hC
          (cubeAll Local.pairCorner (j + 1)))
        hbase (Values.extendsOver_pair_boundary hC) hclasses hforced hlater)
  refine ⟨heval, fun v w ↦ ?_⟩
  have hP := isPairsForm_of_generators hC (cubeCapBoundary_comp (j + 1)) heval hbase hclasses
    hforced
  revert w
  rw [← frameCap_cubeCap]
  intro w
  obtain rfl : v = frameCapBoundary (cubeCapBoundary (j + 1)) :=
    (cancel_mono (regularSub (fieldStructure (frameType (j + 3) (j + 3)))).ι).1
      (w.trans (frameCapBoundary_ι (cubeCapBoundary_comp (j + 1))).symm)
  exact hP

end CobordismGeneral.Assembly
