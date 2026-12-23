import Canon.CobordismLow.DimensionTwo.Proofs.Generation.BirthsAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StarCover
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.TwoPointParameters

/-!
# The comparisons of the two steps of births

At each index the families with a chart and the class before the births cover a step of births.
With a chart a family in the earlier class has no critical point, and one in the class before the
births but not in the earlier one has descent in every member.  So the moving long boxes make the
step, as soon as the star families of the earlier class include in all star families by a weak
equivalence and the slot and parameters of those with descent are one.

## Main results

* `CobordismLow.Sites.mem_pairPart_iff_saddle`, `mem_pairPart_iff_maximum`: the families with two
  critical points in each member.
* `CobordismLow.Sites.isWeakEquivalence_attachComparison_rotatedFrames`,
  `isWeakEquivalence_attachComparison_signFrames`: the comparisons of the two steps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (minimumSub saddleSub birthSub maximumSub minimumSub_le
  birthSub_le noCriticalSub_le)
open CobordismLow.Local (unitIndex boundary part corep)
open CobordismLow.Slices (Directions directionSimplices)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismLow.Sites

variable {d : Local.Index 2} {L : SimplexCategoryᵒᵖ} {z : ((fieldBord labelType).obj d).obj L}

/-- **The new saddles.** A family has a chart with descent exactly when it has a chart, has only
minima and saddles, and not only minima. -/
theorem mem_pairPart_iff_saddle :
    z ∈ (pairPart 1 d).obj L ↔ z ∈ (starPart 1 d).obj L ∧ saddleSub.Mem z ∧ ¬ minimumSub.Mem z :=
  ⟨fun ⟨C, _, h⟩ ↦ ⟨⟨C⟩, (exists_descent_iff_saddle C).2 h⟩, fun ⟨⟨C⟩, h⟩ ↦
    have ⟨D, hD⟩ := C.exists_isPositive
    ⟨D, hD, (exists_descent_iff_saddle D).1 h⟩⟩

/-- **The new maxima.** A family has a chart with descent exactly when it has a chart, is in the
class of the maxima and outside that of the births of indices zero and one. -/
theorem mem_pairPart_iff_maximum :
    z ∈ (pairPart (-1) d).obj L ↔
      z ∈ (starPart (-1) d).obj L ∧ maximumSub.Mem z ∧ ¬ birthSub.Mem z :=
  ⟨fun ⟨C, _, h⟩ ↦ ⟨⟨C⟩, (exists_descent_iff_maximum C).2 h⟩, fun ⟨⟨C⟩, h⟩ ↦
    have ⟨D, hD⟩ := C.exists_isPositive
    ⟨D, hD, (exists_descent_iff_maximum D).1 h⟩⟩

/-- A simplex of the cells with parameters lies over the boundary when one of its images does. -/
theorem mem_boxSub_boundary_of_map {S : SSet.{0}} {d : Local.Index 2} {l l' : SimplexCategoryᵒᵖ}
    (f : l ⟶ l') (t : ((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l)
    (h : ((part (boundary 1 unitIndex)).boxSub (⊥ : S.Subcomplex)).Mem
      (((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).map f t)) :
    ((part (boundary 1 unitIndex)).boxSub (⊥ : S.Subcomplex)).Mem t :=
  Or.inl ((Local.Sub.mem_degree_iff t.1 _ _).1 (h.resolve_right id))

/-- **The comparison at births of indices zero and one.** -/
theorem isWeakEquivalence_attachComparison_rotatedFrames
    (hA : Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show starPart 1 d ⊓ minimumSub.set d ≤ starPart 1 d from inf_le_left)))
    (hr : Canon.IsWeakEquivalence (pairReading valueDirection (d := d))) :
    Canon.IsWeakEquivalence ((Local.Sub.attachComparison
      (rotatedFrames.bendCylinder (stdReading Directions)) saddleSub_le_birthStepSub
      (PairData.bendCylinder_mem_birthStepSub _ rotatedFrames)).app d) := by
  obtain ⟨hpos, hid⟩ := valueDirection_rotatedFrames
  exact Local.Sub.isWeakEquivalence_attachComparison_of_cylinder
    ((part (boundary 1 unitIndex)).boxSub (⊥ : directionSimplices.Subcomplex)) minimumSub_le
    saddleSub_le_birthStepSub (rotatedFrames.bendCylinder (stdReading Directions))
    (PairData.bendCylinder_mem_birthStepSub _ rotatedFrames)
    (fun _ h ↦ noCriticalSub_le _
      (rotatedFrames.bendBoundary_mem_noCriticalSub _ (h.resolve_right id)))
    (fun t ↦ noCriticalSub_le _ (rotatedFrames.bendEnd_mem_noCriticalSub _ t))
    (PairData.mem_cylinderEnds_of_mem isOpenCondition_minimum_saddle.isKernelDetermined
      fun _ _ _ hJ ↦ hJ.not_minimum_saddle)
    mem_boxSub_boundary_of_map
    (PairData.mem_boundary_of_start_mem isKernelDetermined_isMinimum
      fun _ _ _ hJ ↦ hJ.not_minimum (by norm_num))
    d starPart_sup_saddleSub (fun _ ↦ mem_pairPart_iff_saddle)
    (fun z h ↦ rotatedFrames.bendCylinder_mem_starPart _ (Or.inl rfl) z fun hb ↦ h (Or.inl hb))
    hA (rotatedFrames.isWeakEquivalence_fromPreimage_pairPart (Or.inl rfl) hpos _ valueDirection
      (stdReading Directions) (fun u ↦ by rw [← ContinuousMap.comp_assoc, hid]; rfl)
      (isWeakEquivalence_readingMap_stdReading _) hr)

/-- **The comparison at births of indices one and two.** -/
theorem isWeakEquivalence_attachComparison_signFrames
    (hA : Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show starPart (-1) d ⊓ birthSub.set d ≤ starPart (-1) d from inf_le_left)))
    (hr : Canon.IsWeakEquivalence (pairReading valueSigns (d := d))) :
    Canon.IsWeakEquivalence ((Local.Sub.attachComparison
      (signFrames.bendCylinder (stdReading (Bool × Bool))) maximumSub_le_secondStepSub
      (PairData.bendCylinder_mem_secondStepSub _ signFrames)).app d) := by
  obtain ⟨hpos, hid⟩ := valueSigns_signFrames
  exact Local.Sub.isWeakEquivalence_attachComparison_of_cylinder
    ((part (boundary 1 unitIndex)).boxSub (⊥ : signSimplices.Subcomplex)) birthSub_le
    maximumSub_le_secondStepSub (signFrames.bendCylinder (stdReading (Bool × Bool)))
    (PairData.bendCylinder_mem_secondStepSub _ signFrames)
    (fun _ h ↦ criticalSub_mono (fun _ ↦ False.elim) _
      (signFrames.bendBoundary_mem_noCriticalSub _ (h.resolve_right id)))
    (fun t ↦ criticalSub_mono (fun _ ↦ False.elim) _
      (signFrames.bendEnd_mem_noCriticalSub _ t))
    (PairData.mem_cylinderEnds_of_mem isOpenCondition_maximum.isKernelDetermined
      fun _ _ _ hJ ↦ hJ.not_maximumData)
    mem_boxSub_boundary_of_map
    (PairData.mem_boundary_of_start_mem isOpenCondition_birthZeroOne.isKernelDetermined
      fun _ _ _ hJ ↦ hJ.not_birthData (by norm_num))
    d starPart_sup_maximumSub (fun _ ↦ mem_pairPart_iff_maximum)
    (fun z h ↦ signFrames.bendCylinder_mem_starPart _ (Or.inr rfl) z fun hb ↦ h (Or.inl hb))
    hA (signFrames.isWeakEquivalence_fromPreimage_pairPart (Or.inr rfl) hpos _ valueSigns
      (stdReading (Bool × Bool)) (fun u ↦ by rw [← ContinuousMap.comp_assoc, hid]; rfl)
      (isWeakEquivalence_readingMap_stdReading _) hr)

end CobordismLow.Sites
