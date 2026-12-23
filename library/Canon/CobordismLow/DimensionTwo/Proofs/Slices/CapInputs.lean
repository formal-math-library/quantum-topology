import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapBase
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapBottom
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapGood
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPairings
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPoints
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapSidesPath
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CircleEdge
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CornerEdge
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapComponents
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapExistence
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints

/-!
# The objects are the theories with a universal cap

The inputs of the comparison of the pairs of theories with a universal cap and the objects, at the
cut circle: the boundary of the cap is that of the circle, the theories on its lower half have
universal caps, and their right short edges are good pairings.

## Main results

* `CobordismLow.Slices.π₀_mk_lowerSides_mem_capClasses`: left sides from coloured curves have
  universal caps.
* `CobordismLow.Slices.isWeakEquivalence_cornerPairs`: pairs with a universal cap are objects.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord Canon.Bordism
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part Sub capClasses)
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.Slices

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories on the lower half have universal caps.** -/
theorem π₀_mk_lowerSides_mem_capClasses (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (x : (mapSpace (colouredFields lowerDirections) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) x) ∈
      SSet.mapπ₀ (mapSpace.precomp (Sub.homOfLE (Local.part_mono
        (Local.cornerLeft_le.trans (Local.cornerSides_le.trans Local.cornerBoundary_le))))
          (Local.model C)) '' capClasses hC := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  obtain ⟨p, hp⟩ := exists_π₀_mk_lowerSides_bottom hZ x
  obtain ⟨y, hy, hunit⟩ := exists_isUnitCorner (Local.isInjectivelyFibrant_model hT) hZ _ hp
    (isAdjointable_model hC hD _)
  exact ⟨_, ⟨y, rfl, hunit⟩, (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hy)⟩

/-- **Pairs with a universal cap are objects**: for targets with duals, evaluation at the point is
a weak equivalence on the pairs of a theory on the boundary of the cap and one on the corner with
a universal cap. -/
theorem isWeakEquivalence_cornerPairs (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌) :
    Canon.IsWeakEquivalence
      ((Canon.componentsSubcomplex (pullback (mapSpace.precomp (Sites.cornerCapBoundary s)
          (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (Local.part_mono Local.cornerBoundary_le)) (Local.model C)))
          (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' capClasses hC)).ι ≫ pullback.fst _ _ ≫
            mapSpace.precomp (elementMap (DimensionTwo.Framed.labelledPoint fun _ ↦ False))
              (Local.model C)) := by
  obtain ⟨w, hw⟩ := exists_isPushout_cornerSides
  exact isWeakEquivalence_cornerPairs_of hC hD s isLocal_cornerSides_le lowerSides_comp_recolour
    (isHomotopic_precomp_circleSides s _) endsToBoundary_ι
    (isWeakEquivalence_precomp_endsToBoundary hC) hw
    cornerEdge_comp_circleSides (isWeakEquivalence_precomp_capEnds hC hD)
    (Local.isWeakEquivalence_capClasses_cornerLeft hC hD)
    (π₀_mk_lowerSides_mem_capClasses hC hD)
    (exists_isWeakEquivalence_capUpperPairing hC hD) fun x b y ↦
      π₀_mk_mem_pairingClasses_of_cap hC hD x b y

end CobordismLow.Slices
