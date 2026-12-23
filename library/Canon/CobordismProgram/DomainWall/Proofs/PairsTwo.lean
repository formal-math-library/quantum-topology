import Canon.CobordismProgram.DomainWall.Proofs.CapTwo
import Canon.CobordismProgram.DomainWall.Proofs.DimensionTwo
import Canon.CobordismProgram.DomainWall.Proofs.PairsForm
import Canon.CobordismProgram.Wall.Proofs.Collar.RegularConstant
import Canon.CobordismProgram.Wall.Proofs.Labels.Local
import Canon.CobordismProgram.Wall.Proofs.Base.Two.Assembly
import Canon.CobordismProgram.Wall.Proofs.Base.Two.Upper

/-!
# Surfaces with a domain wall as pairs

For a wall of dimension one evaluation at the lower crossing is a weak equivalence on the surfaces
with a wall and on pairs of a theory with regular wall and a universal cap.  So theories of
surfaces with a wall are such pairs.

## Main results

* `CobordismProgram.Wall.isWallPairsForm_two`: theories of surfaces with a wall are pairs.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord CobordismLow
open Canon (mapSpace)
open CobordismLow.Local (Sub part part_mono)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le)
open CobordismGeneral.Values (presentedCaps cubeAll)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Walls (baseSub baseSub_le_wallSide capBoundaryBase wallFrameCorner
  IsWallPairsForm lowerCrossingTwo lowerBase_le_baseSub)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

attribute [local instance] Collar.collarHost

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories of surfaces with a wall are pairs.** -/
theorem isWallPairsForm_two (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    IsWallPairsForm 0 C hC := fun v c hc w ↦ by
  obtain rfl : v = capBoundaryBase 0 := by
    refine (cancel_mono (baseSub 1).ι).1 ?_
    rw [Walls.capBoundaryBase, Category.assoc, collarToBase_ι, Walls.wallCapBoundary_forgetLabels,
      ← hc, ← Category.assoc, ← w]
    rfl
  have := Collar.isConstantHost_collarHost
  have hTr := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC
  have hdT := CobordismGeneral.Slices.hasDuals_truncation le_rfl hd
  obtain ⟨v', w', hS⟩ := Walls.exists_isPairsForm_turnedCapEdge hTr hdT
  refine CobordismGeneral.Values.isPairsForm_of_evaluation _
    (π₀_mk_wallFrameCorner_mem_two hC hd (forgetCollar 0 2) rfl c hc)
    (elementMap (((Sub.homOfLE (lowerBase_le_baseSub (k := 0))).app (crossingIndex 1)).app
      (op ⦋0⦌) lowerCrossingTwo))
    (Walls.isWeakEquivalence_lineCapPairs hC hd hS) ?_
  rw [Local.elementMap_comp]
  have h := Walls.isWeakEquivalence_precomp_lowerCrossingTwo_wallSide hC
    (cobordism_hypothesis_framed_domain_wall_dimension_two hC hd).2
  rwa [← Canon.mapSpace.precomp_comp, CobordismGeneral.Slices.elementMap_comp] at h

end CobordismProgram.Wall
