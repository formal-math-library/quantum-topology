import Canon.CobordismProgram.Wall.Proofs.Base.CornerPairs
import Canon.CobordismProgram.Wall.Proofs.Models.WallCap

/-!
# The cap on the wall without labels

Forgetting the labels, the cap on the wall is the corner of the first configuration on the wall at
the first coordinate vector, by which theories with a wall are pairs; so is its boundary on the
boundary of the corner.

## Main results

* `CobordismProgram.Walls.wallCap_forgetLabels`, `wallCapBoundary_forgetLabels`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow Canon.Bordism
open CobordismLow.Local (part part_mono Sub.homOfLE)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le)
open CobordismProgram.Collar (collarFiltration wallCap wallCapBoundary wallCoordinate)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Walls

variable (j : ℕ)

/-- The parameter of the cap is the first coordinate vector in the hyperplane. -/
theorem wallCoordinate_eq : wallCoordinate j = wallCoordinateFraming j := by
  refine TopCat.toSSetObj₀Equiv.injective (Subtype.ext (funext fun i ↦ funext fun a ↦ ?_))
  change (Relative.wallFramingEquiv 1 (j + 1) ⟨CobordismGeneral.Values.coordinateTuple _,
      CobordismGeneral.Values.coordinateTuple_mem (Nat.le_add_left 1 j)⟩).1 i a =
    CobordismGeneral.Values.coordinateTuple (Nat.le_add_left 1 (j + 1)) i a
  induction a using Fin.lastCases with
  | last => simp [Relative.wallFramingEquiv, CobordismGeneral.Values.coordinateTuple, Fin.ext_iff]
  | cast a =>
    simp only [Relative.wallFramingEquiv, CobordismGeneral.Values.coordinateTuple,
      Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Fin.snoc_castSucc, Pi.single_apply,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_castLE]

/-- **Without labels the cap on the wall is the corner of the first configuration.** -/
theorem wallCap_forgetLabels :
    wallCap j ≫ (collarFiltration (j + 1) 1).ι ≫ CobordismGeneral.forgetLabels (j + 2) =
      wallFrameCorner j := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  rw [wallFrameCorner, ← wallCoordinate_eq]
  rfl

/-- **So is its boundary on the boundary of the corner.** -/
theorem wallCapBoundary_forgetLabels :
    wallCapBoundary j ≫ (collarFiltration (j + 1) 0).ι ≫ CobordismGeneral.forgetLabels (j + 2) =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ wallFrameCorner j := by
  rw [← wallCap_forgetLabels, ← Category.assoc, wallCapBoundary, Local.Sub.lift_ι, Category.assoc,
    Category.assoc]

end CobordismProgram.Walls
