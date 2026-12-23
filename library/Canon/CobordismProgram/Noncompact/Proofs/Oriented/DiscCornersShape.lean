import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapSidesPath
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit

/-!
# The square and the triangle of the corner

The corner of a pair has a square and a triangle on top of it.

## Main definitions

* `CobordismProgram.Oriented.boxFace`, `topFace`: the two faces.
-/

open CategoryTheory Simplicial
open HigherCat hiding cellIndex
open CobordismLow
open CobordismLow.Local (Index pairIndex pairCorner)
open CobordismLow.DimensionTwo.DualPart (pairFace cellIndex pairFace_mem_corner)

noncomputable section

namespace CobordismProgram.Oriented

/-- The square of the corner. -/
abbrev boxFace : Index.mk 1 pairIndex ⟶ Index.mk 1 (cellIndex 1 1) :=
  pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3))

/-- The triangle on the top of the corner. -/
abbrev topFace : Index.mk 1 pairIndex ⟶ Index.mk 1 (cellIndex 2 0) :=
  pairFace (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)

/-- The square lies in the corner. -/
theorem boxFace_mem : Local.face boxFace ∈ pairCorner :=
  pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))

/-- The triangle lies in the corner. -/
theorem topFace_mem : Local.face topFace ∈ pairCorner :=
  pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))

end CobordismProgram.Oriented

end
