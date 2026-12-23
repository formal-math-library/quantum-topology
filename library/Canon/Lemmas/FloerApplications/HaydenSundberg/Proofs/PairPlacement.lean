/-
The two placements of the sheet of the separated pair.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetTower
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetInstance

/-!
# The two placements of the pair's sheet

The moves `pairMoves s` of the bores glue to one map of the sheet model for each side, with an
inverse on its image.

## Main definitions and results

* `FarFloer.HaydenSundberg.pairPlacement`, `FarFloer.HaydenSundberg.pairPlacementInv`.
* `FarFloer.HaydenSundberg.isSheetPlacement_pairPlacement`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The placement of the side `s`: the identity off the middle of the sheet and the move of each
bore on the bore. -/
def pairPlacement (s : Fin 2) : E3 → E3 :=
  ((pairMoves s).exists_placement pairSheet_isGood).choose

/-- The inverse of the placement of the side `s`. -/
def pairPlacementInv (s : Fin 2) : E3 → E3 :=
  ((pairMoves s).exists_placement pairSheet_isGood).choose_spec.choose

/-- The placements are placements of the sheet. -/
theorem isSheetPlacement_pairPlacement (s : Fin 2) :
    IsSheetPlacement pairSheet (pairPlacement s) (pairPlacementInv s) := by
  obtain ⟨h, h₀, h₁, -, h₂, h₃⟩ :=
    ((pairMoves s).exists_placement pairSheet_isGood).choose_spec.choose_spec
  exact ⟨h, ⟨h₀, h₁⟩, h₂, h₃⟩

/-- Off the middle of the sheet a placement moves nothing. -/
theorem pairPlacement_of_mem_outerSet {s : Fin 2} {x : E3} (h : x ∈ pairSheet.outerSet) :
    pairPlacement s x = x :=
  (isSheetPlacement_pairPlacement s).still.1 h

/-- On a bore a placement is the move of that bore. -/
theorem pairPlacement_of_mem_boreSet {s i : Fin 2} {x : E3} (h : x ∈ pairSheet.boreSet i) :
    pairPlacement s x = (pairMoves s).move i x :=
  ((pairMoves s).exists_placement pairSheet_isGood).choose_spec.choose_spec.2.2.2.1 i h

end FarFloer.HaydenSundberg

end
