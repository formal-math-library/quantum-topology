/-
The empty diagram in a hole beside a trefoil in another, as an example for the seams and joins of
steps.
-/
import Canon.BarNatan.Movie

/-!
# A trefoil beside an empty hole

The disk with two holes and no arcs, the empty diagram in its hole `0` and the standard diagram of
the trefoil in the other: whatever happens in the hole `0`, the trefoil stays outside it.

## Main definitions

* `ClarkMorrisonWalker.BesideExample.code`, `others`, `region`, `seam`.
* `ClarkMorrisonWalker.BesideExample.circleFrame`: the empty hole beside a circle.
-/

namespace ClarkMorrisonWalker.BesideExample

open BarNatan

/-- The strings of the further hole. -/
abbrev strings : Fin 1 → List Bool := fun _ => []

/-- The disk with two holes and no arcs. -/
def code : OrientedPlanarArcCode (Fin (1 + 1)) (withActiveString [] strings) [] :=
  .mk (.mk { pair := id, pair_pair := fun _ => rfl, pair_ne := by decide, loops := 0 } 1
    (fun _ => 0) (fun _ => 0) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The standard diagram of the trefoil. -/
def trefoil : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 3 ![9, 4, 7, 10, 1, 8, 11, 2, 5, 0, 3, 6]
    (fun _ => true) 5 ![0, 1, 2, 3, 2, 1, 4, 3, 4, 1, 0, 3] 3
  start := OrientedTangleDiagram.tableStart 0 3
    ![false, true, true, false, false, true, true, false, false, true, true, false]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The trefoil in the further hole. -/
abbrev others : ∀ j : Fin 1, OrientedTangleDiagram (strings j) := fun _ => trefoil

/-- The empty diagram. -/
abbrev empty : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 0 Fin.elim0

/-- There is no closed curve through seams. -/
theorem card_seamLoop : Fintype.card (code.SeamLoop (withActive empty others)) = 0 := by
  decide +kernel

/-- The numbering of no closed curves. -/
def seam : Fin (Fintype.card (code.SeamLoop (withActive empty others))) ≃
    code.SeamLoop (withActive empty others) where
  toFun i := (Fin.cast card_seamLoop i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_seamLoop).false x).elim
  left_inv i := (Fin.cast card_seamLoop i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_seamLoop).false x).elim

/-- The regions of the trefoil, the disk being in its outer region. -/
def region : code.PieceRegion (withActive empty others) → Fin 5
  | Sum.inl _ => 3
  | Sum.inr ⟨⟨0, _⟩, _⟩ => 3
  | Sum.inr ⟨⟨1, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024 in
/-- It is a numbering of the regions. -/
theorem isRegionGluing : code.IsRegionGluing (withActive empty others) region := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- A circle in the further hole. -/
abbrev circleOthers : ∀ j : Fin 1, OrientedTangleDiagram (strings j) :=
  fun _ => OrientedTangleDiagram.circles 1 fun _ => true

/-- There is no closed curve through seams beside the circle either. -/
theorem card_circleSeamLoop :
    Fintype.card (code.SeamLoop (withActive empty circleOthers)) = 0 := by
  decide +kernel

/-- The numbering of no closed curves. -/
def circleSeam : Fin (Fintype.card (code.SeamLoop (withActive empty circleOthers))) ≃
    code.SeamLoop (withActive empty circleOthers) where
  toFun i := (Fin.cast card_circleSeamLoop i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_circleSeamLoop).false x).elim
  left_inv i := (Fin.cast card_circleSeamLoop i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_circleSeamLoop).false x).elim

/-- The two sides of the circle, the disk being outside it. -/
def circleRegion : code.PieceRegion (withActive empty circleOthers) → Fin 2
  | Sum.inl _ => 0
  | Sum.inr ⟨⟨0, _⟩, _⟩ => 0
  | Sum.inr ⟨⟨1, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024 in
/-- It is a numbering of the regions. -/
theorem isRegionGluing_circle :
    code.IsRegionGluing (withActive empty circleOthers) circleRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- The empty hole beside the circle, as one diagram. -/
abbrev circleFrame : OrientedTangleDiagram [] :=
  code.composite (withActive empty circleOthers) circleRegion circleSeam isRegionGluing_circle

instance : IsEmpty (Fin circleFrame.numCrossings) :=
  Fintype.card_eq_zero_iff.1 (by decide +kernel)

end ClarkMorrisonWalker.BesideExample
