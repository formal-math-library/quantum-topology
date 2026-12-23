/-
A closed arc and a circle beside an empty hole, as an example for the joins of steps.
-/
import Canon.BarNatan.Movie

/-!
# Closed curves beside an empty hole

The disk with two holes and one closed arc, the empty diagram in its hole `0` and a circle in the
other: the composite consists of two closed curves without crossings outside the hole `0`.

## Main definitions

* `ClarkMorrisonWalker.CircleBesideExample.code`, `others`, `region`, `seam`.
-/

namespace ClarkMorrisonWalker.CircleBesideExample

open BarNatan

/-- The strings of the further hole. -/
abbrev strings : Fin 1 → List Bool := fun _ => []

/-- The disk with two holes and one closed arc, which encloses the region `1`. -/
def code : OrientedPlanarArcCode (Fin (1 + 1)) (withActiveString [] strings) [] :=
  .mk (.mk { pair := id, pair_pair := fun _ => rfl, pair_ne := by decide, loops := 1 } 2
    (fun _ => 0) (fun _ => 0) fun _ => s(0, 1)) (fun _ => (1 : Fin 2))
    fun _ => show (1 : Fin 2) ∈ s((0 : Fin 2), 1) by decide

/-- The circle in the further hole. -/
abbrev others : ∀ j : Fin 1, OrientedTangleDiagram (strings j) :=
  fun _ => OrientedTangleDiagram.circles 1 fun _ => true

/-- The empty diagram. -/
abbrev empty : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 0 Fin.elim0

/-- There is no closed curve through seams. -/
theorem card_seamLoop : Fintype.card (code.SeamLoop (withActive empty others)) = 0 := by
  decide +kernel

/-- The numbering of no closed curves through seams. -/
def seam : Fin (Fintype.card (code.SeamLoop (withActive empty others))) ≃
    code.SeamLoop (withActive empty others) where
  toFun i := (Fin.cast card_seamLoop i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_seamLoop).false x).elim
  left_inv i := (Fin.cast card_seamLoop i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_seamLoop).false x).elim

/-- The outside of both curves is the region `0`, and the insides are the regions `1` and `2`. -/
def region : code.PieceRegion (withActive empty others) → Fin 3
  | Sum.inl r => (![0, 1] : Fin 2 → Fin 3) r
  | Sum.inr ⟨⟨0, _⟩, _⟩ => 0
  | Sum.inr ⟨⟨1, _⟩, r⟩ => (![0, 2] : Fin 2 → Fin 3) r
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024 in
/-- It is a numbering of the regions. -/
theorem isRegionGluing : code.IsRegionGluing (withActive empty others) region := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- There are two closed curves without crossings. -/
theorem loops_eq :
    (code.composite (withActive empty others) region seam isRegionGluing).arcs.loops = 2 := by
  decide +kernel

end ClarkMorrisonWalker.CircleBesideExample
