/-
Two circles side by side, of which one dies.
-/
import Canon.BarNatan.TangleMovie
import Canon.Lemmas.ClarkMorrisonWalker.BesideExample

/-!
# Two circles side by side

The diagram of two circles side by side, which can be exchanged, and the movie in which one of them
dies.

## Main definitions and results

* `BarNatan.TwoCircles.frame`: two circles side by side.
* `BarNatan.TwoCircles.isRelabelling`: the two circles can be exchanged.
* `BarNatan.TwoCircles.death`: one of the two circles dies.
-/

namespace BarNatan.TwoCircles

open ClarkMorrisonWalker.BesideExample

/-- A circle in each of two holes. -/
abbrev circles : ∀ j : Fin (1 + 1), OrientedTangleDiagram (withActiveString [] strings j) :=
  withActive (OrientedTangleDiagram.circles 1 fun _ => true) circleOthers

theorem card_seamLoop : Fintype.card (code.SeamLoop circles) = 0 := by
  decide +kernel

/-- The numbering of no closed curves. -/
def seam : Fin (Fintype.card (code.SeamLoop circles)) ≃ code.SeamLoop circles where
  toFun i := (Fin.cast card_seamLoop i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_seamLoop).false x).elim
  left_inv i := (Fin.cast card_seamLoop i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_seamLoop).false x).elim

/-- The outside of the two circles and their insides. -/
def region : code.PieceRegion circles → Fin 3
  | Sum.inl _ => 0
  | Sum.inr ⟨⟨0, _⟩, r⟩ => (![0, 1] : Fin 2 → Fin 3) r
  | Sum.inr ⟨⟨1, _⟩, r⟩ => (![0, 2] : Fin 2 → Fin 3) r
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024 in
/-- It is a numbering of the regions. -/
theorem isRegionGluing : code.IsRegionGluing circles region := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- Two circles side by side. -/
abbrev frame : OrientedTangleDiagram [] := code.composite circles region seam isRegionGluing

/-- The circle in the hole `0`. -/
def first : Fin frame.arcs.loops :=
  (code.loopKind circles seam).symm (Sum.inl (Sum.inr ⟨0, (0 : Fin 1)⟩))

/-- The other circle. -/
def second : Fin frame.arcs.loops :=
  (code.loopKind circles seam).symm (Sum.inl (Sum.inr ⟨1, (0 : Fin 1)⟩))

/-- The two circles can be exchanged. -/
theorem isRelabelling :
    frame.IsRelabelling frame (Equiv.refl _) (fun _ => 0) (Equiv.swap first second) := by
  refine ⟨?_, ?_, ?_, Equiv.swap (α := Fin 3) 1 2, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-- One of the two circles dies. -/
def death : TangleStep frame circleFrame :=
  .act code (.death true) circleOthers region seam isRegionGluing circleRegion circleSeam
    isRegionGluing_circle

end BarNatan.TwoCircles
