/-
A small disk that is turned by half a turn, and the saddle in it.
-/
import Canon.BarNatan.TangleMovie

/-!
# A disk turned by half a turn

The planar arc diagram whose arcs join its only hole to the boundary of the disk, turned by half a
turn, and the saddle in its hole.  The two strands before the saddle look the same when they are
turned, and so do those after it.

## Main definitions and results

* `BarNatan.HalfTurn.code`: a disk with a hole that is turned by half a turn.
* `BarNatan.HalfTurn.saddle`: the saddle in this hole.
* `BarNatan.HalfTurn.iso_source`, `BarNatan.HalfTurn.iso_target`: the strands before and after it.
-/

namespace BarNatan.HalfTurn

/-- The directions at the ends of the small disk of a saddle. -/
abbrev ends (a : Bool) : List Bool := [a, !a, a, !a]

/-- The strings along the holes, of which there is only one. -/
abbrev strings (a : Bool) : Fin (0 + 1) → List Bool := withActiveString (ends a) Fin.elim0

/-- The marked point `p` of the hole is joined to the end `p + 2` of the disk. -/
def pair (a : Bool) : ArcEnd (Fin (0 + 1)) (fun j => (strings a j).length) (ends a).length →
    ArcEnd (Fin (0 + 1)) (fun j => (strings a j).length) (ends a).length
  | Sum.inl q => Sum.inr ⟨0, (q + 2 : Fin 4)⟩
  | Sum.inr ⟨⟨0, _⟩, p⟩ => Sum.inl ((show Fin 4 from p) + 2 : Fin 4)
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The region between two arcs has the number of the first of their ends, counterclockwise. -/
def region (a : Bool) :
    ArcEnd (Fin (0 + 1)) (fun j => (strings a j).length) (ends a).length → Fin 4
  | Sum.inl q => (q : Fin 4)
  | Sum.inr ⟨⟨0, _⟩, p⟩ => ((show Fin 4 from p) + 1 : Fin 4)
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The disk with a hole that is turned by half a turn. -/
def code (a : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (strings a) (ends a) :=
  .mk (.mk { pair := pair a
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 0 } 4 (region a) (fun o => o.elim 3 fun _ => 1) Fin.elim0)
    Fin.elim0 fun l => l.elim0

/-- There are no tangle diagrams in further holes. -/
abbrev noOthers : ∀ j : Fin 0, OrientedTangleDiagram (Fin.elim0 (α := List Bool) j) :=
  fun j => j.elim0

/-- The two strands before the saddle, in the hole. -/
abbrev before (a : Bool) : ∀ j, OrientedTangleDiagram (strings a j) :=
  withActive (.flat a) noOthers

/-- The two strands after the saddle, in the hole. -/
abbrev after (a : Bool) : ∀ j, OrientedTangleDiagram (strings a j) :=
  withActive (.turnback a) noOthers

/-- The strands do not close up. -/
theorem card_seamLoop (a : Bool) : Fintype.card ((code a).SeamLoop (before a)) = 0 ∧
    Fintype.card ((code a).SeamLoop (after a)) = 0 := by
  cases a <;> constructor <;> decide +kernel

/-- The numbering of no closed curves. -/
def noLoops {α : Type} [Fintype α] (h : Fintype.card α = 0) : Fin (Fintype.card α) ≃ α where
  toFun i := (Fin.cast h i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 h).false x).elim
  left_inv i := (Fin.cast h i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 h).false x).elim

/-- The regions before the saddle. -/
def beforeRegion (a : Bool) : (code a).PieceRegion (before a) → Fin 3
  | Sum.inl r => (![0, 1, 0, 2] : Fin 4 → Fin 3) r
  | Sum.inr ⟨⟨0, _⟩, r⟩ => (![0, 2, 1] : Fin 3 → Fin 3) r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions after the saddle. -/
def afterRegion (a : Bool) : (code a).PieceRegion (after a) → Fin 3
  | Sum.inl r => (![0, 1, 2, 1] : Fin 4 → Fin 3) r
  | Sum.inr ⟨⟨0, _⟩, r⟩ => (![2, 1, 0] : Fin 3 → Fin 3) r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024 in
/-- They are numberings of the regions. -/
theorem isRegionGluing (a : Bool) : (code a).IsRegionGluing (before a) (beforeRegion a) ∧
    (code a).IsRegionGluing (after a) (afterRegion a) := by
  unfold OrientedPlanarArcCode.IsRegionGluing
  cases a <;> constructor <;> decide +kernel

/-- The diagram before the saddle. -/
abbrev source (a : Bool) : OrientedTangleDiagram (ends a) :=
  (code a).composite (before a) (beforeRegion a) (noLoops (card_seamLoop a).1) (isRegionGluing a).1

/-- The diagram after the saddle. -/
abbrev target (a : Bool) : OrientedTangleDiagram (ends a) :=
  (code a).composite (after a) (afterRegion a) (noLoops (card_seamLoop a).2) (isRegionGluing a).2

/-- The saddle in the turned disk. -/
def saddle (a : Bool) : TangleStep (source a) (target a) :=
  .act (code a) (.saddle a) noOthers (beforeRegion a) (noLoops (card_seamLoop a).1)
    (isRegionGluing a).1 (afterRegion a) (noLoops (card_seamLoop a).2) (isRegionGluing a).2

/-- The two strands before the saddle look the same when they are turned by half a turn. -/
theorem iso_source (a : Bool) : (OrientedTangleDiagram.flat a).Iso (source a) := by
  have hl : (source a).arcs.loops = 0 := by cases a <;> decide +kernel
  refine ⟨finCongr rfl, fun _ => 0, finCongr hl.symm, Equiv.refl (Fin 3), ?_, fun c => c.elim0, ?_,
    ?_, ?_, fun l => l.elim0, fun l => l.elim0⟩ <;>
  cases a <;> decide +kernel

/-- The two strands after the saddle look the same when they are turned by half a turn. -/
theorem iso_target (a : Bool) : (OrientedTangleDiagram.turnback a).Iso (target a) := by
  have hl : (target a).arcs.loops = 0 := by cases a <;> decide +kernel
  refine ⟨finCongr rfl, fun _ => 0, finCongr hl.symm, Equiv.refl (Fin 3), ?_, fun c => c.elim0, ?_,
    ?_, ?_, fun l => l.elim0, fun l => l.elim0⟩ <;>
  cases a <;> decide +kernel

end BarNatan.HalfTurn
