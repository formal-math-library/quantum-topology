/-
Link diagrams on which a second Reidemeister move can be made.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# Two closed strands

Two strands in a disk, directed in any way, closed up by two nested arcs outside it.

## Main results

* `Export.ClosedStrands.code`: the arc diagram that closes the strands up.
* `Export.ClosedStrands.exists_numbering`: its composites with diagrams in the disk have numberings.
* `Export.ClosedStrands.madeBigon`: the directions of the strands where a step makes a bigon.
-/

open BarNatan

namespace Export.ClosedStrands

/-- The directions at the four ends of two strands, one starting at the end `0` iff `a` and one
starting at the end `1` iff `c`. -/
abbrev ends (a c : Bool) : List Bool := [a, c, !c, !a]

/-- The holes of the closing diagram: the disk of the strands and no other. -/
abbrev holes (a c : Bool) : Fin (0 + 1) → List Bool :=
  withActiveString (ends a c) fun i : Fin 0 => i.elim0

/-- Outside the disk the end `p` is joined to the end `3 - p`. -/
def join (a c : Bool) :
    ArcEnd (Fin (0 + 1)) (fun j => (holes a c j).length) ([] : List Bool).length →
      ArcEnd (Fin (0 + 1)) (fun j => (holes a c j).length) ([] : List Bool).length
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => Sum.inr ⟨0, Fin.rev p⟩
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The region at each marked point: the innermost is `0`, the outermost `2`. -/
def regionAt (a c : Bool) :
    ArcEnd (Fin (0 + 1)) (fun j => (holes a c j).length) ([] : List Bool).length → Fin 3
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => (![2, 1, 0, 1] : Fin 4 → Fin 3) p
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The arc diagram that closes the two strands up by two nested arcs. -/
def code (a c : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (holes a c) [] :=
  .mk (.mk { pair := join a c
             pair_pair := by cases a <;> cases c <;> decide
             pair_ne := by cases a <;> cases c <;> decide
             loops := 0 } 3 (regionAt a c) (fun _ => 2) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- No diagram lies outside the disk of the strands. -/
abbrev others : ∀ j : Fin 0, OrientedTangleDiagram ((fun i : Fin 0 => i.elim0) j) :=
  fun j => j.elim0

/-- The diagram obtained by closing up strands in the disk has a numbering of its regions
and closed curves. -/
theorem exists_numbering {a c : Bool} (L : OrientedTangleDiagram (ends a c)) :
    ∃ (m : ℕ) (J : (code a c).PieceRegion (withActive L others) → Fin m)
      (_ : Fin (Fintype.card ((code a c).SeamLoop (withActive L others))) ≃
        (code a c).SeamLoop (withActive L others)),
      (code a c).IsRegionGluing (withActive L others) J :=
  let ⟨m, J, hJ⟩ := (code a c).exists_isRegionGluing (withActive L others)
  ⟨m, J, (Fintype.equivFin _).symm, hJ⟩

/-- The directions of the two strands of which a step pokes one under the other, if it does: whether
they start at the ends `0` and `1` of the disk. -/
def madeBigon : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y → Option (Bool × Bool)
  | _, _, .act _ (.r2Inv a c) _ _ _ _ _ _ _ => some (a, c)
  | _, _, _ => none

end Export.ClosedStrands
