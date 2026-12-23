/-
A link diagram on which a third Reidemeister move can be made.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# A closed triangle of strands

Three strands around a triangle, closed up by three nested arcs outside their disk.

## Main results

* `Export.ClosedTriangle.code`: the arc diagram that closes the strands up.
* `Export.ClosedTriangle.exists_numbering`: its composites with the two triangles have numberings.
-/

open BarNatan

namespace Export.ClosedTriangle

/-- The directions at the six ends of three strands that all start at the ends `0`, `1`, `2`. -/
abbrev ends : List Bool := [true, true, true, false, false, false]

/-- The holes of the closing diagram: the disk of the triangle and no other. -/
abbrev holes : Fin (0 + 1) → List Bool := withActiveString ends fun i : Fin 0 => i.elim0

/-- Outside the disk the end `p` is joined to the end `5 - p`. -/
def join : ArcEnd (Fin (0 + 1)) (fun j => (holes j).length) ([] : List Bool).length →
    ArcEnd (Fin (0 + 1)) (fun j => (holes j).length) ([] : List Bool).length
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => Sum.inr ⟨0, Fin.rev p⟩
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The region at each marked point: the innermost is `0`, the outermost `3`. -/
def regionAt : ArcEnd (Fin (0 + 1)) (fun j => (holes j).length) ([] : List Bool).length → Fin 4
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => (![3, 2, 1, 0, 1, 2] : Fin 6 → Fin 4) p
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The arc diagram that closes the three strands up by three nested arcs. -/
def code : OrientedPlanarArcCode (Fin (0 + 1)) holes [] :=
  .mk (.mk { pair := join, loops := 0 } 4 regionAt (fun _ => 3) Fin.elim0) Fin.elim0
    fun l => l.elim0

/-- No diagram lies outside the disk of the triangle. -/
abbrev others : ∀ j : Fin 0, OrientedTangleDiagram ((fun i : Fin 0 => i.elim0) j) :=
  fun j => j.elim0

/-- The diagram obtained by closing up three strands in the disk has a numbering of its regions
and closed curves. -/
theorem exists_numbering (L : OrientedTangleDiagram ends) :
    ∃ (m : ℕ) (J : code.PieceRegion (withActive L others) → Fin m)
      (_ : Fin (Fintype.card (code.SeamLoop (withActive L others))) ≃
        code.SeamLoop (withActive L others)),
      code.IsRegionGluing (withActive L others) J :=
  let ⟨m, J, hJ⟩ := code.exists_isRegionGluing (withActive L others)
  ⟨m, J, (Fintype.equivFin _).symm, hJ⟩

end Export.ClosedTriangle
