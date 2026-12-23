/-
The curl and the strand closed up to diagrams of a link.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.ClarkMorrisonWalker.IslandExample

/-!
# The curl closed up by an arc

The curl and the strand, put into the hole of a disk with one arc, are diagrams of the unknot, and
the removal of the curl is a step between them.

## Main definitions

* `ClarkMorrisonWalker.CurlExample.uncurl`: the step.
-/

namespace ClarkMorrisonWalker.CurlExample

open BarNatan IslandExample

/-- The disk with one hole of two marked points, joined by an arc. -/
def code : OrientedPlanarArcCode (Fin (0 + 1)) (withActiveString [true, false] noStrings) [] :=
  .mk (.mk { pair := fun
                | Sum.inl q => q.elim0
                | Sum.inr ⟨⟨0, _⟩, p⟩ => Sum.inr ⟨0, (![1, 0] : Fin 2 → Fin 2) p⟩
                | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)
             pair_pair := by decide
             pair_ne := by decide
             loops := 0 } 2
      (fun
        | Sum.inl q => q.elim0
        | Sum.inr ⟨⟨0, _⟩, p⟩ => (![1, 0] : Fin 2 → Fin 2) p
        | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega))
      (fun _ => 1) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The strand. -/
abbrev strand : OrientedTangleDiagram [true, false] := OrientedTangleDiagram.strand true

/-- The curl. -/
abbrev kink : OrientedTangleDiagram [true, false] := OrientedTangleDiagram.kink true true

/-- The regions of the closed curl. -/
def kinkRegion : code.PieceRegion (withActive kink others) → Fin 3
  | Sum.inl r => (![0, 1] : Fin 2 → Fin 3) r
  | Sum.inr ⟨⟨0, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions of the closed strand. -/
def strandRegion : code.PieceRegion (withActive strand others) → Fin 2
  | Sum.inl r => (![0, 1] : Fin 2 → Fin 2) r
  | Sum.inr ⟨⟨0, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024

/-- It is a numbering of the regions. -/
theorem isRegionGluing_kink : code.IsRegionGluing (withActive kink others) kinkRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- It is a numbering of the regions. -/
theorem isRegionGluing_strand : code.IsRegionGluing (withActive strand others) strandRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- The closed curl. -/
noncomputable abbrev kinkFrame : OrientedTangleDiagram [] :=
  code.composite (withActive kink others) kinkRegion (Fintype.equivFin _).symm isRegionGluing_kink

/-- The closed strand. -/
noncomputable abbrev strandFrame : OrientedTangleDiagram [] :=
  code.composite (withActive strand others) strandRegion (Fintype.equivFin _).symm
    isRegionGluing_strand

/-- The removal of the curl. -/
noncomputable def uncurl : MovieStep kinkFrame strandFrame :=
  .act code (.r1 true true) others kinkRegion (Fintype.equivFin _).symm isRegionGluing_kink
    strandRegion (Fintype.equivFin _).symm isRegionGluing_strand

end ClarkMorrisonWalker.CurlExample
