/-
The Khovanov bracket of a tangle diagram for two drawings and two choices of the auxiliary orders.
-/
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.DiskCob3.DrawingCube
import Canon.Lemmas.BarNatan.TangleActUnoriented

/-!
# The choices in the Khovanov bracket of a drawn tangle diagram

The Khovanov bracket with embedded cobordisms is formed with a drawing of the tangle diagram and
with orders of its crossings and of its states.  Other choices give an isomorphic formal complex.

## Main result

* `BarNatan.nonempty_diskBracket_iso`: two choices give isomorphic brackets.
-/

open CategoryTheory

namespace BarNatan

/-- **The choices in the Khovanov bracket**: up to isomorphism the bracket of a tangle diagram
depends neither on the drawing, nor on the record of the diagram, nor on the orders of the crossings
and of the states. -/
theorem nonempty_diskBracket_iso {s : List Bool} {T T' : OrientedTangleDiagram s} (h : T.Iso T')
    (P : T.Drawing) (P' : T'.Drawing) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
    (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty (diskBracket T P lo so ≅ diskBracket T' P' lo' so') := by
  obtain ⟨e, θ, hθ⟩ := P.exists_iso_of_iso h.toTangleDiagram P'
  obtain ⟨α⟩ := nonempty_cubeComplex_iso_of_reindex e P.isCommCube_map_cubeCob
    P'.isCommCube_map_cubeCob (fun t => (Free.embedding ℤ _).mapIso (θ t)) (fun t t' => by
      rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, hθ])
    lo so lo' so' T.numNegative
  have hn : T'.numNegative = T.numNegative := h.codeIso.numNegative_eq.symm
  rw [diskBracket, diskBracket]
  simp only [hn]
  exact ⟨ObjectProperty.isoMk _ α⟩

end BarNatan
