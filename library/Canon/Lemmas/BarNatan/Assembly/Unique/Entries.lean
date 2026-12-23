/-
The entries of exchanges of tangle diagrams in a small disk.
-/
import Canon.Lemmas.BarNatan.Assembly.Steps
import Canon.Lemmas.BarNatan.Assembly.Unique.Saddle
import Canon.Lemmas.BarNatan.Assembly.Unique.Sign

/-!
# The entries of exchanges

The entries of a map between the brackets of two tangle diagrams give those of a map between the
brackets of the records before and after an exchange of these diagrams in a small disk.

## Main definitions and results

* `BarNatan.Exchange.entries`: the entries of an exchange.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode.Presentation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s} {V : ∀ i, OrientedTangleDiagram (ss i)}
  {X : OrientedTangleDiagram s} (P : D.Presentation V X)

/-- The states of the records in the holes. -/
def part (a : X.State) (i : ι) : (V i).State := fun c => a (P.cross ⟨i, c⟩)

theorem apply_cross (a : X.State) (x : Σ i, Fin (V i).numCrossings) :
    a (P.cross x) = P.part a x.1 x.2 := rfl

end OrientedPlanarArcCode.Presentation

namespace Exchange

variable {s₀ s : List Bool} {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s}
  (E : Exchange L L' X Y)

/-- The entries between the smoothings of the records before and after an exchange that the entries
`f` between the smoothings of the tangle diagrams in the small disk give. -/
noncomputable def entries (f : L.Entries L') : X.Entries Y := fun a a' =>
  E.sign a a' • E.before.entry E.after (E.before.apply_cross a) (E.after.apply_cross a') fun i =>
    OrientedPlanarArcCode.activeEntries f E.context.piece (L.numNegative + L'.numNegative) i
      (E.before.part a i) (E.after.part a' i)

end Exchange

end BarNatan
