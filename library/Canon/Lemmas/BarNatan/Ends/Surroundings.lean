/-
Every tangle diagram has surroundings that make it a link diagram.
-/
import Canon.BarNatan.TangleIsotopy
import Canon.Lemmas.BarNatan.Bend.MirrorDiagram

/-!
# Surroundings of tangle diagrams

Every oriented tangle diagram can be placed into a link diagram: its ends can be joined to those of
its mirror image.
-/

namespace BarNatan

/-- **The surroundings that consist of the mirror image of the tangle diagram** `X`, whose ends are
joined to those of the free hole. -/
noncomputable def mirroredContext {s : List Bool} (X : OrientedTangleDiagram s) :
    TangleContext s [] where
  holes := 1
  string _ := mirrorString s
  arcs := closingCode s
  piece _ := X.mirrored

end BarNatan
