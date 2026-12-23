/-
Agreement of colours of points outside a step of a movie.
-/
import Canon.BarNatan.LinkCode
import Canon.ClarkMorrisonWalker.StepSurface

/-!
# Colours of points that agree outside a step

A step of a movie changes a link diagram only inside a disk.  A colour of the points of the
diagram before it and one of the diagram after it agree outside the step if they give one colour
to every point that the step carries along.

## Main definition

* `Export.ColoursAgreeOutside`: colours of the two diagrams of a step that agree outside it.
-/

open BarNatan ClarkMorrisonWalker

namespace Export

/-- Colours `k` of the points of `X` and `k'` of those of `Y` **agree outside the step** from `X`
to `Y`: a dart or closed curve outside the disk of the interaction has the colour of its copy
after it, and the points on the strands through one marked point of the surrounding arc diagram,
before and after the interaction, have one colour; at a renumbering every point keeps its colour
under its new name.

See more: clark-morrison-walker-functoriality p.18 ; clark-morrison-walker-functoriality p.61
Convention: only the points that the step carries along are compared, so nothing is asked of points or closed curves inside the disk; colours are any maps to `Bool`. -/
def ColoursAgreeOutside : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y →
    (CodePoint X.toCode → Bool) → (CodePoint Y.toCode → Bool) → Prop
  | _, _, .act D _ T J ν hJ J' ν' hJ', k, k' => ∀ p q,
      ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) p q → Sum.elim k k' p = Sum.elim k k' q
  | _, _, .relabel e r π _, k, k' => ∀ p q,
      RelabelJoin e r π p q → Sum.elim k k' p = Sum.elim k k' q

end Export
