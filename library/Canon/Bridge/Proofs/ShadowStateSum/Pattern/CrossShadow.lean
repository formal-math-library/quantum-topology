/-
The shadow of a cross.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.PatternMeets
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.Shapes

/-!
# The crossing arcs of a cross

A cross has three arcs, two of which cross.

## Main definitions

* `Geometry.SimplicialComplex.ShadowPicture.crossOver`, `crossUnder`: the two arcs that cross.
-/

noncomputable section

namespace Geometry.SimplicialComplex.ShadowPicture

/-- The arc on top at the crossing of a cross. -/
def crossOver (high : Bool) : Fin 10 := cond high 1 0

/-- The arc below at the crossing of a cross. -/
def crossUnder (high : Bool) : Fin 10 := cond high 2 1

end Geometry.SimplicialComplex.ShadowPicture

end
