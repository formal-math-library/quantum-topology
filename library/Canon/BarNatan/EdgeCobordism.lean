/-
The cobordism attached to an edge of the cube of smoothings of a tangle diagram.
-/
import Canon.BarNatan.PlanarComposition

/-!
# The cobordisms along the edges of the cube of smoothings

An edge of the cube of smoothings of a tangle diagram with `n` crossings is a string in
`{0, 1, ⋆}ⁿ` with exactly one `⋆`.  Its tail is the smoothing in which the `⋆` is read as `0`,
its head the smoothing in which it is read as `1`, and the edge carries the cobordism from the
tail to the head that is a saddle over a small disk around the crossing of the `⋆` and a product
elsewhere.

## Main definitions

* `BarNatan.TangleDiagram.edgeCob`: the cobordism attached to an edge of the cube.
-/

namespace BarNatan

namespace TangleDiagram

variable {k : ℕ}

/-- The cobordism attached to an edge of the cube of smoothings of the tangle diagram `T`.  The
edge is a string `ξ` that gives to every crossing one of `0`, `1`, `⋆`, written `some false`,
`some true`, `none`, with `⋆` at exactly one crossing.  Its tail is the smoothing of `T` in the
state that reads the `⋆` as `0`, its head the smoothing in the state that reads the `⋆` as `1`.
The cobordism goes from the tail to the head: over a small disk around the crossing of the `⋆` it
is the saddle from the `0`-smoothing of that crossing to its `1`-smoothing, and elsewhere it is
the product of the tail with the interval.

See more: bar-natan-tangles-cobordisms p.8
See more: bar-natan-tangles-cobordisms p.9
See more: bar-natan-tangles-cobordisms p.8
Convention: a string with `⋆` at several crossings gets the cobordism with a saddle at each of them, and a string without `⋆` the product cobordism. -/
def edgeCob (T : TangleDiagram k) (ξ : T.Crossing → Option Bool) :
    Cobordism (T.smoothing fun c => (ξ c).getD false) (T.smoothing fun c => (ξ c).getD true) :=
  T.cubeCob (fun c => (ξ c).getD false) fun c => (ξ c).getD true

end TangleDiagram

end BarNatan
