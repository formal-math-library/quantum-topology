/-
The cube of resolutions of a tangle diagram: smoothings at the vertices, signed cobordisms along
the edges.
-/
import Canon.BarNatan.CubeOfResolutions

/-!
# The cube of resolutions of a tangle diagram

A tangle diagram `T` in a disk, with `n` numbered crossings, has a cube of resolutions.  Its
vertices are the strings in `{0, 1}ⁿ`, and the vertex `v` carries the smoothing of `T` in which
the crossing `i` has its `0`-smoothing or its `1`-smoothing according to `v i`.  Its edges are
the strings in `{0, 1, ⋆}ⁿ` with exactly one `⋆`; an edge goes from its tail, where the `⋆` is
read as `0`, to its head, where it is read as `1`, and carries the cobordism between the two
smoothings that is a saddle at the crossing of the `⋆` and a product elsewhere, together with a
sign.

## Main definitions

* `BarNatan.CubeEdge.sign`: the sign of an edge of the cube `{0, 1}ⁿ`.
* `BarNatan.TangleDiagram.resolutionCube`: the cube of resolutions of a tangle diagram: its
  smoothings, its cobordisms and its signs.
-/

namespace BarNatan

/-- The sign `(-1)^ξ` of an edge of the cube with the label `ξ`: `(-1)^m`, where `m` is the
number of coordinates of `ξ` equal to `1` that come before the `⋆`. -/
def CubeEdge.sign {n : ℕ} (e : CubeEdge n) : ℤ :=
  (-1) ^ (Finset.univ.filter fun i => e.label i = some true ∧ ∃ j, i < j ∧ e.label j = none).card

variable {k : ℕ}

/-- The **cube of resolutions** of a tangle diagram `T` in a disk with `k` ends and `n` numbered
crossings.  It is given by three components: the smoothings at its vertices, the cobordisms
along its edges, and the signs of its edges.

* Its vertices are the strings `v` in `{0, 1}ⁿ`.  The vertex `v` carries the smoothing of `T`
  at `v`: the crossingless diagram in the disk, made of arcs between the ends of `T` and of
  closed circles, in which the crossing `i` has its `0`-smoothing if `v i = 0` and its
  `1`-smoothing if `v i = 1`.
* Its edges are the strings `ξ` in `{0, 1, ⋆}ⁿ` with exactly one `⋆`.  The tail of `ξ` is the
  vertex with `0` in place of the `⋆`, its head the vertex with `1` in place of the `⋆`.  The
  edge carries the cobordism from the smoothing at its tail to the smoothing at its head that
  is a saddle at the crossing of the `⋆` and a product elsewhere, with the vertical segments
  over the ends of `T` on its side.
* The edge `ξ` with its `⋆` at the crossing `j` carries the sign `(-1)^ξ`, which is `-1` to the
  power of the sum of the `ξ i` over the crossings `i` before `j`.

See more: bar-natan-tangles-cobordisms p.9
See more: bar-natan-tangles-cobordisms p.8
See more: bar-natan-tangles-cobordisms p.9
See more: bar-natan-tangles-cobordisms p.8
Convention: the symbols `0`, `1`, `⋆` are `some false`, `some true`, `none`, and crossings are numbered from `0`; a smoothing is recorded by its arcs and its set of circles, the cobordism of an edge by its class up to homeomorphism fixing the boundary (`BarNatan.Cobordism`), not by an embedding. -/
def TangleDiagram.resolutionCube (T : TangleDiagram k) :
    Σ smoothing : (Fin T.numCrossings → Bool) → Smoothing k,
      (∀ e : CubeEdge T.numCrossings, Cobordism (smoothing e.initial) (smoothing e.terminal)) ×
        (CubeEdge T.numCrossings → ℤ) :=
  ⟨T.smoothing, fun e => T.cubeCob e.initial e.terminal, fun e => e.sign⟩

end BarNatan
