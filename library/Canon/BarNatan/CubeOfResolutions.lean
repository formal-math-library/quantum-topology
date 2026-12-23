/-
The cube of resolutions of an oriented tangle diagram.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Canon.BarNatan.PlanarComposition

/-!
# The cube of resolutions

An oriented tangle diagram with `n` numbered crossings has `2 ^ n` smoothings, one for every
choice of a `0`-smoothing or a `1`-smoothing at each crossing.  They sit at the vertices of the
cube `{0, 1}ⁿ`.  An edge of the cube joins two vertices that differ in one coordinate and is
named by a string of `0`, `1` and `⋆` with a single `⋆`, at the coordinate that changes; it
carries the cobordism from the smoothing at its initial vertex, where that coordinate is `0`, to
the smoothing at its terminal vertex, where it is `1`: a saddle near the crossing that changes
and a product elsewhere.  A vertex has a height, the number of its coordinates equal to `1`, and
is placed on a line at its height minus the number of negative crossings of the diagram.

## Main definitions

* `BarNatan.CubeEdge`: the edges of the cube `{0, 1}ⁿ`, with their initial and terminal
  vertices.
* `BarNatan.ResolutionCube`: the decorations of a cube by smoothings, cobordisms, heights and
  places.
* `BarNatan.OrientedTangleDiagram.resolutionCube`: the cube of resolutions of an oriented tangle
  diagram.
-/

namespace BarNatan

/-- The string `ξ` of `0`, `1` and `⋆`, written `some false`, `some true` and `none`, has exactly
one `⋆`: it has a `⋆` at some coordinate `j` and at no other coordinate.  Such a string is the
label of an edge of the cube `{0, 1}ⁿ`. -/
def IsEdgeLabel {n : ℕ} (ξ : Fin n → Option Bool) : Prop :=
  ∃ j, ξ j = none ∧ ∀ i, ξ i = none → i = j

instance IsEdgeLabel.instDecidable {n : ℕ} (ξ : Fin n → Option Bool) :
    Decidable (IsEdgeLabel ξ) := by
  delta IsEdgeLabel
  infer_instance

/-- The edges of the cube `{0, 1}ⁿ`, given by their labels: the strings of `0`, `1` and `⋆` of
length `n` with exactly one `⋆`.  The two ends of an edge agree with its label in every coordinate
except that of the `⋆`, which is the coordinate that changes along the edge. -/
def CubeEdge (n : ℕ) : Type :=
  {ξ : Fin n → Option Bool // IsEdgeLabel ξ}

namespace CubeEdge

variable {n : ℕ}

/-- The label of an edge of the cube. -/
def label (e : CubeEdge n) : Fin n → Option Bool :=
  Subtype.val e

/-- The label of an edge has exactly one `⋆`. -/
theorem isEdgeLabel (e : CubeEdge n) : IsEdgeLabel e.label :=
  Subtype.property e

/-- The initial vertex of an edge of the cube: its label with the `⋆` read as `0`. -/
def initial (e : CubeEdge n) : Fin n → Bool :=
  fun c => (e.label c).getD false

/-- The terminal vertex of an edge of the cube: its label with the `⋆` read as `1`. -/
def terminal (e : CubeEdge n) : Fin n → Bool :=
  fun c => (e.label c).getD true

end CubeEdge

/-- The decorations of a cube of dimension `n` by smoothings and cobordisms, for pictures with
`k` ends: a smoothing at every vertex of the cube `{0, 1}ⁿ`, a cobordism along every edge, from
the smoothing at its initial vertex to the smoothing at its terminal vertex, and for every vertex
a height and a place on a line, in this order. -/
def ResolutionCube (k n : ℕ) : Type 1 :=
  Σ' smoothing : (Fin n → Bool) → Smoothing k,
    (∀ e : CubeEdge n, Cobordism (smoothing e.initial) (smoothing e.terminal)) ×
      ((Fin n → Bool) → ℕ) × ((Fin n → Bool) → ℤ)

namespace ResolutionCube

variable {k n : ℕ}

/-- The smoothing at a vertex of a decorated cube. -/
def smoothing (Q : ResolutionCube k n) : (Fin n → Bool) → Smoothing k :=
  Q.1

/-- The cobordism along an edge of a decorated cube. -/
def cob (Q : ResolutionCube k n) (e : CubeEdge n) :
    Cobordism (Q.smoothing e.initial) (Q.smoothing e.terminal) :=
  Q.2.1 e

/-- The height of a vertex of a decorated cube. -/
def height (Q : ResolutionCube k n) : (Fin n → Bool) → ℕ :=
  Q.2.2.1

/-- The place on the line of a vertex of a decorated cube. -/
def position (Q : ResolutionCube k n) : (Fin n → Bool) → ℤ :=
  Q.2.2.2

end ResolutionCube

/-- The cube of resolutions of an oriented tangle diagram `T` with `n` crossings, numbered from
`0` to `n - 1`: the cube `{0, 1}ⁿ` with the following decorations, listed in this order.

* A vertex `v` gives to every crossing its `0`-smoothing or its `1`-smoothing, and carries the
  smoothing of `T` obtained by smoothing all the crossings as `v` says, a picture without
  crossings.
* An edge is labelled by a string of `0`, `1` and `⋆` with a single `⋆`, at the coordinate that
  changes from `0` to `1` along the edge.  Its initial vertex has `0` at that coordinate and its
  terminal vertex has `1`.  The edge carries the cobordism from the smoothing at its initial
  vertex to the smoothing at its terminal vertex which is the saddle from the `0`-smoothing to the
  `1`-smoothing in the cylinder over a small disk around the crossing of the `⋆`, and the product
  cobordism elsewhere; it contains the vertical lines over the ends of the diagram.
* The height of a vertex is the number of its coordinates equal to `1`.
* A vertex of height `r` is placed at the point `r - n₋` of a line, where `n₋` is the number of
  negative crossings of `T`.

See more: rasmussen-slice-genus p.2
See more: bar-natan-tangles-cobordisms p.6
See more: rasmussen-slice-genus p.2
See more: bar-natan-tangles-cobordisms p.6
Convention: a vertex is a function on the crossings, `true` for `1`; an edge is its label, `none` for `⋆`; the surfaces are the records of `BarNatan.Cobordism`, taken up to homeomorphism fixing the boundary; a link diagram is a tangle diagram without ends. -/
def OrientedTangleDiagram.resolutionCube {s : List Bool} (T : OrientedTangleDiagram s) :
    ResolutionCube s.length T.numCrossings :=
  ⟨T.smoothing, fun e => T.cubeCob e.initial e.terminal,
    fun v => (Finset.univ.filter fun c => v c = true).card,
    fun v => ((Finset.univ.filter fun c => v c = true).card : ℤ) - T.numNegative⟩

end BarNatan
