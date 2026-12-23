/-
Graph claspers in 3-manifolds, the framed links associated with them and surgery along them,
after Habiro, Claspers and finite type invariants of links, §2, §3.1 and §8.2.
-/
import Canon.Manifold.Orientation
import Canon.Clasper.FramedSurgery
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Graph claspers

A clasper for a link `γ` in an oriented 3-manifold `M` is a compact surface embedded in the
interior of `M`, cut into constituents (leaves, disk-leaves, nodes, boxes) and edges, which
encodes a framed link in a neighbourhood of the surface; surgery on the clasper is surgery on
that framed link.  A graph clasper is a clasper without boxes.  Only graph claspers are treated
here; tree claspers are graph claspers.

The surface is described by sets, and its shape by an atlas of star charts: for each
constituent an orientation-preserving smooth map into `M` of a standard open subset of `ℝ × ℂ`,
a thickened disc together with the thickened bands that leave it.  A point `(h, ζ)` of `ℝ × ℂ`
has height `h` over the point `ζ` of the plane of the standard surface.  The framed link is
written down once, in the standard model.

## Surgery and tameness

Surgery on a clasper replaces solid tori around the components of its framed link by solid tori
glued in another way.  The manifold so obtained is the union of two open pieces, the complement
of the framed link and the new open solid tori.  It is not built here as a quotient: the relation
`Clasper.IsFramedSurgery` of `Canon.Clasper.FramedSurgery` says of an oriented manifold `M'`, of
a map `f` from `M` to `M'` and of maps `ν x` of solid tori into `M'` that `f` on the complement
of the framed link and the `ν x` on the new solid tori are embeddings with disjoint images
covering `M'`, matching along the punctured tubes through the gluing, which exchanges the two
angular coordinates.  So `f` with the maps `ν x` is a bijective local diffeomorphism from the
reglued manifold onto `M'`, and `M'` is the result of the surgery.

A clasper is tame when the result of surgery on it is the manifold `M` again, by a diffeomorphism
which is the identity away from the clasper.  `Clasper.GraphClasper.IsSurgeryMap` asks this of a
map `f : M → M`: the manifold `M` itself, with `f` and some new solid tori, is the result of the
surgery, and `f` is the identity outside a compact part of the neighbourhood of the clasper
covered by the star charts.  The image under `f` of a link disjoint from the framed link is then
the result of surgery on the clasper from that link.

## Main definitions

* `Clasper.GraphClasper o γ`: graph claspers for the set `γ` in the oriented manifold `(M, o)`.
* `Clasper.GraphClasper.carrier`: the underlying surface.
* `Clasper.GraphClasper.IsSurgeryTube`: tubes around the framed link associated with a graph
  clasper, inside the neighbourhood of it covered by an atlas of star charts.
* `Clasper.GraphClasper.IsSurgeryMap`: tameness; a map realising surgery on the clasper as an
  operation inside `M`.
* `Clasper.GraphClasper.IsTree`, `IsAdmissible`, `IsStrict`, `IsSimple`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The direction `e^{2πi·k/3}` of the `k`-th of the three slots at which bands leave the
standard disc. -/
def slotDir (k : Fin 3) : ℂ :=
  Complex.exp ((2 * Real.pi * ((k : ℕ) : ℝ) / 3 : ℝ) * Complex.I)

/-- The rotation of the standard model about the vertical axis which carries slot `0` to slot
`k`. -/
def slotRot (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, slotDir k * p.2)

/-- The standard disc: the closed disc of radius `29/10` in the plane of height `0`, cut off
along the three chords at distance `2` from the centre in the directions of the slots.  The
chords have length `21/5`; along them the bands are attached. -/
def stdDisc : Set (ℝ × ℂ) :=
  {p | p.1 = 0 ∧ ‖p.2‖ ≤ 29 / 10 ∧ ∀ k : Fin 3, ((starRingEnd ℂ) (slotDir k) * p.2).re ≤ 2}

/-- The standard annulus: the standard disc without the open disc of radius `1/2`. -/
def stdAnnulus : Set (ℝ × ℂ) := {p | p ∈ stdDisc ∧ 1 / 2 ≤ ‖p.2‖}

/-- The standard band at slot `0`: the rectangle `2 ≤ Re ζ ≤ 16/5`, `|Im ζ| ≤ 21/10` in the
plane of height `0`.  Its two short sides `Re ζ = 2` and `Re ζ = 16/5` are a chord of the
standard disc and a chord of the copy of the standard disc centred at `26/5`. -/
def stdBand : Set (ℝ × ℂ) :=
  {p | p.1 = 0 ∧ 2 ≤ p.2.re ∧ p.2.re ≤ 16 / 5 ∧ |p.2.im| ≤ 21 / 10}

/-- The open box `|h| < 1`, `0 < Re ζ < 7/2`, `|Im ζ| < 11/5` around the standard band and the
part of the standard disc next to it. -/
def stdStrip : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ 0 < p.2.re ∧ p.2.re < 7 / 2 ∧ |p.2.im| < 11 / 5}

/-- The open box `|h| < 1`, `17/10 < Re ζ < 7/2`, `|Im ζ| < 11/5` around the standard band; on
it the charts at the two ends of an edge overlap. -/
def stdOverlap : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ 17 / 10 < p.2.re ∧ p.2.re < 7 / 2 ∧ |p.2.im| < 11 / 5}

/-- The two symmetries of the box around the standard band that exchange its ends and preserve
the orientation of `ℝ × ℂ`: the half turn `(h, ζ) ↦ (h, 26/5 - ζ)` about the vertical axis
through the midpoint of the band (for `false`), which keeps the upper side of the band up, and
the half turn `(h, ζ) ↦ (-h, 26/5 - conj ζ)` about the horizontal axis across the band (for
`true`), which turns the band over. -/
def stdFlip (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  if b then (-p.1, 26 / 5 - (starRingEnd ℂ) p.2) else (p.1, 26 / 5 - p.2)

/-- The domain of the star chart of a disk-leaf: the points of height less than `1` in absolute
value over the open disc of radius `3`, together with the box around the band at slot `0`. -/
def diskLeafDomain : Set (ℝ × ℂ) := {p | |p.1| < 1 ∧ ‖p.2‖ < 3} ∪ stdStrip

/-- The domain of the star chart of a leaf: that of a disk-leaf without the closed cylinder of
radius `2/5` about the vertical axis, which runs through the hole of the standard annulus. -/
def leafDomain : Set (ℝ × ℂ) := {p | p ∈ diskLeafDomain ∧ 2 / 5 < ‖p.2‖}

/-- The domain of the star chart of a node: the points of height less than `1` in absolute
value over the open disc of radius `3`, together with the boxes around the bands at the three
slots. -/
def nodeDomain : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ ‖p.2‖ < 3} ∪ ⋃ k : Fin 3, slotRot k '' stdStrip

/-- The standard solid torus at slot `0`, parametrised by `(t, w)` with `t` modulo `2π`: its
core `w = 0` is the curve `t ↦ (-sin (3t) / 4, 1 + 2 e^{it})`, a circle of radius `2` about the
point `1` whose height oscillates three times, and `w` moves the point by `Re w / 20` outwards
along the radius of the circle and by `Im w / 20` downwards. -/
def stdTube (x : ℝ × ℂ) : ℝ × ℂ :=
  (-(Real.sin (3 * x.1) / 4) - x.2.im / 20,
    1 + ((2 + x.2.re / 20 : ℝ) : ℂ) * Complex.exp ((x.1 : ℂ) * Complex.I))

/-- The domain of the star chart of a constituent, according to its kind. -/
def chartDomain {nl nd nn : ℕ} : Fin nl ⊕ Fin nd ⊕ Fin nn → Set (ℝ × ℂ) :=
  Sum.elim (fun _ => leafDomain) (Sum.elim (fun _ => diskLeafDomain) (fun _ => nodeDomain))

/-- The constituent at which a place for an end of an edge lies: a leaf and a disk-leaf have one
place each, a node has three. -/
def endConstituent {nl nd nn : ℕ} :
    Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → Fin nl ⊕ Fin nd ⊕ Fin nn :=
  Sum.map id (Sum.map id Prod.fst)

/-- The slot of a place for an end of an edge: slot `0` at a leaf and at a disk-leaf, any of the
three slots at a node. -/
def endSlot {nl nd nn : ℕ} : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Prod.snd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The star charts `χ`, with the incidences `ends` and the twists `twist`, form an atlas of the
decomposed surface made of the sets `leaf l`, `diskLeaf d`, `node v`, `edge e` in the oriented
manifold `(M, o)`, in standard position with respect to the set `γ`.

* Every chart `χ c` is smooth on the domain of its kind, maps it into the interior of `M`, and
  preserves orientation at every point of it, `ℝ × ℂ` being oriented by the height followed by
  the counterclockwise orientation of the plane.
* A leaf is the image of the standard annulus, a disk-leaf and a node are images of the standard
  disc, and the edge with an end at a place `x` is the image, under the chart of the constituent
  at `x`, of the standard band at the slot of `x`.  The map `ends` matches the places with the
  ends `(e, false)`, `(e, true)` of the edges bijectively.
* Two points of chart domains have the same image only if they are the same point of the same
  chart, or if they lie in the boxes around the band of one edge `e`, seen from its two ends,
  and correspond under the symmetry `stdFlip (twist e)`; and in these cases they do have the
  same image.
* The charts of leaves and of nodes do not meet `γ`, and `γ` meets the chart of a disk-leaf in
  the vertical segments over finitely many points of the open disc of radius `1/2`. -/
def IsAtlas (o : Manifold.Orientation I M) (γ : Set M) {nl nd nn ne : ℕ} (leaf : Fin nl → Set M)
    (diskLeaf : Fin nd → Set M) (node : Fin nn → Set M) (edge : Fin ne → Set M)
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) : Prop :=
  (∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c) (chartDomain c)) ∧
  (∀ c, ∀ p ∈ chartDomain c, χ c p ∈ I.interior M ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (χ c) p) ∧
  (∀ l, leaf l = χ (Sum.inl l) '' stdAnnulus) ∧
  (∀ d, diskLeaf d = χ (Sum.inr (Sum.inl d)) '' stdDisc) ∧
  (∀ v, node v = χ (Sum.inr (Sum.inr v)) '' stdDisc) ∧
  (∀ x, edge (ends x).1 = χ (endConstituent x) '' (slotRot (endSlot x) '' stdBand)) ∧
  (∀ c c' p p', p ∈ chartDomain c → p' ∈ chartDomain c' →
    (χ c p = χ c' p' ↔ (c = c' ∧ p = p') ∨
      ∃ x y, x ≠ y ∧ (ends x).1 = (ends y).1 ∧ endConstituent x = c ∧ endConstituent y = c' ∧
        ∃ q ∈ stdOverlap, p = slotRot (endSlot x) q ∧
          p' = slotRot (endSlot y) (stdFlip (twist (ends x).1) q))) ∧
  (∀ l, ∀ p ∈ leafDomain, χ (Sum.inl l) p ∉ γ) ∧
  (∀ v, ∀ p ∈ nodeDomain, χ (Sum.inr (Sum.inr v)) p ∉ γ) ∧
  ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F

/-- A graph clasper for the set `γ` (in the source: a link) in the oriented manifold `(M, o)`: a
clasper without boxes, that is, a compact surface embedded in the interior of `M` and decomposed
into leaves, disk-leaves, nodes and edges.  The leaves are annuli, the disk-leaves and the nodes
are discs, and the edges are bands, each joining two constituents or one constituent with
itself; a leaf and a disk-leaf have one incident end of an edge, a node has three.  The leaves,
the nodes and the edges are disjoint from `γ`, and `γ` crosses the disk-leaves transversally,
in finitely many interior points.  By `Clasper.IsClasperSurface.exists_graphClasper` every compact
surface in `M` that is decomposed in this way is a graph clasper, once small notches have been cut
at the corners.  Conversely, the leaves, the disk-leaves and the nodes of a graph clasper are the
components of a compact set `A` and its edges those of a compact set `B`, each edge meeting `A` in
two disjoint arcs (`Checks.ClasperSurface.exists_decomposition`).  One end of an edge lies in each
leaf and in each disk-leaf, and three lie in each node (`Checks.ClasperSurface.exists_ends`).  The
union of all pieces is a compact surface with boundary
(`Checks.ClasperSurface.nonempty_chartedSpace_carrier`).

Convention: the constituents and the edges are numbered; the surface is not oriented, and the orientation of `M` enters only through the charts, which are needed for the associated framed link. 

The data are the numbers of constituents of each kind and of edges, and the pieces of the
surface, as sets.  The law `exists_atlas'` says that they fit together: there is an atlas of
star charts (`Clasper.IsAtlas`), an orientation-preserving smooth map for each constituent of a
thickening of the standard disc with its one or three bands, carrying the standard annulus,
disc and bands onto the pieces; the charts at the two ends of an edge agree on a thickening of
its band, and apart from this the charts are injective and disjoint; `γ` avoids the charts of
leaves and nodes and runs through the chart of a disk-leaf in vertical segments.

See more: habiro-claspers p.10 ; habiro-claspers p.67 -/
structure GraphClasper (o : Manifold.Orientation I M) (γ : Set M) where
  /-- The number of leaves. -/
  numLeaves : ℕ
  /-- The number of disk-leaves. -/
  numDiskLeaves : ℕ
  /-- The number of nodes. -/
  numNodes : ℕ
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The leaves, which are annuli. -/
  leaf : Fin numLeaves → Set M
  /-- The disk-leaves, which are discs. -/
  diskLeaf : Fin numDiskLeaves → Set M
  /-- The nodes, which are discs. -/
  node : Fin numNodes → Set M
  /-- The edges, which are bands. -/
  edge : Fin numEdges → Set M
  /-- The pieces fit together along some atlas of star charts. -/
  exists_atlas' : ∃ (ends : Fin numLeaves ⊕ Fin numDiskLeaves ⊕ Fin numNodes × Fin 3 ≃
      Fin numEdges × Bool) (twist : Fin numEdges → Bool)
      (χ : Fin numLeaves ⊕ Fin numDiskLeaves ⊕ Fin numNodes → ℝ × ℂ → M),
      IsAtlas o γ leaf diskLeaf node edge ends twist χ

namespace GraphClasper

variable {o : Manifold.Orientation I M} {γ : Set M}

/-- The underlying surface of a graph clasper: the union of its leaves, disk-leaves, nodes and
edges. It is the union of two compact sets whose components are the constituents and the edges:
`Checks.ClasperSurface.exists_decomposition`. It is a compact surface with boundary in the interior
of the manifold: `Checks.ClasperSurface.nonempty_chartedSpace_carrier`.

See more: habiro-claspers p.10 -/
def carrier (G : GraphClasper o γ) : Set M :=
  (⋃ l, G.leaf l) ∪ (⋃ d, G.diskLeaf d) ∪ (⋃ v, G.node v) ∪ ⋃ e, G.edge e

/-- The maps `κ (e, b) : ℝ × ℂ → M`, one for each end of each edge of the graph clasper `G`,
parametrise solid tori around the components of the framed link associated with `G`, and `N` is
an open neighbourhood of `G` that contains them.  The framed link of a clasper is unique up to
isotopy and numbering (`Clasper.GraphClasper.IsSurgeryTube.exists_push`), and the clasps of the
other sense generate the same `C_k`-equivalence (`Checks.MirrorTubes.cEquivalent_iff_eqvGen_mirror`)
and the same filtration of the homology spheres (`Checks.MirrorTubes.yFiltration_eq_span_mirror`).

Convention: the sense of the clasps and of the Borromean rings, given by figures in the source, is fixed by the heights in `Clasper.stdTube`: at a node the core of slot `k` passes over that of slot `k + 1`; a core passes over the other core of its edge on its way out along the band, under it on its way back. So the two cores of an untwisted edge, both counterclockwise in the surface, link `-1` times (`Clasper.modelLinking_stdTube_stdFlip`). The signs in papers that follow these definitions (Cheptea–Habiro–Massuyeau) belong to `1`: the clasps of the source are probably the mirror images of these, and surgery on one given clasper may differ. A further half twist in an edge exchanges the two senses, so moves and relations that allow all claspers are the same.

The framed link is obtained by replacing each disk-leaf by a leaf around its boundary and each
node by three leaves forming Borromean rings, and then each edge, which now joins two leaves,
by two knots: each runs once around one of the two leaves and along the edge up to its middle,
where the two are clasped together; the framings are those of the surface.  In full: for some
atlas of star charts of `G`, the set `N` is the union of the images of the chart domains, and for
each place `x` of an end the map `κ (ends x)` agrees on the solid torus `‖w‖ ≤ 1` with the chart
of the constituent at `x` composed with the standard solid torus `Clasper.stdTube` at the slot of
`x`.  The core of `κ (e, b)` is the knot, and the parallel `t ↦ κ (e, b) (t, 1)` is its framing.
The mirror choice of the clasps and of the Borromean rings amounts to reversing the orientation
of `M`.

See more: habiro-claspers p.8 ; habiro-claspers p.11 -/
def IsSurgeryTube (G : GraphClasper o γ) (N : Set M)
    (κ : Fin G.numEdges × Bool → ℝ × ℂ → M) : Prop :=
  ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
    IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
    N = ⋃ c, χ c '' chartDomain c ∧
    ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))

/-- The map `f : M → M` realises surgery on the graph clasper `G` inside `M`: the clasper is
**tame**, and `f` undoes the surgery on the complement of its framed link.  These maps are the
inverses of the orientation-preserving diffeomorphisms from `M` to the surgered manifold that are
the identity away from the clasper, by `Clasper.GraphClasper.isSurgeryMap_iff_exists_diffeomorph`.
The image of a link disjoint from `G` under such a map does not depend on the map, up to equivalence
of links (`Clasper.Link.IsSurgery.equivalent`), and every strict tree clasper has such a map
(`Clasper.GraphClasper.IsTree.exists_isSurgeryMap_of_isStrict`).

Convention: a predicate on the map, tameness being its existence: `f` is the inverse of the source's `Φ : M → M^G` on the complement of the framed link, with `M^G` presented by `Clasper.IsFramedSurgery` on `M` itself; the handlebodies `V` are the neighbourhood `N` covered by star charts. 

A clasper is tame when the result of surgery on it, performed in a regular neighbourhood of the
clasper, is carried back to the manifold by an orientation-preserving diffeomorphism which is
the identity outside that neighbourhood.  Here: for some neighbourhood `N` of `G` and solid
tori `κ` around the associated framed link as in `IsSurgeryTube`,

* the oriented manifold `(M, o)` itself is the result of surgery along the solid tori `κ x`,
  presented by `f` and by some new solid tori `ν x` in `M` (`Clasper.IsFramedSurgery`); so `f`
  on the complement of the framed link and the `ν x` on the new solid tori make up a
  diffeomorphism of the surgered manifold with `M`, the inverse of the one of the source;
* `f` is the identity outside a compact subset of `N`.

The image under `f` of a link disjoint from the framed link is the result of surgery on `G`
from that link.  A graph clasper is tame when some map realises surgery on it.

See more: habiro-claspers p.12 -/
def IsSurgeryMap (G : GraphClasper o γ) (f : M → M) : Prop :=
  ∃ (N : Set M) (κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M),
    G.IsSurgeryTube N κ ∧ (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧
    IsFramedSurgery o κ o f ν

-- The conditions on the map and on the new solid tori are those of `Clasper.IsFramedSurgery`:
-- the map embeds the complement of the cores of the tubes, smoothly and preserving orientation,
-- and each new solid torus is glued in with its meridians along the parallels of the old one.
















/-- A graph clasper is a tree clasper if it is connected and the union of its nodes and edges is
simply connected. So its graph, with the leaves, disk-leaves and nodes as vertices, is a tree, and a
clasper with such a graph is a tree clasper, by the theorem `Checks.ClasperTree.isTree_iff`.

See more: habiro-claspers p.18 -/
def IsTree (G : GraphClasper o γ) : Prop :=
  IsConnected G.carrier ∧ SimplyConnectedSpace ↥((⋃ v, G.node v) ∪ ⋃ e, G.edge e)

/-- A graph clasper is admissible if each of its components, that is each connected component of
the underlying surface, contains at least one disk-leaf. So each component has a disk-leaf among its
vertices in the graph of the clasper: `Checks.ClasperAdmissible.isAdmissible_iff`. For a connected
clasper, such as a tree clasper, this means that it has a disk-leaf
(`Clasper.GraphClasper.isAdmissible_iff_numDiskLeaves_pos`).

See more: habiro-claspers p.67 ; habiro-claspers p.18 -/
def IsAdmissible (G : GraphClasper o γ) : Prop :=
  ∀ x ∈ G.carrier, ∃ d, G.diskLeaf d ⊆ connectedComponentIn G.carrier x

/-- A graph clasper is strict if it is admissible and has no leaves. The surface of a strict tree
clasper is a disc: `Checks.StrictTreeDisc.nonempty_homeomorph_disc`.

See more: habiro-claspers p.67 ; habiro-claspers p.18 -/
def IsStrict (G : GraphClasper o γ) : Prop :=
  G.IsAdmissible ∧ G.numLeaves = 0

/-- A graph clasper for `γ` is simple if each of its disk-leaves meets `γ` in exactly one point.
This holds exactly if the clasper has star charts in which `γ` is the axis of every disk-leaf
(`Clasper.GraphClasper.isSimple_iff_exists_isAtlas`).

See more: habiro-claspers p.67 ; habiro-claspers p.18 ; habiro-claspers p.11 -/
def IsSimple (G : GraphClasper o γ) : Prop :=
  ∀ d, ∃ x, G.diskLeaf d ∩ γ = {x}

end GraphClasper

end Clasper
