/-
The faces of the children of a cut stage drawn in the cover of the parent.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildPlace
import Canon.Lemmas.Manifold3.Pattern.CutRegionSymmetry

/-!
# Drawing the new faces of a cut region

The faces of the children of a cut stage are drawn in the cover of the parent: a kept face where
its parent is, two kept faces joined as their parents are, a new face on the lifted surface of its
edge, at a point or along a whole lifted new side, and its links on that surface.  A drawing is
good when these places and links cut the boundary of each lifted piece into cells and non-compact
cusp components, follow the traces after the cut or avoid them, and have the new vertices and
traces inside the surface.

## Main definitions

* `Manifold3.Pattern.CutRegion.vertexAt`, `Manifold3.Pattern.CutRegion.graphAt`: the children.
* `Manifold3.Pattern.Stage.childPlace`, `Manifold3.Pattern.Stage.childLink`: the drawing.
* `Manifold3.Pattern.Cut.Placing`: a good drawing of the new faces.

This file contains auxiliary definitions only.
-/

noncomputable section

open Set TopManifold
open scoped Pointwise

namespace Manifold3.Pattern

/-- The vertex of a face of the children of a cut region. -/
def CutRegion.vertexAt {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
    [MulAction G V] [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L) :
    σ.Kept ⊕ S.New → V :=
  Sum.elim (fun k => k.1.1) fun n => (S.newEdge n).1

/-- The faces of the child of a cut region at a vertex. -/
abbrev CutRegion.FaceAt {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
    [MulAction G V] [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L) (v : V) : Type :=
  {a // S.vertexAt a = v}

/-- Adjacency of the faces of the child at a vertex. -/
abbrev CutRegion.graphAt {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
    [MulAction G V] [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L) (v : V) :
    SimpleGraph (S.FaceAt v) :=
  S.newFaces.childAdj.comap Subtype.val

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F}

/-- The place of a child face in the cover of the parent, from the places of the new ones. -/
def Stage.childPlace (st : Stage m p G D) {V L : Type} [MulAction G V] [MulAction G L]
    {σ : Skeleton G D V} {S : CutRegion σ L} (place : S.New → Set W) : σ.Kept ⊕ S.New → Set W :=
  Sum.elim (fun k => st.place k.1.2) place

/-- The link of two child faces in the cover of the parent, from the links at the new ones. -/
def Stage.childLink (st : Stage m p G D) {V L : Type} [MulAction G V] [MulAction G L]
    {σ : Skeleton G D V} {S : CutRegion σ L}
    (link : σ.Kept ⊕ S.New → σ.Kept ⊕ S.New → Set W) :
    σ.Kept ⊕ S.New → σ.Kept ⊕ S.New → Set W
  | .inl k, .inl k' => st.link k.1.2 k'.1.2
  | a, b => link a b

variable [T2Space X] [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace W] (c : Cut m m') (hp : Canon.IsUniversalCover p) (w₀ : W)

/-- The lifted piece of a vertex: the universal cover of a component of the cut space. -/
abbrev Cut.LiftedPiece (v : Canon.Piece (p w₀) c.C.surfaceᶜ) : Type :=
  ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})

variable [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)] {L : Type} [MulAction G L]
  {σ : Skeleton G D (Canon.Piece (p w₀) c.C.surfaceᶜ)} (st : Stage m p G D) (S : CutRegion σ L)

/-- A good drawing of the new faces of a cut region: places and links on the lifted surfaces. -/
structure Cut.Placing where
  /-- The place of a new face. -/
  place : S.New → Set W
  /-- The link of two child faces one of which is new. -/
  link : σ.Kept ⊕ S.New → σ.Kept ⊕ S.New → Set W
  /-- Places move with the group. -/
  place_smul : ∀ (g : G) n, place (g • n) = st.deck g • place n
  /-- A place is a point or a lifted new side. -/
  place_cases : ∀ n, (∃ w, place n = {w}) ∨ ∃ w ∈ p ⁻¹' c.newSides,
    place n = connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w
  /-- It is on the lifted surface of the edge. -/
  place_subset : ∀ n, ∃ e : Canon.Piece (p w₀) c.C.surface, place n ⊆ hp.pieceSet w₀ e ∧
    (S.newEdge n = (c.C.minus e, c.C.plus e) ∨ S.newEdge n = (c.C.plus e, c.C.minus e))
  /-- A new face has its own place at its vertex. -/
  disjoint_place : ∀ a n, S.vertexAt a = (S.newEdge n).1 → a ≠ .inr n →
    Disjoint (st.childPlace place a) (place n)
  /-- Every lifted new side in the region of a vertex is the place of a new face there. -/
  exists_side : ∀ v, ∀ w ∈ p ⁻¹' c.newSides ∩ c.C.region hp w₀ v, ∃ n, (S.newEdge n).1 = v ∧
    place n = connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w
  /-- Of a new face and a neighbour one has a point as its place. -/
  adj_point : ∀ a n, S.newFaces.childAdj.Adj a (.inr n) →
    (∃ w, st.childPlace place a = {w}) ∨ ∃ w, place n = {w}
  /-- They are never both at vertices of the child. -/
  adj_vertices : ∀ a n, S.newFaces.childAdj.Adj a (.inr n) → ∀ v, (S.newEdge n).1 = v →
    Disjoint {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a}
        {y | y.1.1.1 ∈ m'.vertices} ∨
      Disjoint {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ place n} {y | y.1.1.1 ∈ m'.vertices}
  /-- Links move with the group. -/
  link_smul : ∀ (g : G) a b, link (Sum.map (g • ·) (g • ·) a) (Sum.map (g • ·) (g • ·) b) =
    st.deck g • link a b
  /-- A link has no direction. -/
  link_comm : ∀ a b, link a b = link b a
  /-- The link at a new face is an arc from the one place to the other. -/
  link_arc : ∀ a n, S.newFaces.childAdj.Adj a (.inr n) → ∃ f : unitInterval → W, Continuous f ∧
    Function.Injective f ∧ range f = link a (.inr n) ∧ f ⁻¹' st.childPlace place a = {0} ∧
      f ⁻¹' place n = {1}
  /-- It is on the lifted surface of the edge. -/
  link_subset : ∀ a n, S.newFaces.childAdj.Adj a (.inr n) →
    link a (.inr n) ⊆ p ⁻¹' c.C.surface ∩ c.C.region hp w₀ (S.newEdge n).1
  /-- A link and a place of one child, one of the three faces new, meet only at the ends. -/
  disjoint_link_place : ∀ a b d, S.newFaces.childAdj.Adj a b → S.vertexAt d = S.vertexAt a →
    (a.isRight ∨ b.isRight ∨ d.isRight) →
    Disjoint (st.childLink link a b \ (st.childPlace place a ∪ st.childPlace place b))
      (st.childPlace place d)
  /-- Two links of one child, one at a new face, meet only at the ends. -/
  disjoint_link : ∀ a b a' b', S.newFaces.childAdj.Adj a b → S.newFaces.childAdj.Adj a' b' →
    S.vertexAt a = S.vertexAt a' → s(a, b) ≠ s(a', b') →
    (a.isRight ∨ b.isRight ∨ a'.isRight ∨ b'.isRight) →
    Disjoint (st.childLink link a b \ (st.childPlace place a ∪ st.childPlace place b))
      (st.childLink link a' b' \ (st.childPlace place a' ∪ st.childPlace place b'))
  /-- A link at a new face follows the traces of the child or avoids them. -/
  link_trace : ∀ a n, S.newFaces.childAdj.Adj a (.inr n) → ∀ v, (S.newEdge n).1 = v →
    {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ link a (.inr n)} ⊆ {y | y.1.1.1 ∈ m'.traces} ∨
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ link a (.inr n)} ∩ {y | y.1.1.1 ∈ m'.traces} ⊆
        {y | y.1.1.2 ∈ st.childPlace place a ∪ place n}
  /-- It follows them if both places meet them. -/
  link_trace_full : ∀ a n, S.newFaces.childAdj.Adj a (.inr n) → ∀ v, (S.newEdge n).1 = v →
    (∃ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ st.childPlace place a ∧ y.1.1.1 ∈ m'.traces) →
    (∃ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ place n ∧ y.1.1.1 ∈ m'.traces) →
    {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ link a (.inr n)} ⊆ {y | y.1.1.1 ∈ m'.traces}
  /-- On the traces it has vertices only at the places. -/
  link_vertices : ∀ a n, S.newFaces.childAdj.Adj a (.inr n) → ∀ v, (S.newEdge n).1 = v →
    {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ link a (.inr n)} ∩
        {y | y.1.1.1 ∈ m'.traces ∧ y.1.1.1 ∈ m'.vertices} ⊆
      {y | y.1.1.2 ∈ st.childPlace place a ∪ place n}
  /-- The vertices inside the surface are places of new faces. -/
  vertices_cover : ∀ v, ∀ y : c.LiftedPiece hp w₀ v, y.1.1.1 ∈ m'.vertices →
    p y.1.1.2 ∈ c.C.surface \ boundary 3 X →
    ∃ n, (S.newEdge n).1 = v ∧ y.1.1.2 ∈ place n
  /-- The traces inside the surface are in places and links of new faces. -/
  trace_cover : ∀ v, ∀ y : c.LiftedPiece hp w₀ v, y.1.1.1 ∈ m'.traces →
    p y.1.1.2 ∈ c.C.surface \ boundary 3 X →
    (∃ n, (S.newEdge n).1 = v ∧ y.1.1.2 ∈ place n) ∨
      ∃ a n, S.newFaces.childAdj.Adj a (.inr n) ∧ (S.newEdge n).1 = v ∧
        {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ link a (.inr n)} ⊆ {z | z.1.1.1 ∈ m'.traces} ∧
        y.1.1.2 ∈ link a (.inr n)
  /-- A part off the traces inside the surface has an ideal vertex that shares no side. -/
  spare : ∀ v, ∀ y : c.LiftedPiece hp w₀ v, p y.1.1.2 ∈ m.patterned ∪ c.C.surface →
    y.1.1.1 ∉ m'.traces →
    (∀ z ∈ connectedComponentIn {z : c.LiftedPiece hp w₀ v |
        p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} y,
      p z.1.1.2 ∈ c.C.surface) →
    ∃ a b c' d : S.FaceAt v,
      IsIsolated (S.graphAt v) a b c' d ∧
      ∀ u, u = a ∨ u = b ∨ u = c' ∨ u = d →
        {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ st.childPlace place u.1} ⊆
          connectedComponentIn {z : c.LiftedPiece hp w₀ v |
            p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} y
  /-- A square with a new face is in one part off the traces or lies about a cusp. -/
  square_cases : ∀ v, ∀ a b c' d : S.FaceAt v,
    IsSquare (S.graphAt v) a b c' d →
    (a.1.isRight ∨ b.1.isRight ∨ c'.1.isRight ∨ d.1.isRight) →
    (∃ y, ∀ u, u = a ∨ u = b ∨ u = c' ∨ u = d →
      {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ st.childPlace place u.1} ⊆
        connectedComponentIn {z : c.LiftedPiece hp w₀ v |
          p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} y) ∨
    ∃ w,
      (st.childPlace place a.1 ∪ st.childPlace place c'.1 ⊆
          p ⁻¹' (m.sides ∪ c.newSides) ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
        Disjoint {z : c.LiftedPiece hp w₀ v |
            z.1.1.2 ∈ st.childPlace place b.1 ∪ st.childPlace place d.1}
          {z | z.1.1.1 ∈ m'.traces}) ∨
      (st.childPlace place b.1 ∪ st.childPlace place d.1 ⊆
          p ⁻¹' (m.sides ∪ c.newSides) ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
        Disjoint {z : c.LiftedPiece hp w₀ v |
            z.1.1.2 ∈ st.childPlace place a.1 ∪ st.childPlace place c'.1}
          {z | z.1.1.1 ∈ m'.traces})
  /-- A region of a child is that of a cell or a non-compact lifted cusp component. -/
  region_cases : ∀ v, ∀ R ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1)
      (S.graphAt v)
      (fun a : S.FaceAt v => {y | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}),
    (∃ s, IsCell (S.graphAt v) s ∧
      IsCellRegion (S.graphAt v)
        (fun a : S.FaceAt v => {y | y.1.1.2 ∈ st.childPlace place a.1})
        (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) s R) ∨
      ∃ y ∈ (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.cusp,
        ¬ IsCompact (connectedComponentIn
          ((fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.cusp) y) ∧
        R = connectedComponentIn ((fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.cusp) y \
          web (S.graphAt v)
            (fun a : S.FaceAt v => {y | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ
  /-- Each cell of a child has one region. -/
  cell_region : ∀ v, ∀ s : Set (S.FaceAt v),
    IsCell (S.graphAt v) s →
    ∃! R, R ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1)
        (S.graphAt v)
        (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
        (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) ∧
      IsCellRegion (S.graphAt v)
        (fun a : S.FaceAt v => {y | y.1.1.2 ∈ st.childPlace place a.1})
        (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) s R

end Manifold3.Pattern

end
