/-
Iterated subdivision of a region with its symmetries.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Colouring
import Canon.Lemmas.Combinatorics.FinePattern.Trace

/-!
# Regions and their iterated subdivisions

A region is what a triangulation of a new surface gives in a universal cover: a complex, its
boundary lines, a group acting on both, a finite invariant colouring and traces of later surfaces.
Subdividing gives a region again, so a pattern can be made as fine as the patterns it is attached
to require.

## Main definitions and results

* `FinePattern.Region`, `FinePattern.Region.subdivide`, `FinePattern.Region.iterate`.
* `FinePattern.Region.isConvexBoundary_subdivide`, `FinePattern.Region.isConvexSet_subdivide`.
-/

universe u w z

namespace FinePattern

/-- A triangulated region in a universal cover, with boundary, symmetries, colours and traces. -/
structure Region (π : Type z) [Group π] (ι : Type) where
  /-- The vertices. -/
  Vert : Type u
  /-- Equality of vertices is decidable. -/
  decEq : DecidableEq Vert
  /-- The simplices of two and three vertices. -/
  faces : Set (Finset Vert)
  /-- The positions along the boundary. -/
  Pos : Type w
  /-- The successor along the boundary. -/
  next : Equiv.Perm Pos
  /-- The vertex at a position. -/
  bd : Pos → Vert
  /-- The boundary consists of lines and of circles of at least three edges. -/
  isBoundary : IsBoundary faces bd next
  /-- The symmetries. -/
  act : π →* Equiv.Perm Vert
  /-- They preserve the complex. -/
  act_mem : ∀ g : π, ∀ s ∈ faces, s.image (act g) ∈ faces
  /-- Their action on positions. -/
  actPos : π →* Equiv.Perm Pos
  /-- It commutes with the successor. -/
  actPos_next : ∀ g x, actPos g (next x) = next (actPos g x)
  /-- It covers the action on vertices. -/
  bd_actPos : ∀ g x, bd (actPos g x) = act g (bd x)
  /-- No symmetry but `1` fixes a vertex. -/
  free : ∀ g a, act g a = a → g = 1
  /-- No symmetry has order two. -/
  eq_one_of_sq : ∀ g : π, g ^ 2 = 1 → g = 1
  /-- The colours. -/
  Colour : Type u
  /-- Equality of colours is decidable. -/
  decEqColour : DecidableEq Colour
  /-- There are finitely many colours. -/
  finite : Finite Colour
  /-- The colour of a vertex. -/
  colour : Vert → Colour
  /-- Colours are injective on simplices. -/
  colour_injOn : ∀ s ∈ faces, Set.InjOn colour (s : Set Vert)
  /-- Colours are invariant. -/
  colour_act : ∀ g a, colour (act g a) = colour a
  /-- The traces of later surfaces. -/
  traceEdges : ι → Set (Finset Vert)

namespace Region

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {π : Type z} [Group π] {ι : Type} (R : Region.{u, w, z} π ι)

/-- The adjacency graph of the dual pattern of the subdivided region. -/
abbrev graph : SimpleGraph (FineVertex R.faces) := fineGraph R.faces

/-- The trace vertices in the subdivided region. -/
abbrev traceSet (i : ι) : Set (FineVertex R.faces) := traceVertices (R.traceEdges i)

/-- The action on a subdivided region. -/
def fineAct : π →* Equiv.Perm (FineVertex R.faces) where
  toFun g := (fineHom R.act R.act_mem g).toEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- The action on doubled positions. -/
def actDouble : π →* Equiv.Perm (R.Pos × Bool) where
  toFun g := (R.actPos g).prodCongr (Equiv.refl Bool)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

/-- One subdivision of a region. -/
def subdivide : Region.{u, w, z} π ι where
  Vert := FineVertex R.faces
  decEq := inferInstance
  faces := cliques R.graph
  Pos := R.Pos × Bool
  next := doublePerm R.next
  bd := fineBoundary R.isBoundary
  isBoundary := (isInducedBoundary_fine R.isBoundary).toIsBoundary_cliques
  act := R.fineAct
  act_mem g := map_cliques (fineHom R.act R.act_mem g)
  actPos := R.actDouble
  actPos_next := by rintro g ⟨x, _ | _⟩ <;> simp [actDouble, R.actPos_next]
  bd_actPos := by
    rintro g ⟨x, _ | _⟩ <;> apply Subtype.ext <;>
      simp [fineBoundary, fineAct, actDouble, coe_fineHom_apply, Node.map, R.bd_actPos,
        ← R.actPos_next]
  free := fineHom_free R.act R.act_mem R.eq_one_of_sq R.free
  eq_one_of_sq := R.eq_one_of_sq
  Colour := Node R.Colour
  decEqColour := inferInstance
  finite := inferInstance
  colour := fineColour R.colour
  colour_injOn s hs x hx y hy e := by
    by_contra hne
    exact fineColour_ne R.colour R.colour_injOn (hs.2 hx hy hne) e
  colour_act := fineColour_invariant R.colour R.act R.act_mem R.colour_act
  traceEdges i := edgesWithin R.graph (R.traceSet i)

/-- Iterated subdivision. -/
def iterate : ℕ → Region.{u, w, z} π ι
  | 0 => R
  | n + 1 => (iterate n).subdivide

/-- The boundary of a subdivided region is convex in its graph. -/
theorem isConvexBoundary_subdivide :
    IsConvexBoundary R.subdivide.graph (fineBoundary R.subdivide.isBoundary)
      (doublePerm R.subdivide.next) :=
  isConvexBoundary_fine (isInducedBoundary_fine R.isBoundary)

/-- Traces in a subdivided region are convex in its graph. -/
theorem isConvexSet_subdivide (i : ι) :
    IsConvexSet R.subdivide.graph (R.subdivide.traceSet i) :=
  isConvexSet_trace fun _ _ _ ha hc hd => traceVertices_triangleFree ha hc hd

end Region

end FinePattern
