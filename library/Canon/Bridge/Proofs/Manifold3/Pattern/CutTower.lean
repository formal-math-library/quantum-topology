/-
Marked manifolds and towers of cuts down to balls.
-/
import Canon.Lemmas.Manifold3.Hierarchy.SplittingMap
import Canon.Manifold3.TopologicalHaken
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Canon.Other.Proofs.Manifold.Aspherical
import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Canon.Lemmas.Combinatorics.FinePattern.Orientation
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Topology.UnitInterval

/-!
# Towers of cuts with cusps and traces

The hierarchy for hyperbolisation is fixed before any pattern is chosen.  A marking of a manifold
records the part of its boundary that belongs to cusps, the sides of the cusps, and the graph of
the traces of all later surfaces with its vertices.  Cutting along a surface pulls the cusp part
back; circles of the rim inside it become new sides; the remaining graph is pulled back and the
traces on the surface are one set of edges of a triangulation, seen from both sides.

The surface meets every lifted component of the cusp part in at most one arc, which runs between
two different sides or misses sides and patterned part alike; it shares no deck transformation with
a lifted cusp component apart from it; a lifted cusp component that it crosses is cut into
rectangles; no piece is a product over the surface unless it keeps part
of a pattern; and on the rim there are vertices only at old ones and on new sides.

A marking also says which side of a traced arc is the left one, as one orientation of the boundary
does.  Off the copies of the surface this is pulled back; on them an orientation of the
triangulation of the surface says it, oppositely on the two copies, and agreeing along the rim with
the boundary beside it.

## Main definitions

* `Manifold3.Pattern.Marking`: cusp part, sides, traces, vertices and left sides.
* `Manifold3.Pattern.IsLeftRule`: an orientation of a cut surface fixes the left sides.
* `Manifold3.Pattern.Cut`: one cut of a marked manifold.
* `Manifold3.Pattern.HasCutTower`: cuts down to balls.

This file contains auxiliary definitions only.
-/

noncomputable section

open Set Topology TopManifold
open scoped Pointwise

namespace Manifold3.Pattern

/-- The data recorded on the boundary of a manifold along a hierarchy. -/
structure Marking (X : Type) where
  /-- The part of the boundary in the cusps. -/
  cusp : Set X
  /-- The curves on the frontier of the cusp part that carry faces. -/
  sides : Set X
  /-- The traces of the later surfaces. -/
  traces : Set X
  /-- The vertices of the traces. -/
  vertices : Set X
  /-- Pairs of an arc and a path that leaves its middle into the left side. -/
  left : Set ((unitInterval → X) × (unitInterval → X))

/-- The marking of a subset. -/
def Marking.restrict {X : Type} (m : Marking X) (Y : Set X) : Marking Y :=
  ⟨Subtype.val ⁻¹' m.cusp, Subtype.val ⁻¹' m.sides, Subtype.val ⁻¹' m.traces,
    Subtype.val ⁻¹' m.vertices, {σ | (Subtype.val ∘ σ.1, Subtype.val ∘ σ.2) ∈ m.left}⟩

variable {X : Type} [TopologicalSpace X]

/-- The patterned part of the boundary: the closure of what is outside the cusps. -/
def Marking.patterned (m : Marking X) : Set X := closure (boundary 3 X \ m.cusp)

/-- The points of a realised complex in the faces of a set. -/
def complexPart {ι : Type} [Fintype ι] {L : AbstractSimplicialComplex ι} (T : Set (Finset ι)) :
    Set L.stdRealization :=
  {x | ∃ s ∈ T, (x : ι → ℝ) ∈ AbstractSimplicialComplex.closedFace s}

/-- The middle of the unit interval. -/
def midTime : unitInterval := ⟨1 / 2, by norm_num⟩

open Classical in
/-- An orientation of the triangulation of a cut surface fixes the left sides: on the copy A a
path into a positive triangle is left of its first edge if that is traced and beside the rim the
old boundary is on the right of it; on the copy B the other way round. -/
def IsLeftRule {X X' ι : Type} [TopologicalSpace X] [TopologicalSpace X'] [Fintype ι]
    (left : Set ((unitInterval → X) × (unitInterval → X)))
    (left' : Set ((unitInterval → X') × (unitInterval → X'))) (q : X' → X) (A B : Set X')
    {L : AbstractSimplicialComplex ι} {S : Set X} (e : L.stdRealization ≃ₜ S)
    (R T : Set (Finset ι)) : Prop :=
  ∃ Pos : ι → ι → ι → Prop, FinePattern.IsOrientation L.faces Pos ∧
    (∀ i j k l, Pos i j k → Pos i j l → k = l) ∧
    ∀ i j k, Pos i j k → ∀ (side : Bool) (α : unitInterval → L.stdRealization)
      (α' γ : unitInterval → X'), Continuous α' → Continuous γ →
      (∀ t, (α t : ι → ℝ) ∈ AbstractSimplicialComplex.closedFace {i, j}) →
      StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, q (α' t) = (e (α t) : X)) →
      range α' ⊆ (if side then A else B) → γ 0 = α' midTime →
      (({i, j} : Finset ι) ∈ T →
        (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
          γ t ∈ (if side then A else B) ∧ ∃ z : L.stdRealization, q (γ t) = (e z : X) ∧
            (z : ι → ℝ) ∈ AbstractSimplicialComplex.closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) →
        ((α', γ) ∈ left' ↔ side) ∧ ((α' ∘ unitInterval.symm, γ) ∈ left' ↔ side = false)) ∧
      (({i, j} : Finset ι) ∈ R → range γ ⊆ boundary 3 X' →
        (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → γ t ∉ A ∪ B) →
        ((q ∘ α', q ∘ γ) ∈ left ↔ side = false) ∧
          ((q ∘ α' ∘ unitInterval.symm, q ∘ γ) ∈ left ↔ side))

/-- A cut of a marked manifold along a system of surfaces. -/
structure Cut (m : Marking X) {X' : Type} [TopologicalSpace X'] (m' : Marking X') where
  /-- The surface with a collar. -/
  C : Canon.TwoSidedCut X
  /-- The map that glues the two copies. -/
  q : X' → X
  /-- The copy on the minus side. -/
  A : Set X'
  /-- The copy on the plus side. -/
  B : Set X'
  /-- The map splits along the surface. -/
  splitting : IsSplitting q C.surface A B
  /-- The cut space is a manifold. -/
  isManifold : IsTopologicalManifold 3 X'
  /-- The surface is admitted. -/
  witness : IsTopologicalHaken.IsWitness C.surface
  /-- Each component reaches the boundary. -/
  meets_boundary : ∀ x ∈ C.surface, (connectedComponentIn C.surface x ∩ boundary 3 X).Nonempty
  /-- It is π₁-injective. -/
  injective : IsPi1Injective C.surface
  /-- The cusp part is closed in the boundary. -/
  isClosed_cusp : IsClosed m.cusp
  /-- It lies in the boundary. -/
  cusp_subset : m.cusp ⊆ boundary 3 X
  /-- The sides are closed. -/
  isClosed_sides : IsClosed m.sides
  /-- They are locally connected. -/
  locallyConnectedSpace_sides : LocallyConnectedSpace m.sides
  /-- They lie in the cusp part. -/
  sides_subset : m.sides ⊆ m.cusp
  /-- The rim meets the frontier of the cusp part only on sides. -/
  rim_frontier : C.surface ∩ m.cusp ∩ m.patterned ⊆ m.sides
  /-- The patterned part is locally connected. -/
  locallyConnectedSpace_patterned : LocallyConnectedSpace m.patterned
  /-- The traces are closed in the boundary. -/
  isClosed_trace : IsClosed m.traces
  /-- They lie in the boundary. -/
  trace_subset : m.traces ⊆ boundary 3 X
  /-- The vertices are finitely many. -/
  finite_vertices : m.vertices.Finite
  /-- The rim is among the traces. -/
  rim_subset : C.surface ∩ boundary 3 X ⊆ m.traces
  /-- It is made of whole branches. -/
  rim_branch : ∀ x ∈ C.surface ∩ boundary 3 X, x ∉ m.vertices →
    connectedComponentIn (m.traces \ m.vertices) x ⊆ C.surface
  /-- The cusp part is pulled back. -/
  cusp_eq : m'.cusp = q ⁻¹' m.cusp
  /-- New sides are the pieces of the rim in the cusps that miss the sides. -/
  sides_eq : m'.sides = q ⁻¹' (m.sides ∪ {x ∈ C.surface ∩ m.cusp |
    Disjoint (connectedComponentIn (C.surface ∩ m.cusp) x) m.sides})
  /-- Off the copies the left sides are pulled back. -/
  left_eq : ∀ α γ : unitInterval → X', Continuous α → Continuous γ → α midTime ∉ A ∪ B →
    range γ ⊆ boundary 3 X' → ((α, γ) ∈ m'.left ↔ (q ∘ α, q ∘ γ) ∈ m.left)
  /-- The surface is triangulated; the rim and the traces on it are sets of edges, the traces
  are pulled back, and their vertices on the surface are vertices; the ends of the edges of the rim
  are old vertices, and an orientation fixes the left sides. -/
  exists_triangulation : ∃ (ι : Type) (_ : Fintype ι) (L : AbstractSimplicialComplex ι)
    (e : L.stdRealization ≃ₜ C.surface) (R T : Set (Finset ι)),
      (∀ s ∈ R ∪ T, s ∈ L.faces ∧ s.card = 2) ∧ Disjoint R T ∧
      Subtype.val '' (e '' complexPart R) = C.surface ∩ boundary 3 X ∧
      m'.traces = closure (q ⁻¹' (m.traces \ C.surface)) ∪
        q ⁻¹' (Subtype.val '' (e '' complexPart T)) ∧
      q '' (m'.vertices ∩ (A ∪ B)) ⊆ Set.range (fun i => (e (L.vertex i) : X)) ∧
      (∀ s ∈ R, ∀ i ∈ s, (e (L.vertex i) : X) ∈ m.vertices) ∧
      IsLeftRule m.left m'.left q A B e R T
  /-- Away from the surface the vertices are old. -/
  vertices_subset : m'.vertices ⊆ q ⁻¹' (m.vertices ∪ C.surface)
  /-- Old vertices stay vertices. -/
  vertices_old : q ⁻¹' m.vertices ∩ m'.traces ⊆ m'.vertices
  /-- The traces cross the rim at vertices. -/
  vertices_rim : m'.traces ∩ q ⁻¹' (C.surface ∩ boundary 3 X) ⊆ m'.vertices
  /-- Vertices on the rim are old vertices of the patterned part or lie on sides. -/
  vertices_old_rim : m'.vertices ∩ q ⁻¹' (C.surface ∩ boundary 3 X) ⊆
    q ⁻¹' (m.vertices ∩ m.patterned) ∪ m'.sides
  /-- A lifted surface meets a lifted component of the cusp part at most once. -/
  once : ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ u v : W, IsPreconnected
      (connectedComponentIn (p ⁻¹' C.surface) u ∩ connectedComponentIn (p ⁻¹' m.cusp) v)
  /-- An arc of the rim in the cusps runs between two sides or misses sides and patterned part. -/
  span : ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ w ∈ p ⁻¹' (C.surface ∩ m.cusp),
      Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ m.cusp)) w)
          (p ⁻¹' (m.sides ∪ m.patterned)) ∨
        ∃ a b, connectedComponentIn (p ⁻¹' (C.surface ∩ m.cusp)) w ∩ p ⁻¹' m.sides = {a, b} ∧
          connectedComponentIn (p ⁻¹' m.sides) a ≠ connectedComponentIn (p ⁻¹' m.sides) b
  /-- An arc of the rim in the cusps stays one without the sides; if it misses them it lies over
  a new side and is not compact. -/
  rim_arc : ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ w ∈ p ⁻¹' (C.surface ∩ m.cusp),
      let Z := connectedComponentIn (p ⁻¹' (C.surface ∩ m.cusp)) w
      IsPreconnected (Z \ p ⁻¹' m.sides) ∧
        (Disjoint Z (p ⁻¹' m.sides) →
          Disjoint (connectedComponentIn (C.surface ∩ m.cusp) (p w)) m.sides ∧ ¬ IsCompact Z)
  /-- What a lifted cusp component leaves in a piece is connected off the patterned part.  If it is
  crossed there, it is a rectangle: compact, with at most two crossing arcs and two sides, and with
  an end in the patterned part if it has just one crossing arc. -/
  crossing : ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ u w : W, p u ∉ C.surface → p w ∈ m.cusp →
      let P := connectedComponentIn (p ⁻¹' m.cusp) w
      let R := connectedComponentIn (p ⁻¹' C.surfaceᶜ) u
      let Q := (P ∩ R) \ p ⁻¹' m.patterned
      let E := P ∩ closure R ∩ p ⁻¹' C.surface
      let T := P ∩ closure R ∩ p ⁻¹' m.sides
      IsPreconnected Q ∧
        ((T ∩ p ⁻¹' C.surface).Nonempty →
          IsCompact (P ∩ closure R) ∧
          (∀ z ∈ E, ¬ Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ m.cusp)) z)
            (p ⁻¹' m.sides)) ∧
          (∀ a ∈ E, ∀ b ∈ E, ∀ z ∈ E, b ∈ connectedComponentIn (p ⁻¹' C.surface) a ∨
            z ∈ connectedComponentIn (p ⁻¹' C.surface) a ∨
              z ∈ connectedComponentIn (p ⁻¹' C.surface) b) ∧
          (∀ a ∈ E, E ⊆ connectedComponentIn (p ⁻¹' C.surface) a →
            (closure Q ∩ p ⁻¹' (m.patterned \ (m.sides ∪ C.surface))).Nonempty) ∧
          ∀ a ∈ T, ∀ b ∈ T, ∀ z ∈ T, b ∈ connectedComponentIn (p ⁻¹' m.sides) a ∨
            z ∈ connectedComponentIn (p ⁻¹' m.sides) a ∨
              z ∈ connectedComponentIn (p ⁻¹' m.sides) b)
  /-- The cusp part is a subsurface: near a point of its frontier what is outside is connected. -/
  outside_connected : ∀ x ∈ m.cusp ∩ m.patterned, ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, N ⊆ U ∧
    IsPreconnected (N ∩ (boundary 3 X \ m.cusp))
  /-- A non-compact lifted cusp component meets the patterned part only in sides. -/
  cusp_sides : ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ w ∈ p ⁻¹' m.cusp, ¬ IsCompact (connectedComponentIn (p ⁻¹' m.cusp) w) →
      connectedComponentIn (p ⁻¹' m.cusp) w ∩ p ⁻¹' m.patterned ⊆ p ⁻¹' m.sides
  /-- A lifted surface meets each lifted cusp component with which it shares a deck
  transformation: there is no accidental annulus. -/
  noAnnulus : ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ g : Canon.deckTransformations p, g ≠ 1 → ∀ e v : W, p e ∈ C.surface → p v ∈ m.cusp →
      g • connectedComponentIn (p ⁻¹' C.surface) e = connectedComponentIn (p ⁻¹' C.surface) e →
      g • connectedComponentIn (p ⁻¹' m.cusp) v = connectedComponentIn (p ⁻¹' m.cusp) v →
      (connectedComponentIn (p ⁻¹' C.surface) e ∩ connectedComponentIn (p ⁻¹' m.cusp) v).Nonempty
  /-- A lifted cusp component that a deck transformation preserves with a piece beside it lies in
  the piece without sides, or is seen there as a strip between two sides. -/
  strips : ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ g : Canon.deckTransformations p, g ≠ 1 → ∀ v w : W, p v ∉ C.surface → p w ∈ m.cusp →
      w ∈ closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) →
      g • connectedComponentIn (p ⁻¹' C.surfaceᶜ) v = connectedComponentIn (p ⁻¹' C.surfaceᶜ) v →
      g • connectedComponentIn (p ⁻¹' m.cusp) w = connectedComponentIn (p ⁻¹' m.cusp) w →
      let P := connectedComponentIn (p ⁻¹' m.cusp) w
      let R := connectedComponentIn (p ⁻¹' C.surfaceᶜ) v
      let s := P ∩ closure R ∩ p ⁻¹' (q '' m'.sides)
      (s = ∅ ∧ P ⊆ closure R) ∨
        ∃ a ∈ s, ∃ b ∈ s, connectedComponentIn s a ≠ connectedComponentIn s b ∧
          s = connectedComponentIn s a ∪ connectedComponentIn s b ∧
          MulAction.stabilizer (Canon.deckTransformations p) R ⊓
              MulAction.stabilizer (Canon.deckTransformations p) P ≤
            MulAction.stabilizer (Canon.deckTransformations p) (connectedComponentIn s a) ⊓
              MulAction.stabilizer (Canon.deckTransformations p) (connectedComponentIn s b) ∧
          IsCyclic ↥(MulAction.stabilizer (Canon.deckTransformations p) R ⊓
              MulAction.stabilizer (Canon.deckTransformations p) P)
  /-- Lifted surfaces are hyperbolic: the group of one is not virtually abelian, or its rim
  passes three vertices of the patterned part. -/
  hyperbolic : ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ e : W, p e ∈ C.surface →
      let S := connectedComponentIn (p ⁻¹' C.surface) e
      (∃ a b : Canon.deckTransformations p, a • S = S ∧ b • S = S ∧
        ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ¬ Commute (a ^ m) (b ^ n)) ∨
      3 ≤ (S ∩ p ⁻¹' (m.vertices ∩ m.patterned)).encard
  /-- A piece beside a lifted surface is no product over it, or it keeps some pattern. -/
  noProduct : ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ e v : W, p e ∈ C.surface → p v ∉ C.surface →
      (closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) ∩
        connectedComponentIn (p ⁻¹' C.surface) e).Nonempty →
      (MulAction.stabilizer (Canon.deckTransformations p)
          (connectedComponentIn (p ⁻¹' C.surface) e)).relIndex
          (MulAction.stabilizer (Canon.deckTransformations p)
            (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v)) = 0 ∨
        (closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) ∩
          p ⁻¹' (m.patterned \ m.traces)).Nonempty

/-- Cuts down to balls. -/
inductive HasCutTower : ∀ (X : Type) [TopologicalSpace X], Marking X → Prop
  /-- A ball with closed cusp part and sides whose patterned part is connected and is not all
  traces. -/
  | ball {X : Type} [TopologicalSpace X] {m : Marking X}
      (e : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ X)
      (hcusp : IsClosed m.cusp) (hsides : IsClosed m.sides)
      (hconn : IsPreconnected m.patterned) (hoff : (m.patterned \ m.traces).Nonempty) :
      HasCutTower X m
  /-- A cut, then a tower of each component of what is left. -/
  | cut {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] [T2Space X] [CompactSpace X]
      [ConnectedSpace X] [T2Space X'] [CompactSpace X'] {m : Marking X} {m' : Marking X'}
      (hX : IsTopologicalManifold 3 X) (hor : Canon.IsOrientableManifold 3 X)
      (hi : IsIrreducible X) (c : Cut m m')
      (h : ∀ x : X', HasCutTower (connectedComponent x) (m'.restrict (connectedComponent x))) :
      HasCutTower X m

end Manifold3.Pattern

end
