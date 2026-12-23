/-
The invariant of the induction over a tower of cuts.
-/
import Canon.Lemmas.Manifold3.Pattern.SurfacePattern
import Canon.Bridge.Proofs.Manifold3.Pattern.CutTower
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.UnitInterval

/-!
# Stages of the induction

At a stage of the induction a group acts as the deck group of the universal cover of a marked
manifold, and each face of its pattern has a place in the lifted boundary: a point, or a lifted
side.  Adjacent faces are joined by disjoint arcs, the links, which follow the traces or avoid them.
Off places and links the lifted boundary consists of one region for each triangle and induced
square and of the non-compact lifted cusp components, and the only free abelian groups of rank two
are those of untouched cusps.

## Main definitions

* `Manifold3.Pattern.IsLeftSign`, `Manifold3.Pattern.IsLeftSignAt`: the sign of corners is the
  left side of the marking, at every link and at one.
* `Manifold3.Pattern.Stage`: a pattern placed on a marked manifold.
-/

noncomputable section

open Set TopManifold
open scoped Pointwise

namespace Manifold3.Pattern

/-- The three faces of a triangle or the four of an induced square. -/
def IsCell {F : Type} (D : SimpleGraph F) (s : Set F) : Prop :=
  (∃ a b c, D.Adj a b ∧ D.Adj b c ∧ D.Adj c a ∧ s = {a, b, c}) ∨
    ∃ a b c d, IsSquare D a b c d ∧ s = {a, b, c, d}

/-- The places of a set of faces and the links of adjacent faces in it. -/
def web {F W : Type} (D : SimpleGraph F) (place : F → Set W) (link : F → F → Set W)
    (s : Set F) : Set W :=
  (⋃ u ∈ s, place u) ∪ ⋃ u ∈ s, ⋃ v ∈ s, ⋃ (_ : D.Adj u v), link u v

/-- The components of the lifted boundary off all places and links. -/
def regions {X W F : Type} [TopologicalSpace X] [TopologicalSpace W] (p : W → X)
    (D : SimpleGraph F) (place : F → Set W) (link : F → F → Set W) : Set (Set W) :=
  connectedComponentIn (p ⁻¹' boundary 3 X \ web D place link univ) ''
    (p ⁻¹' boundary 3 X \ web D place link univ)

/-- A region of a cell: bounded, with its frontier in the places and links of the cell, reaching
each of its places and along each of its links. -/
structure IsCellRegion {F W : Type} [TopologicalSpace W] (D : SimpleGraph F)
    (place : F → Set W) (link : F → F → Set W) (s : Set F) (c : Set W) : Prop where
  /-- Its closure is compact. -/
  isCompact_closure : IsCompact (closure c)
  /-- Its frontier is in the places and links of the cell. -/
  frontier_subset : closure c \ c ⊆ web D place link s
  /-- It reaches each place. -/
  meets_place : ∀ u ∈ s, (closure c ∩ place u).Nonempty
  /-- It runs along each link. -/
  link_subset : ∀ u ∈ s, ∀ v ∈ s, D.Adj u v → link u v ⊆ closure c

/-- A sign of the corners is the left side of the marking at the link of two faces: if it is
traced the sign is one exactly when the region of the cell is on the left. -/
def IsLeftSignAt {X W F : Type} [TopologicalSpace X] [TopologicalSpace W] (m : Marking X)
    (p : W → X) (D : SimpleGraph F) (place : F → Set W) (link : F → F → Set W)
    (τ : F → F → F → SignType) (u v : F) : Prop :=
  ∀ b s c, IsCorner D u v b → IsCell D s → u ∈ s → v ∈ s → b ∈ s →
    c ∈ regions p D place link → IsCellRegion D place link s c → link u v ⊆ p ⁻¹' m.traces →
      ∃ f γ : unitInterval → W, Continuous f ∧ Function.Injective f ∧ range f = link u v ∧
        f ⁻¹' place u = {0} ∧ f ⁻¹' place v = {1} ∧ Continuous γ ∧ γ 0 = f midTime ∧
        (∀ t, 0 < t → γ t ∈ c \ p ⁻¹' m.traces) ∧ (τ u v b = 1 ↔ (p ∘ f, p ∘ γ) ∈ m.left)

/-- It is the left side at every link. -/
def IsLeftSign {X W F : Type} [TopologicalSpace X] [TopologicalSpace W] (m : Marking X)
    (p : W → X) (D : SimpleGraph F) (place : F → Set W) (link : F → F → Set W)
    (τ : F → F → F → SignType) : Prop :=
  ∀ u v, IsLeftSignAt m p D place link τ u v

/-- The piece `(G, F, D)` is a pattern on the marked manifold with the universal cover `p`. -/
structure Stage {X W : Type} [TopologicalSpace X] [TopologicalSpace W] (m : Marking X)
    (p : W → X) (G : Type) [Group G] {F : Type} [MulAction G F] (D : SimpleGraph F) where
  /-- The group is the deck group. -/
  deck : G ≃* Canon.deckTransformations p
  /-- The place of a face. -/
  place : F → Set W
  /-- The link of two faces. -/
  link : F → F → Set W
  /-- The orientation of the triangles of faces. -/
  sign : F → F → F → SignType
  /-- The pattern is a surface. -/
  isSurfacePattern : IsSurfacePattern G D
  /-- The sign orients it as the boundary is oriented. -/
  sign_oriented : ∃ τ, IsCornerSign D sign τ ∧ IsLeftSign m p D place link τ
  /-- The group keeps the signs of triangles. -/
  sign_smul : ∀ (g : G) u v w, D.Adj u v → D.Adj v w → D.Adj w u →
    sign (g • u) (g • v) (g • w) = sign u v w
  /-- The traces meet the sides at vertices. -/
  sides_traces : m.sides ∩ m.traces ⊆ m.vertices
  /-- The group has no torsion. -/
  torsionFree : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1
  /-- Free abelian groups of rank two fix an untouched cusp. -/
  peripheral : ∀ H : Subgroup G, Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
    ∃ w ∈ p ⁻¹' m.cusp, Disjoint (connectedComponentIn (p ⁻¹' m.cusp) w) (p ⁻¹' m.sides) ∧
      ∀ g ∈ H, deck g • connectedComponentIn (p ⁻¹' m.cusp) w =
        connectedComponentIn (p ⁻¹' m.cusp) w
  /-- Places move with the group. -/
  place_smul : ∀ (g : G) u, place (g • u) = deck g • place u
  /-- A place is a point or a lifted side. -/
  place_cases : ∀ u, (∃ w, place u = {w}) ∨
    ∃ w ∈ p ⁻¹' m.sides, place u = connectedComponentIn (p ⁻¹' m.sides) w
  /-- Places are in the patterned part. -/
  place_subset : ∀ u, place u ⊆ p ⁻¹' m.patterned
  /-- Different faces have disjoint places. -/
  disjoint_place : ∀ u v, u ≠ v → Disjoint (place u) (place v)
  /-- Of two adjacent faces one has a point as its place. -/
  adj_point : ∀ u v, D.Adj u v → (∃ w, place u = {w}) ∨ ∃ w, place v = {w}
  /-- Two adjacent faces are never both at vertices. -/
  adj_vertices : ∀ u v, D.Adj u v →
    Disjoint (place u) (p ⁻¹' m.vertices) ∨ Disjoint (place v) (p ⁻¹' m.vertices)
  /-- A nontrivial element preserves at most one lifted cusp component. -/
  malnormal : ∀ g : G, g ≠ 1 → ∀ v ∈ p ⁻¹' m.cusp, ∀ w ∈ p ⁻¹' m.cusp,
    deck g • connectedComponentIn (p ⁻¹' m.cusp) v = connectedComponentIn (p ⁻¹' m.cusp) v →
    deck g • connectedComponentIn (p ⁻¹' m.cusp) w = connectedComponentIn (p ⁻¹' m.cusp) w →
    connectedComponentIn (p ⁻¹' m.cusp) v = connectedComponentIn (p ⁻¹' m.cusp) w
  /-- A nontrivial element fixes at most two faces. -/
  fixed_le_two : ∀ g : G, g ≠ 1 → ∀ u v w : F, g • u = u → g • v = v → g • w = w →
    u = v ∨ u = w ∨ v = w
  /-- Every lifted side is the place of a face. -/
  exists_side : ∀ w ∈ p ⁻¹' m.sides, ∃ u, place u = connectedComponentIn (p ⁻¹' m.sides) w
  /-- Links move with the group. -/
  link_smul : ∀ (g : G) u v, link (g • u) (g • v) = deck g • link u v
  /-- A link has no direction. -/
  link_comm : ∀ u v, link u v = link v u
  /-- The link of adjacent faces is an arc from the one place to the other. -/
  link_arc : ∀ u v, D.Adj u v → ∃ f : unitInterval → W, Continuous f ∧ Function.Injective f ∧
    range f = link u v ∧ f ⁻¹' place u = {0} ∧ f ⁻¹' place v = {1}
  /-- Inside it meets no place. -/
  disjoint_link_place : ∀ u v w, D.Adj u v →
    Disjoint (link u v \ (place u ∪ place v)) (place w)
  /-- Inside it meets no other link. -/
  disjoint_link : ∀ u v u' v', D.Adj u v → D.Adj u' v' → s(u, v) ≠ s(u', v') →
    Disjoint (link u v \ (place u ∪ place v)) (link u' v' \ (place u' ∪ place v'))
  /-- It is in the patterned part. -/
  link_subset : ∀ u v, D.Adj u v → link u v ⊆ p ⁻¹' m.patterned
  /-- It follows the traces or avoids them. -/
  link_trace : ∀ u v, D.Adj u v → link u v ⊆ p ⁻¹' m.traces ∨
    link u v ∩ p ⁻¹' m.traces ⊆ place u ∪ place v
  /-- It follows them if both places meet them. -/
  link_trace_full : ∀ u v, D.Adj u v → (place u ∩ p ⁻¹' m.traces).Nonempty →
    (place v ∩ p ⁻¹' m.traces).Nonempty → link u v ⊆ p ⁻¹' m.traces
  /-- On the traces it has vertices only at the places. -/
  link_vertices : ∀ u v, D.Adj u v → link u v ⊆ p ⁻¹' m.traces →
    link u v ∩ p ⁻¹' m.vertices ⊆ place u ∪ place v
  /-- The vertices in the patterned part are in places. -/
  vertices_cover : p ⁻¹' (m.vertices ∩ m.patterned) ⊆ ⋃ u, place u
  /-- The traces in the patterned part are covered by places and links. -/
  trace_cover : ∀ w ∈ p ⁻¹' (m.traces ∩ m.patterned), (∃ u, w ∈ place u) ∨
    ∃ u v, D.Adj u v ∧ link u v ⊆ p ⁻¹' m.traces ∧ w ∈ link u v
  /-- Faces in one component of the patterned part are connected. -/
  reachable : ∀ u v, ∀ a ∈ place u, ∀ b ∈ place v,
    b ∈ connectedComponentIn (p ⁻¹' m.patterned) a → D.Reachable u v
  /-- Off the traces every part of the pattern has an ideal vertex that shares no side. -/
  spare : ∀ w ∈ p ⁻¹' (m.patterned \ m.traces), ∃ a b c d, IsIsolated D a b c d ∧
    ∀ u, u = a ∨ u = b ∨ u = c ∨ u = d →
      place u ⊆ connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) w
  /-- An induced square is in one part off the traces or two opposite faces are sides of one
  lifted cusp component and the other two are off the traces. -/
  square_cases : ∀ a b c d, IsSquare D a b c d →
    (∃ w, ∀ u, u = a ∨ u = b ∨ u = c ∨ u = d →
      place u ⊆ connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) w) ∨
    ∃ w, (place a ∪ place c ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
        Disjoint (place b ∪ place d) (p ⁻¹' m.traces)) ∨
      (place b ∪ place d ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
        Disjoint (place a ∪ place c) (p ⁻¹' m.traces))
  /-- A region is that of a cell or the inside of a non-compact lifted cusp component. -/
  region_cases : ∀ c ∈ regions p D place link,
    (∃ s, IsCell D s ∧ IsCellRegion D place link s c) ∨
      ∃ v ∈ p ⁻¹' m.cusp, ¬ IsCompact (connectedComponentIn (p ⁻¹' m.cusp) v) ∧
        c = connectedComponentIn (p ⁻¹' m.cusp) v \ web D place link univ
  /-- Each cell has one region. -/
  cell_region : ∀ s, IsCell D s →
    ∃! c, c ∈ regions p D place link ∧ IsCellRegion D place link s c

namespace Stage

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {m : Marking X} {p : W → X}
  {G : Type} [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F} (st : Stage m p G D)
include st

/-- Places are not empty. -/
theorem place_nonempty (u : F) : (st.place u).Nonempty := by
  rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, hw, hu⟩
  · exact ⟨w, hw ▸ rfl⟩
  · exact ⟨w, hu ▸ mem_connectedComponentIn hw⟩

/-- Places are connected. -/
theorem isPreconnected_place (u : F) : IsPreconnected (st.place u) := by
  rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, -, hu⟩
  · exact hw ▸ isPreconnected_singleton
  · exact hu ▸ isPreconnected_connectedComponentIn

/-- A link is connected. -/
theorem isPreconnected_link (u v : F) (h : D.Adj u v) : IsPreconnected (st.link u v) := by
  obtain ⟨f, hf, -, hr, -, -⟩ := st.link_arc u v h
  exact hr ▸ isPreconnected_range hf

/-- A link is compact. -/
theorem isCompact_link (u v : F) (h : D.Adj u v) : IsCompact (st.link u v) := by
  obtain ⟨f, hf, -, hr, -, -⟩ := st.link_arc u v h
  exact hr ▸ isCompact_range hf

/-- A link is closed. -/
theorem isClosed_link [T2Space W] (u v : F) (h : D.Adj u v) : IsClosed (st.link u v) :=
  (st.isCompact_link u v h).isClosed

/-- A link reaches both places. -/
theorem link_meets (u v : F) (h : D.Adj u v) : (st.link u v ∩ st.place u).Nonempty := by
  obtain ⟨f, -, -, hr, h0, -⟩ := st.link_arc u v h
  exact ⟨f 0, hr ▸ mem_range_self 0, (Set.ext_iff.1 h0 0).2 rfl⟩

/-- A link stays connected without the two places. -/
theorem isPreconnected_link_diff (u v : F) (h : D.Adj u v) :
    IsPreconnected (st.link u v \ (st.place u ∪ st.place v)) := by
  obtain ⟨f, hf, -, hr, h0, h1⟩ := st.link_arc u v h
  have : st.link u v \ (st.place u ∪ st.place v) = f '' Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      obtain ⟨t, rfl⟩ := hr.symm ▸ hy
      exact ⟨t, ⟨unitInterval.pos_iff_ne_zero.2 fun e => hn (.inl ((Set.ext_iff.1 h0 t).2 e)),
        unitInterval.lt_one_iff_ne_one.2 fun e => hn (.inr ((Set.ext_iff.1 h1 t).2 e))⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨hr ▸ mem_range_self t, fun hn => hn.elim
        (fun hn => ht0.ne' ((Set.ext_iff.1 h0 t).1 hn))
        fun hn => ht1.ne ((Set.ext_iff.1 h1 t).1 hn)⟩
  rw [this]
  exact isPreconnected_Ioo.image f hf.continuousOn

end Stage

end Manifold3.Pattern

end
