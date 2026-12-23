/-
The signed adjacency matrix of an ideal triangulation on a Farey set.
-/
import Canon.Cluster.FrozenFeed
import Canon.Lemmas.FareySet.SelfFoldedFlips
import Canon.Lemmas.FurtherTheory.FaceRepresentatives
import Canon.QuantumTeichmuller.InnerChekhovFock
import Mathlib.Data.Finset.Sym

/-!
# Signed adjacency on a Farey set

A self-folded triangle has an inner edge, which is two of its sides, and a loop around it.  In
the signed adjacency matrix of Fomin, Shapiro and Thurston the inner edge stands for the loop.
The feed of Fock and Goncharov counts the arrows in the triangles; with the signed adjacency
matrix in its place every flip is a mutation.

## Main definitions

* `FareySet.IdealTriangulation.IsFoldedEdge`: an edge is the inner edge of a self-folded triangle.
* `FareySet.IdealTriangulation.IsNondegenerate`: there is no self-folded triangle.
* `FareySet.IdealTriangulation.enclosingEdge`: the map `π_T` on the edges.
* `FareySet.IdealTriangulation.signedAdjacency`: the matrix `B(T)`.
* `FurtherTheory.triangleFeed`: the feed of the arrows in the triangles of `T`, for `SL₂`.
* `FareySet.IdealTriangulation.surfaceFeed`: the same feed with the matrix `B(T)`.
* `FurtherTheory.higherFeed`: the feed of the `m`-triangulation of `T`, for `SL_m`.
-/

noncomputable section

namespace FurtherTheory

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The feed `(I, I₀, ε, d)` which Fock and Goncharov attach to an ideal triangulation `T` for
`SL₂`.  The `2`-triangulation of `T` has one node on each edge, in the middle, and no other: the
indices are the edges of `T`, and the boundary edges are frozen.  In a triangle with the vertices
`v`, `x`, `y` counterclockwise an arrow leads from the middle of `vx` to the middle of `vy`,
parallel to the side from `x` to `y`; so there is one arrow at each corner.  The entry `ε i j` is
the number of arrows from `i` to `j` minus that of the arrows from `j` to `i`, over all triangles,
and all multipliers are `1`.

In a self-folded triangle the arrows cancel, so its inner edge has a vanishing row.  A flip
between triangulations without self-folded triangles is a mutation of these feeds; for the other
flips see `FareySet.IdealTriangulation.surfaceFeed`.

See more: fock-goncharov-quantum-dilogarithm p.47
See more: fock-goncharov-moduli-local-systems p.154
See more: fock-goncharov-moduli-local-systems p.29
Convention: only m = 2, with one node in the middle of each edge; for every m see `FurtherTheory.higherFeed`. The orientation of the surface, for which the cusps are in counterclockwise order, orients the sides of the triangles and so the arrows parallel to them; Figure 1.5 draws it clockwise. -/
def triangleFeed [Finite ι] (T : IdealTriangulation G p cusp ι) : Cluster.FrozenFeed ι where
  frozen := {i | ¬ T.IsInnerEdge i}
  ε := Matrix.of fun i j => (T.cornerCount i j : ℤ) - T.cornerCount j i
  d _ := 1
  d_pos _ := one_pos
  skew i j := by
    simp only [Matrix.of_apply, div_one]
    push_cast
    ring

end FurtherTheory

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The edge `i` of the ideal triangulation `T` is the *inner edge of a self-folded triangle*: some
corner of a face lies between `i` and itself, so that two sides of that face are `i`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6 -/
def IsFoldedEdge (T : IdealTriangulation G p cusp ι) (i : ι) : Prop :=
  (T.cornerSet i i).Nonempty

/-- The ideal triangulation `T` is *non-degenerate*: it has no self-folded triangle, so every
edge separates two different triangles where it is not on the boundary.

See more: standard textbooks -/
def IsNondegenerate (T : IdealTriangulation G p cusp ι) : Prop :=
  ∀ i, ¬ T.IsFoldedEdge i

open Classical in
/-- The edge `π_T(i)` which stands for the edge `i`: the loop around `i`, that is the third side of
the self-folded triangle, if `i` is the inner edge of one, and `i` itself otherwise.  Every such
triangle gives the same edge (`FareySet.IdealTriangulation.enclosingEdge_eq`).

See more: fomin-shapiro-thurston-triangulated-surfaces p.14 -/
def enclosingEdge (T : IdealTriangulation G p cusp ι) (i : ι) : ι :=
  if h : ∃ j, ∃ q ∈ T.cornerSet i i, T.label s(q.2.1, q.2.2) = some j then h.choose else i

/-- The edge that stands for an inner edge of a self-folded triangle is the third side of any
self-folded triangle with that inner edge. -/
theorem enclosingEdge_eq (T : IdealTriangulation G p cusp ι) {i j : ι} {v x y : C}
    (h : (v, x, y) ∈ T.cornerSet i i) (hj : T.label s(x, y) = some j) :
    T.enclosingEdge i = j := by
  have := T.isFareyAction
  have hex : ∃ j, ∃ q ∈ T.cornerSet i i, T.label s(q.2.1, q.2.2) = some j := ⟨j, _, h, hj⟩
  rw [enclosingEdge, dif_pos hex]
  obtain ⟨⟨v', x', y'⟩, ⟨h1, h2, h3, h4⟩, hj'⟩ := hex.choose_spec
  have hca : T.IsEdge s(y', v') := by
    rw [Sym2.eq_swap]
    exact T.isEdge_of_label_eq_some h3
  obtain ⟨g, ⟨-, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := T.exists_smul_of_mem_cornerSet_self h h1 h2 h4 hca
  · have := T.label_smul g s(x, y)
    rw [Sym2.map_mk, g2, g3, hj] at this
    exact Option.some_injective _ (hj'.symm.trans this)
  · have e1 := T.label_smul g s(x, y)
    rw [Sym2.map_mk, g3, g1, Sym2.eq_swap, h3, hj] at e1
    have e2 := T.label_smul g s(v, x)
    rw [Sym2.map_mk, g2, g3, h.2.1, hj'] at e2
    exact (Option.some_injective _ e2).trans (Option.some_injective _ e1)

/-- An edge which is not folded stands for itself. -/
theorem enclosingEdge_of_not_isFoldedEdge (T : IdealTriangulation G p cusp ι) {i : ι}
    (h : ¬ T.IsFoldedEdge i) : T.enclosingEdge i = i := by
  rw [enclosingEdge, dif_neg]
  exact fun ⟨_, q, hq, _⟩ => h ⟨q, hq⟩

/-- The *signed adjacency matrix* of an ideal triangulation, equal to `B(T)` on the arcs, that is
the edges off the boundary: the sum over the triangles that are not self-folded of their matrices,
where a triangle adds `1` at `(i, j)` if `π(j)` follows `π(i)` immediately clockwise around it and
`-1` if it does so counterclockwise.  The corners of a self-folded triangle cancel in the
adjacency `σ`, so the entry is `σ (π i) (π j)`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.14
Convention: without boundary edges this is `B(T)`; in general `B(T)` is its block on the arcs, and boundary edges get rows and columns by the same rule, as frozen variables. Clockwise is read for the orientation in which the cusps are in counterclockwise order. -/
def signedAdjacency (T : IdealTriangulation G p cusp ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j => T.adjacency (T.enclosingEdge i) (T.enclosingEdge j)

/-- The feed `(I, I₀, ε, d)` of an ideal triangulation `T` of a surface for `SL₂` which every flip
mutates.  It is the feed `FurtherTheory.triangleFeed` of Fock and Goncharov with the signed
adjacency matrix in place of the count of arrows: the indices are the edges of `T`, the frozen
indices are the boundary edges and all multipliers are `1`.  A surface without boundary has no
frozen index, and its feed is the triple `(I, ε, d)` on the arcs.  The pentagon has the five sides
as frozen indices and the two diagonals as the others.

Without self-folded triangles the two feeds are equal.  At self-folded triangles `ε` differs from
the count of arrows, which is not mutated by the flips there: it is what mutation along flips from
triangulations without self-folded triangles gives.

See more: fock-goncharov-quantum-dilogarithm p.47
See more: fomin-shapiro-thurston-triangulated-surfaces p.14
See more: fock-goncharov-quantum-dilogarithm p.12
Convention: only G = SL₂ (m = 2) of p.47; ε is B(T) of p.14, so at self-folded triangles by the π_T rule, on the arcs; boundary edges are also indices, frozen ones (no flip mutates there), with rows by the same rule; d = 1. -/
def surfaceFeed [Finite ι] (T : IdealTriangulation G p cusp ι) : Cluster.FrozenFeed ι where
  __ := FurtherTheory.triangleFeed T
  ε := T.signedAdjacency
  d _ := 1
  d_pos _ := one_pos
  skew i j := by
    simp only [signedAdjacency, Matrix.of_apply, adjacency, div_one]
    push_cast
    ring

end IdealTriangulation

end FareySet

namespace FurtherTheory

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The multiset `s` of `m` cusps is a *lifted node* of the `m`-triangulation of `T`: its members
are vertices of one lifted face, and they are not all equal.  It stands for the point of that face
whose barycentric coordinates are the multiplicities of the vertices, divided by `m`. -/
def IsLiftedNode (T : IdealTriangulation G p cusp ι) {m : ℕ} (s : Sym C m) : Prop :=
  (∃ v x y : C, IsCorner T.label v x y ∧ ∀ c ∈ s, c = v ∨ c = x ∨ c = y) ∧
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b

/-- The *nodes* of the `m`-triangulation of the surface: the lifted nodes modulo deck
transformations, each given as its orbit.  A point of an edge is the same node for both faces
along the edge. -/
def Node (T : IdealTriangulation G p cusp ι) (m : ℕ) :=
  {x : Set (Sym C m) // ∃ s, IsLiftedNode T s ∧ x = Set.range fun g : G => s.map (g • ·)}

/-- There is an *arrow* from the lifted node `s` to the lifted node `t`: in some lifted face with
the vertices `v`, `x`, `y` counterclockwise, `t` is `s` with one `x` replaced by `y`, so that the
arrow is parallel to the side from `x` to `y`, and `v` occurs in both, so that the arrow does not
lie on this side, nor on another one. -/
def IsLiftedArrow (T : IdealTriangulation G p cusp ι) {m : ℕ} (s t : Sym C m) : Prop :=
  ∃ (v x y : C) (k : Multiset C), IsCorner T.label v x y ∧ (∀ c ∈ k, c = v ∨ c = x ∨ c = y) ∧
    v ∈ k ∧ (s : Multiset C) = x ::ₘ k ∧ (t : Multiset C) = y ::ₘ k

/-- The number of arrows from the node `x` to the node `y` of the surface: the lifted arrows from
a lift of `x` to a lift of `y`, modulo deck transformations. -/
def arrowCount (T : IdealTriangulation G p cusp ι) {m : ℕ} (x y : Node T m) : ℕ :=
  ((fun q : Sym C m × Sym C m => Set.range fun g : G => (q.1.map (g • ·), q.2.map (g • ·))) ''
    {q | q.1 ∈ x.1 ∧ q.2 ∈ y.1 ∧ IsLiftedArrow T q.1 q.2}).ncard

/-- A surface has finitely many nodes. -/
instance finite_node (T : IdealTriangulation G p cusp ι) (m : ℕ) : Finite (Node T m) := by
  classical
  obtain ⟨R, hR, h⟩ := exists_finite_representatives T
  refine Set.Finite.subset ((hR.toFinset.sym m).finite_toSet.image
    fun s => Set.range fun g : G => s.map (g • ·)) ?_
  rintro _ ⟨s, ⟨⟨v, x, y, hc, hs⟩, -⟩, rfl⟩
  obtain ⟨g, hv, hx, hy⟩ := h v x y hc
  refine ⟨s.map (g • ·), Finset.mem_coe.2 (Finset.mem_sym_iff.2 fun b hb => ?_), ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Sym.mem_map.1 hb
    rcases hs a ha with rfl | rfl | rfl <;> simpa
  · ext t
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k * g, by simp [Sym.map_map, mul_smul]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k * g⁻¹, by simp [Sym.map_map, mul_smul]⟩

/-- The feed `(I, I₀, ε, d)` of an ideal triangulation `T` of a surface for `SL_m`: the indices
are the nodes of the `m`-triangulation of `T`, the frozen indices are the nodes on the boundary,
`ε x y` is the number of arrows from `x` to `y` minus that of the arrows from `y` to `x`, and all
multipliers are `1`.  For `m = 2` the nodes are the edges, and this is `FurtherTheory.triangleFeed`.

See more: fock-goncharov-quantum-dilogarithm p.47
See more: fock-goncharov-quantum-dilogarithm p.48
See more: fock-goncharov-moduli-local-systems p.29
Convention: only the arrows inside the triangles are counted, as on p.29; those along a side would cancel where two triangles meet and join frozen nodes on the boundary. -/
def higherFeed (T : IdealTriangulation G p cusp ι) (m : ℕ) : Cluster.FrozenFeed (Node T m) where
  frozen := {x | ∃ s ∈ x.1, ∃ (a b : C) (i : ι), (∀ c ∈ s, c = a ∨ c = b) ∧
    T.label s(a, b) = some i ∧ ¬ T.IsInnerEdge i}
  ε := Matrix.of fun x y => (arrowCount T x y : ℤ) - arrowCount T y x
  d _ := 1
  d_pos _ := one_pos
  skew x y := by
    simp only [Matrix.of_apply, div_one]
    push_cast
    ring

end FurtherTheory
