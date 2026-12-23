/-
Ideal triangulations of a surface, up to isotopy, as invariant triangulations of its Farey set.
-/
import Canon.FareySet.Basic
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Logic.Equiv.Defs
import Mathlib.Topology.Covering.Quotient
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Ideal triangulations on the Farey set

An ideal triangulation of a punctured surface `S` lifts to a triangulation of the universal
cover `p : E → S` whose vertices are the cusps of `E`.  Each edge lifts to a family of arcs
joining two cusps, that is, to an orbit of unordered pairs of points of the Farey set `C` under
the group `G` of deck transformations; no two of these pairs are linked, and no further pair can
be added.  Two ideal triangulations are isotopic exactly when they have the same lifted pairs.
The isotopy class of an ideal triangulation whose edges are indexed by `ι` is therefore recorded
as a labelling of the pairs of cusps by `Option ι`.

The universal cover is given: a simply connected space `E` with a covering map `p` onto `S`
whose fibres are the orbits of `G`, and for every point `c` of `C` the filter `cusp c` of the
neighbourhoods of the cusp `c` in `E`.  The laws of the structure make `C` the Farey set of `S`.
Its points are the ends of `E` over the punctures, each once: the filters `cusp c` are proper
and pairwise disjoint, they leave the compact sets of the surface, each has a basis of connected
sets, and every filter with these three properties lies in one of them.  Its cyclic order is
that of the boundary circle: `E` is drawn in the open unit disc, every cusp at a point of the
unit circle, and three cusps follow each other counterclockwise exactly when their points do.
The last field of the structure says that the labelled pairs are the ends of the lifts of the
edges of an ideal triangulation `T₀` of `S` (`Surface.IdealTriangulation`): the faces of `T₀`
lift to `E`, and the lifts run into the cusps which the labelling names.

## Main definitions

* `FareySet.IdealTriangulation G p cusp ι`: an isotopy class of ideal triangulations of the
  surface `S` with edges indexed by `ι`.
* `FareySet.IdealTriangulation.IsCorner`: a triple of cusps is a corner of a face of the lifted
  triangulation.
* `FareySet.IdealTriangulation.IsLiftOfSurface`: the labelled pairs are the ends of the lifts of
  the edges of an ideal triangulation of the surface.
* `FareySet.IdealTriangulation.IsEdge`: the pairs of cusps that are lifts of edges.
* `FareySet.IdealTriangulation.reindex`: the action of permutations of the indices.
* `FareySet.IdealTriangulation.IsFlip`: two triangulations differ by a diagonal exchange in the
  edge of a given index.
* `FareySet.IdealTriangulation.IsLiftedSquare`: four cusps span two adjacent lifted faces.
* `FareySet.IdealTriangulation.IsQuadrilateral`: four cusps span a lift of a square of the surface
  cut by its diagonal: the two faces along it are different faces of the surface.
* `FareySet.IdealTriangulation.cornerCount`, `FareySet.IdealTriangulation.adjacency`: the numbers
  `a i j` of corners of faces between the edges `i` and `j`, and `σ i j = a i j - a j i`.
-/

open Filter Topology

namespace FareySet

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] {ι : Type*}

/-- The triple `(v, x, y)` of cusps is a *corner* of the lifted triangulation with the labelling
`label`: the cusps occur in this order counterclockwise and their three pairs are lifts of edges.
The three cusps then span a face; the triple is the corner of that face at `v`, and `vx` is its
first side.  Each face gives three corners, one at each vertex. -/
def IdealTriangulation.IsCorner (label : Sym2 C → Option ι) (v x y : C) : Prop :=
  sbtw v x y ∧ (label s(v, x)).isSome ∧ (label s(x, y)).isSome ∧ (label s(y, v)).isSome

/-- The points of the ideal triangle near its vertex `j`: the filter of the sets that contain all
points whose barycentric coordinate `j` is close enough to `1`. -/
def IdealTriangulation.vertexFilter (j : Fin 3) : Filter Surface.idealTriangle :=
  comap (fun z : Surface.idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)

/-- The labelling `label` of the pairs of cusps is the lift of an ideal triangulation of the
surface `S` to its universal cover `p : E → S`, the points of `C` being the cusps of `E` with
the neighbourhood filters `cusp`.

There are an ideal triangulation `T₀` of `S` with `n` faces and edges indexed by `ι`, and a map
`π` from the corners of the lifted faces onto the corners `(f, k)` of the faces of `T₀` (the
vertex `k` of the face `f`, at which its side `k` starts), such that the first side of a lifted
corner is a lift of the edge on which the side `k` of `f` lies, the next corner of a lifted face
goes to `(f, k + 1)`, and two corners have the same image exactly when an element of `G` maps
one to the other.  Finally every lifted corner `(v, x, y)`, with image `(f, k)`, is realised in
`E`: the characteristic map of the face `f` of `T₀` has a continuous lift to `E` which runs into
the cusps `v`, `x`, `y` at the vertices `k`, `k + 1`, `k + 2` of the triangle. -/
def IdealTriangulation.IsLiftOfSurface (G : Type*) [Group G] [MulAction G C] [MulAction G E]
    (p : E → S) (cusp : C → Filter E) (label : Sym2 C → Option ι) : Prop :=
  ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3),
    (∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2)) ∧
    (∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
    (∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c) ∧
    (∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) ∧
    ∀ v x y : C, IsCorner label v x y → ∃ L : Surface.idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
      Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y)

/-- An *ideal triangulation* of the punctured surface `S`, with edges indexed by `ι` and taken
up to isotopy, recorded by its lift to the universal cover `p : E → S`.  These structures are
the isotopy classes: sending an ideal triangulation of `S` to the pairs of cusps joined by the
lifts of its edges is a bijection from the isotopy classes of ideal triangulations with indexed
edges onto the structures on a given Farey set (`Checks.FareySet.exists_equiv_isotopyClass`).  Every
ideal triangulation of a connected surface lies under one of these structures, on the universal
cover and the Farey set of the surface: `FareySet.IdealTriangulation.exists_lift_of_surface`.

Convention: isotopy classes are given in lifted form (two ideal triangulations are isotopic iff the lifts of their edges to the universal cover `E` join the same pairs of cusps); the cover, its group `G` and its Farey set `C` are arguments, tied to `S` by the laws; surfaces with boundary are allowed, as in Lê. 

The group `G` is the fundamental group of `S`, acting on `E` by deck transformations, and `C` is
the Farey set of `S`: the set of the cusps of the universal cover, the ends of `E` over the
punctures, in the cyclic order of the boundary circle.  Each cusp `c` is given with the filter
`cusp c` of its neighbourhoods in `E`.  These filters are the ends of `E` over the punctures, each
once: they are proper and pairwise disjoint, they leave every compact set of the surface, every
neighbourhood of a cusp contains a connected one, and every connected way out of the compact sets
of the surface runs into a cusp.  The cyclic order is that of the boundary circle: a continuous
injective map draws `E` in the open unit disc and runs into a point of the unit circle along the
neighbourhoods of each cusp, and three cusps follow each other counterclockwise in `C` exactly
when their points do on the circle.  The action on the cusps preserves the cyclic order, and an
element other than the identity fixes at most one cusp and has infinite order.  The function
`label` sends a pair of cusps to `some i` when the arc joining them is a lift of the edge of index
`i`, and to `none` otherwise.  The lifts of one edge form exactly one `G`-orbit, every index is
used, the two ends of a lift are distinct, no two lifts cross, and every other pair of distinct
cusps crosses at least one lift and only finitely many.  The last field says that the labelled
pairs are the ends of the lifts of the edges of an ideal triangulation `T₀` of `S`; it makes the
set of indices finite.  Boundary arcs of the surface (pairs of cusps with no cusp between them on
one side) are edges.

See more: fock-goncharov-moduli-local-systems p.9 ; bonahon-liu-quantum-teichmuller-representations p.18 -/
structure IdealTriangulation (G : Type*) [Group G] [MulAction G C] [MulAction G E]
    [SimplyConnectedSpace E] (p : E → S) (cusp : C → Filter E) (ι : Type*) where
  /-- Different cusps have disjoint neighbourhoods. -/
  disjoint_cusp : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d)
  /-- Every cusp has neighbourhoods. -/
  cusp_neBot : ∀ c : C, (cusp c).NeBot
  /-- The covering map leaves every compact set of the surface near a cusp. -/
  tendsto_cusp : ∀ c : C, Tendsto p (cusp c) (cocompact S)
  /-- A cusp is a single end: every neighbourhood of a cusp contains a connected one. -/
  exists_isPreconnected_cusp : ∀ (c : C), ∀ A ∈ cusp c, ∃ B ∈ cusp c, B ⊆ A ∧ IsPreconnected B
  /-- Deck transformations permute the neighbourhoods of the cusps as they permute the cusps. -/
  map_smul_cusp : ∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c)
  /-- Every end of the universal cover over a puncture is a cusp. -/
  exists_le_cusp : ∀ F : Filter E, F.NeBot → Tendsto p F (cocompact S) →
    (∀ A ∈ F, ∃ B ∈ F, B ⊆ A ∧ IsPreconnected B) → ∃ c : C, F ≤ cusp c
  /-- The map `p` is a covering map whose fibres are the orbits of `G`. -/
  isQuotientCoveringMap : IsQuotientCoveringMap p G
  /-- The universal cover is drawn in the open unit disc with every cusp at a point of the unit
  circle, and the cyclic order of the cusps is the counterclockwise order of these points. -/
  exists_disc : ∃ (h : E → ℂ) (θ : C → Real.Angle), Continuous h ∧ Function.Injective h ∧
    (∀ e : E, ‖h e‖ < 1) ∧ (∀ c : C, Tendsto h (cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
    ∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)
  /-- A deck transformation that fixes two distinct cusps is the identity. -/
  eq_one_of_smul_eq : ∀ (g : G) (a b : C), a ≠ b → g • a = a → g • b = b → g = 1
  /-- A deck transformation of finite order is the identity. -/
  eq_one_of_pow_eq_one : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1
  /-- Deck transformations preserve the cyclic order of the cusps. -/
  btw_smul : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c)
  /-- The index of the edge lifted by the arc joining a pair of cusps, if it is one. -/
  label : Sym2 C → Option ι
  /-- The lifts of an edge are permuted by the group. -/
  label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s
  /-- Two lifts of the same edge differ by an element of the group. -/
  exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
    ∃ g : G, Sym2.map (fun x => g • x) s = t
  /-- Every index is the index of an edge. -/
  exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i
  /-- The two ends of a lift of an edge are distinct cusps. -/
  label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none
  /-- Lifts of edges do not cross. -/
  not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t
  /-- A pair of cusps crosses only finitely many lifts of edges. -/
  finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite
  /-- A pair of distinct cusps that is not a lift of an edge crosses a lift of an edge. -/
  exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
    ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t
  /-- There are at least three cusps, so that the triangulation has a face. -/
  exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c
  /-- The labelled pairs are the ends of the lifts of the edges of an ideal triangulation of the
  surface. -/
  exists_surface : IdealTriangulation.IsLiftOfSurface G p cusp label

namespace IdealTriangulation

variable [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- The pair of cusps `s` is a lift of an edge of the triangulation `T`. -/
def IsEdge (T : IdealTriangulation G p cusp ι) (s : Sym2 C) : Prop :=
  (T.label s).isSome

/-- Re-indexing of an ideal triangulation by a permutation `α` of the indices: the edge of index
`i` of `T.reindex α` is the edge of index `α i` of `T`
(`FareySet.IdealTriangulation.label_reindex_eq_some_iff`). Two triangulations with the same edges
differ by a re-indexing (`FareySet.IdealTriangulation.exists_reindex_of_isEdge_iff`).

See more: bonahon-liu-quantum-teichmuller-representations p.18 -/
def reindex (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    IdealTriangulation G p cusp ι where
  __ := T
  label s := (T.label s).map α.symm
  label_smul g s := by rw [T.label_smul]
  exists_smul_eq s t i hs ht := by
    rw [Option.map_eq_some_iff] at hs ht
    obtain ⟨j, hj, hji⟩ := hs
    obtain ⟨k, hk, hki⟩ := ht
    have hjk : j = k := α.symm.injective (hji.trans hki.symm)
    subst hjk
    exact T.exists_smul_eq s t j hj hk
  exists_label_eq i := by
    obtain ⟨s, hs⟩ := T.exists_label_eq (α i)
    exact ⟨s, by rw [hs]; simp⟩
  label_eq_none_of_isDiag s hs := by rw [T.label_eq_none_of_isDiag s hs]; rfl
  not_crosses s t hs ht := by
    rw [Option.isSome_map] at hs ht
    exact T.not_crosses s t hs ht
  finite_crosses s := by
    simp only [Option.isSome_map]
    exact T.finite_crosses s
  exists_crosses s hs hn := by
    rw [Option.map_eq_none_iff] at hn
    simp only [Option.isSome_map]
    exact T.exists_crosses s hs hn
  exists_three := T.exists_three
  exists_surface := by
    obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
    have hcor : ∀ v x y : C, IsCorner (fun s => (T.label s).map α.symm) v x y ↔
        IsCorner T.label v x y := fun v x y => by
      simp only [IsCorner, Option.isSome_map]
    refine ⟨n, T₀.relabel α.symm, π, ?_, ?_, ?_, ?_, ?_⟩
    · intro v x y h
      show (T.label s(v, x)).map α.symm = _
      rw [h1 v x y ((hcor v x y).mp h)]
      rfl
    · exact fun v x y h => h2 v x y ((hcor v x y).mp h)
    · intro c
      obtain ⟨v, x, y, h, hc⟩ := h3 c
      exact ⟨v, x, y, (hcor v x y).mpr h, hc⟩
    · exact fun v x y v' x' y' h h' =>
        h4 v x y v' x' y' ((hcor v x y).mp h) ((hcor v' x' y').mp h')
    · exact fun v x y h => h5 v x y ((hcor v x y).mp h)

/-- The triangulation `T'` is the *flip* of `T` at the edge of index `i` (a diagonal exchange):
it is different from `T` and is obtained from it by replacing the edge of index `i` by another
arc, that is, for every index `j` other than `i` the two triangulations have the same edge of
index `j`.  The edge of index `i` of `T'` is then the other diagonal of the square formed by the two
faces of `T` along its edge of index `i` (`FareySet.IdealTriangulation.IsFlip.label_diagonal`).
Such a `T'` exists only when that edge separates two different faces, and then there is only one
(`FareySet.IdealTriangulation.exists_isFlip_iff`,
`FareySet.IdealTriangulation.existsUnique_isFlip_iff`).

See more: le-quantum-teichmuller-trace-map p.12
Convention: the new edge differs from the old one, so no triangulation is a flip of itself; the diagonal exchange map `Δ_i` of Bonahon and Liu is this relation at the edges that separate two different faces, and their convention that `Δ_i` fixes a triangulation at its other edges is not part of it. -/
def IsFlip (T T' : IdealTriangulation G p cusp ι) (i : ι) : Prop :=
  T ≠ T' ∧ ∀ (s : Sym2 C) (j : ι), j ≠ i → (T.label s = some j ↔ T'.label s = some j)

/-- The cusps `v₁`, `v₂`, `v₃`, `v₄` span a *lifted square* of the triangulation `T`: they occur
in this order counterclockwise, and the four sides `v₁v₂`, `v₂v₃`, `v₃v₄`, `v₄v₁` and the diagonal
`v₂v₄` are lifts of edges.  The two faces of the lifted triangulation along the diagonal are then
the triangles `v₂v₃v₄` and `v₄v₁v₂`; they may be lifts of one and the same face of the surface. -/
def IsLiftedSquare (T : IdealTriangulation G p cusp ι) (v₁ v₂ v₃ v₄ : C) : Prop :=
  sbtw v₁ v₂ v₃ ∧ sbtw v₃ v₄ v₁ ∧ T.IsEdge s(v₁, v₂) ∧ T.IsEdge s(v₂, v₃) ∧
    T.IsEdge s(v₃, v₄) ∧ T.IsEdge s(v₄, v₁) ∧ T.IsEdge s(v₂, v₄)

/-- The cusps `v₁`, `v₂`, `v₃`, `v₄` span a lift of a *square* `Q` of the triangulation `T`: two
different faces of the surface together with an edge that separates them, the diagonal of `Q`.
They span a lifted square, and no deck transformation maps the face `v₂v₃v₄` onto the face
`v₄v₁v₂`, so that the two faces along the diagonal `v₂v₄` lie over two different faces of the
surface: a lifted square is one exactly when its diagonal lies over an edge that separates two
different faces (`Checks.BonahonLiu.isQuadrilateral_iff_separates`).  Over an edge with the same
face on both sides, as the inner edge of a self-folded triangle, there is no square.  Four cusps
span such a square exactly when they are the corners of a lift, to the universal cover, of two
different faces of the surface glued along a common side
(`Checks.BonahonLiu.isQuadrilateral_iff_exists_lift`).

See more: bonahon-liu-quantum-teichmuller-representations p.18 ; bonahon-liu-quantum-teichmuller-representations p.19 -/
def IsQuadrilateral (T : IdealTriangulation G p cusp ι) (v₁ v₂ v₃ v₄ : C) : Prop :=
  T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧
    ∀ g : G, (fun x => g • x) '' {v₂, v₃, v₄} ≠ ({v₄, v₁, v₂} : Set C)

/-- The corners of the lifted triangulation between a lift of the edge `i` and a lift of the
edge `j`, the first coming first counterclockwise: the triples `(v, x, y)` of cusps, occurring
in this order counterclockwise, that span a face and for which `vx` has index `i` and `vy` has
index `j`. -/
def cornerSet (T : IdealTriangulation G p cusp ι) (i j : ι) : Set (C × C × C) :=
  {p | sbtw p.1 p.2.1 p.2.2 ∧ T.label s(p.1, p.2.1) = some i ∧ T.label s(p.1, p.2.2) = some j ∧
    T.IsEdge s(p.2.1, p.2.2)}

/-- The number `a i j` of corners of the faces of the triangulation (angular sectors at the
punctures) that are bounded by the edges of indices `i` and `j`, with the edge `i` coming first
counterclockwise: the number of `G`-orbits of corners of the lifted triangulation between a lift
of `i` and a lift of `j`. In a triangulation of the surface that `T` lifts these are the corners of
the faces (`FareySet.IdealTriangulation.adjacency_eq_sub_of_isCornerMap`), and every `T` lifts one
(`FareySet.IdealTriangulation.exists_surface_adjacency_eq_sub`).

See more: bonahon-wong-quantum-traces p.7 ; hiatt-quantum-traces p.5
Convention: at a corner `(v, x, y)` with `v`, `x`, `y` counterclockwise on the boundary circle, the side `vx` comes first counterclockwise around `v` and the side `vy` second; such corners form at most two orbits, so the value `0` of `Set.ncard` on an infinite set never occurs. -/
noncomputable def cornerCount (T : IdealTriangulation G p cusp ι) (i j : ι) : ℕ :=
  ((fun p : C × C × C => (Quotient.mk (MulAction.orbitRel G (C × C × C)) p)) ''
    T.cornerSet i j).ncard

/-- The entry `σ i j = a i j - a j i` of the antisymmetric adjacency matrix of an ideal
triangulation: the number of corners of faces in which the edge `i` comes first counterclockwise
and the edge `j` second, minus the number of those in which `j` comes first and `i` second. In a
triangulation of the surface that `T` lifts these are the corners of the faces
(`FareySet.IdealTriangulation.adjacency_eq_sub_of_isCornerMap`), and every `T` lifts one
(`FareySet.IdealTriangulation.exists_surface_adjacency_eq_sub`).

See more: bonahon-wong-quantum-traces p.7 ; hiatt-quantum-traces p.5 -/
noncomputable def adjacency (T : IdealTriangulation G p cusp ι) (i j : ι) : ℤ :=
  (T.cornerCount i j : ℤ) - (T.cornerCount j i : ℤ)

end IdealTriangulation

end FareySet
