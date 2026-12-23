/-
Triangulated cylinders over a triangulated space, their orientations, and the Dijkgraaf–Witten
state sum of a triangulated cylinder as an operator on the functions of the flat colourings of
its ends.
-/
import Canon.FiniteGauge.StateSum
import Mathlib.Topology.UnitInterval

/-!
# Triangulated cylinders and their Dijkgraaf–Witten state sum

A triangulated cylinder over a triangulation `T` of a space `X` is a triangulation of
`X × [0, 1]` with ordered vertices whose two ends `X × {0}` and `X × {1}` both carry the
triangulation `T` with its vertex order.  When `T` is oriented in dimension `d`, an orientation
of the cylinder is a choice of signs of its `(d + 1)`-simplices whose signed sum has as boundary
the top copy of the fundamental cycle of `T` minus the bottom copy.

For a triangulated cylinder `C` with an orientation `ε` over a triangulated closed oriented
surface, a finite group `G` and a function `ω` of three elements of `G` with values in the
circle group (a `3`-cocycle in the applications), the Dijkgraaf–Witten state sum of the cylinder
is an operator on the complex vector space with basis the flat `G`-colourings of `T`; its image
is the state space of the surface.

## Main definitions

* `TriangulationB.Simplex.map φ hφ s`: the image of a simplex under an order embedding of
  vertices that maps simplices to simplices.
* `TriangulationB.Cylinder T`: the triangulated cylinders over `T`.
* `TriangulationB.Cylinder.Orientation C o`: the orientations of the cylinder `C` that induce the
  orientation `o` on the top end and its opposite on the bottom end.
* `TriangulationB.Cylinder.restrictBottom`, `TriangulationB.Cylinder.restrictTop`: the flat
  colourings that a flat colouring of the cylinder induces on its two ends.
* `TriangulationB.Cylinder.Orientation.weight ε ω c`: the weight `∏_Δ ω (c₀₁, c₁₂, c₂₃) ^ ε(Δ)` of
  a flat colouring of the cylinder.
* `TriangulationB.Cylinder.stateSum C ε ω`: the state sum operator.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- The image of a simplex of the triangulation `T` under an order embedding `φ` of the vertices
of `T` into the vertices of a triangulation `W` that maps simplices to simplices: the simplex of
`W` whose vertices are the images of the vertices. -/
def Simplex.map {T : TriangulationB X} {W : TriangulationB Y}
    (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces) {d : ℕ} (s : T.Simplex d) :
    W.Simplex d :=
  ⟨s.1.map φ.toEmbedding, hφ s.1 s.2.1, (Finset.card_map _).trans s.2.2⟩

/-- The vertices of the image of a simplex are the images of its vertices, in the same order. -/
theorem Simplex.map_vertex {T : TriangulationB X} {W : TriangulationB Y}
    (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces) {d : ℕ} (s : T.Simplex d)
    (i : Fin (d + 1)) : (s.map φ hφ).vertex i = φ (s.vertex i) := by
  have h := Finset.orderEmbOfFin_unique (s := (s.map φ hφ).1) (s.map φ hφ).2.2
    (f := fun i => φ (s.vertex i))
    (fun x => Finset.mem_map.2 ⟨s.vertex x, Finset.orderEmbOfFin_mem _ _ _, rfl⟩)
    (fun a b hab => φ.strictMono (s.vertex.strictMono hab))
  exact (congrFun h i).symm

/-- The edges of the image of a simplex are the images of its edges. -/
theorem Simplex.map_edge {T : TriangulationB X} {W : TriangulationB Y}
    (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces) {d : ℕ} (s : T.Simplex d)
    (i j : Fin (d + 1)) (h : i < j) : (s.map φ hφ).edge i j h = (s.edge i j h).map φ hφ := by
  apply Subtype.ext
  change ({(s.map φ hφ).vertex i, (s.map φ hφ).vertex j} : Finset _) =
    Finset.map φ.toEmbedding {s.vertex i, s.vertex j}
  rw [Simplex.map_vertex, Simplex.map_vertex, Finset.map_insert, Finset.map_singleton]
  rfl

/-- A **triangulated cylinder** over the triangulation `T` of the space `X`: a triangulation of
the cylinder `X × [0, 1]` with ordered vertices, both ends of which carry the triangulation `T`
with its vertex order.  The vertices of `T` are embedded twice, in their order, in the vertices
of the cylinder, as the vertices of the bottom end `X × {0}` and of the top end `X × {1}`; the
bottom and the top copy of every simplex `s` of `T` are simplices of the cylinder, and they are
the simplex `s` at height `0` and at height `1`: the point with given barycentric coordinates
in the copy is the point of `s` with these coordinates, at that height.  The interior of the
cylinder may be triangulated in any way.

See more: standard textbooks
Convention: the cylinder is the product of `X` with Mathlib's unit interval; the triangulation of each end is required to be the given one with the given order of the vertices, as for the state spaces of state sum models; no condition relates the order of the vertices of different ends or of the interior. -/
structure Cylinder (T : TriangulationB X) where
  /-- The triangulation of the cylinder. -/
  toTriangulationB : TriangulationB (X × unitInterval)
  /-- The vertices of the bottom end `X × {0}`: the vertices of `T`, in their order. -/
  bottom : Fin T.numVertices ↪o Fin toTriangulationB.numVertices
  /-- The vertices of the top end `X × {1}`: the vertices of `T`, in their order. -/
  top : Fin T.numVertices ↪o Fin toTriangulationB.numVertices
  /-- The bottom copy of a simplex of `T` is a simplex of the cylinder. -/
  bottom_mem : ∀ s ∈ T.faces, s.map bottom.toEmbedding ∈ toTriangulationB.faces
  /-- The top copy of a simplex of `T` is a simplex of the cylinder. -/
  top_mem : ∀ s ∈ T.faces, s.map top.toEmbedding ∈ toTriangulationB.faces
  /-- The bottom copy of a simplex `s` of `T` is the simplex `s` at height `0`. -/
  toSingular_bottom : ∀ {d : ℕ} (s : T.Simplex d) (p : stdSimplex ℝ (Fin (d + 1))),
    (s.map bottom bottom_mem).toSingular p = (s.toSingular p, 0)
  /-- The top copy of a simplex `s` of `T` is the simplex `s` at height `1`. -/
  toSingular_top : ∀ {d : ℕ} (s : T.Simplex d) (p : stdSimplex ℝ (Fin (d + 1))),
    (s.map top top_mem).toSingular p = (s.toSingular p, 1)

/-- An **orientation** of the triangulated cylinder `C` over the triangulation `T` oriented by
`o` in dimension `d`, in combinatorial form: a sign `sign Δ = ±1` for every `(d + 1)`-simplex
`Δ` of the cylinder, equal to `1` when the increasing order of the vertices of `Δ` agrees with
the orientation, such that the boundary of the chain `∑ sign Δ • Δ` is the top copy of the
fundamental cycle `∑ o.sign s • s` of `T` minus its bottom copy: for every face `t` of the
cylinder, the sum of `(-1) ^ i * sign Δ`, over the `(d + 1)`-simplices `Δ` and the indices `i`
for which removing the `i`-th vertex of `Δ` leaves `t`, is `o.sign s` if `t` is the top copy of
a `d`-simplex `s` of `T`, minus `o.sign s` if `t` is the bottom copy of `s`, and `0` otherwise.
When `T` triangulates a closed `d`-manifold, this is the orientation of the cylinder, as a
manifold with boundary, that induces the orientation `o` on the top end and the opposite
orientation on the bottom end, so that the cylinder is a cobordism from the bottom end to the
top end.

See more: standard textbooks
Convention: the signs of the top-dimensional simplices relative to the vertex order, as for `TriangulationB.Orientation`; the boundary of the cylinder is the top end minus the bottom end; when the ends are not closed `d`-manifolds the structure is a choice of signs of the `(d + 1)`-simplices with this boundary. -/
structure Cylinder.Orientation {T : TriangulationB X} (C : T.Cylinder) {d : ℕ}
    (o : T.Orientation d) where
  /-- The sign `ε(Δ)` of a `(d + 1)`-simplex of the cylinder. -/
  sign : C.toTriangulationB.Simplex (d + 1) → ℤˣ
  /-- The boundary of the signed sum of the `(d + 1)`-simplices is the top copy of the
  fundamental cycle of `o` minus its bottom copy. -/
  boundary_eq : ∀ t ∈ C.toTriangulationB.complex.faces,
    ∑ᶠ s : C.toTriangulationB.Simplex (d + 1), ∑ i : Fin (d + 2),
      (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * (sign s : ℤ) else 0) =
    ∑ᶠ s : T.Simplex d,
      ((if s.1.map C.top.toEmbedding = t then ((o.sign s : ℤˣ) : ℤ) else 0) -
        (if s.1.map C.bottom.toEmbedding = t then ((o.sign s : ℤˣ) : ℤ) else 0))


namespace Cylinder

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

/-- The restriction of a flat colouring of a triangulated cylinder over `T` to its bottom end:
the flat colouring of `T` that gives to an edge the colour of its bottom copy. -/
def restrictBottom (C : T.Cylinder) (c : C.toTriangulationB.FlatColouring G) :
    T.FlatColouring G :=
  ⟨fun e => c (e.map C.bottom C.bottom_mem), fun s => by
    have h := c.2 (s.map C.bottom C.bottom_mem)
    rwa [Simplex.map_edge, Simplex.map_edge, Simplex.map_edge] at h⟩

/-- The restriction of a flat colouring of a triangulated cylinder over `T` to its top end: the
flat colouring of `T` that gives to an edge the colour of its top copy. -/
def restrictTop (C : T.Cylinder) (c : C.toTriangulationB.FlatColouring G) : T.FlatColouring G :=
  ⟨fun e => c (e.map C.top C.top_mem), fun s => by
    have h := c.2 (s.map C.top C.top_mem)
    rwa [Simplex.map_edge, Simplex.map_edge, Simplex.map_edge] at h⟩

/-- The weight of a flat colouring `c` of an oriented triangulated cylinder, for a function `ω`
of three group elements with values in the circle group: the product over the tetrahedra `Δ`,
with vertices `0 < 1 < 2 < 3`, of `ω (c₀₁, c₁₂, c₂₃) ^ ε(Δ)`. -/
noncomputable def Orientation.weight {C : T.Cylinder} {o : T.Orientation 2} (ε : C.Orientation o)
    (ω : G → G → G → Circle) (c : C.toTriangulationB.FlatColouring G) : Circle :=
  ∏ᶠ s : C.toTriangulationB.Simplex 3,
    ω (c (s.edge 0 1 (by decide))) (c (s.edge 1 2 (by decide))) (c (s.edge 2 3 (by decide))) ^
      ((ε.sign s : ℤˣ) : ℤ)

/-- A triangulation has finitely many flat colourings by a finite group. -/
theorem finite_flatColouring [Finite G] (W : TriangulationB X) : Finite (W.FlatColouring G) := by
  unfold FlatColouring
  infer_instance

end Cylinder

/-- The **space of the flat colourings** of the triangulation `T` by the group `G`: the complex
vector space of the complex functions on the flat `G`-colourings of `T`, the assignments of an
element `g_ab` of `G` to every edge `a < b` of `T` with `g_ab * g_bc = g_ac` on every triangle
`a < b < c`.  For a finite group there are finitely many flat colourings, and this is the
complex vector space with basis the flat colourings: the colouring `γ` corresponds to the
function that is `1` at `γ` and `0` at the other colourings.  The state sum of a triangulated
cylinder over `T` acts on this space.

See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology (1990), Section 6
Convention: the vector space with basis the flat colourings is taken as the space of all complex functions on them, a basis vector being the indicator function of a colouring; for an infinite group, outside the source, these functions need not have finite support. -/
def ColouringSpace {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (G : Type*) [Group G] :
    Type _ :=
  T.FlatColouring G → ℂ
deriving AddCommGroup, Module ℂ

namespace Cylinder

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

open Classical in
/-- The **Dijkgraaf–Witten state sum of a triangulated cylinder** `C` over the triangulation
`T` of a closed oriented surface, with the orientation `ε`, for a finite group `G` and a
function `ω` of three elements of `G` with values in the circle group: the linear operator on
the complex functions of the flat `G`-colourings of `T`, that is, on the complex vector space
with basis the flat colourings, with
`(Z f) γ' = |G| ^ (-(V - v)) * ∑_c (∏_Δ ω (c₀₁, c₁₂, c₂₃) ^ ε(Δ)) * f (c restricted to the bottom)`,
the sum being over the flat `G`-colourings `c` of the cylinder whose restriction to the top end
is `γ'`, the product over the tetrahedra `Δ` of the cylinder, with vertices `0 < 1 < 2 < 3`, and
`V`, `v` the numbers of vertices of the cylinder and of `T`.  So the basis vector of a flat
colouring `γ` of the bottom end goes to the combination of the colourings `γ'` of the top end
whose coefficients are the state sums with the colourings of both ends fixed.  The power of
`|G|` is the one for which the operator is idempotent when `ω` is a `3`-cocycle.

See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology (1990), Section 6
Convention: normalised by `|G| ^ (-(V - v))`, counting the vertices of the interior and of one end; the operator goes from the bottom end to the top end; a tetrahedron with vertices `0 < 1 < 2 < 3` has weight `ω (c₀₁, c₁₂, c₂₃)` if its sign is `1`, the inverse if `-1`; defined for every function `ω`. -/
noncomputable def stateSum [Finite G] (C : T.Cylinder) {o : T.Orientation 2}
    (ε : C.Orientation o) (ω : G → G → G → Circle) :
    T.ColouringSpace G →ₗ[ℂ] T.ColouringSpace G where
  toFun f γ := ((Nat.card G : ℂ)⁻¹) ^ (C.toTriangulationB.numVertices - T.numVertices) *
    ∑ᶠ c : C.toTriangulationB.FlatColouring G,
      if C.restrictTop c = γ then (ε.weight ω c : ℂ) * f (C.restrictBottom c) else 0
  map_add' f g := by
    have := finite_flatColouring (G := G) C.toTriangulationB
    funext γ
    change (_ : ℂ) * _ = (_ : ℂ) * _ + (_ : ℂ) * _
    rw [← mul_add, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    congr 1
    refine finsum_congr fun c => ?_
    split_ifs
    · exact mul_add _ _ _
    · rw [add_zero]
  map_smul' a f := by
    funext γ
    have hsm : ∀ x, (a • f) x = a * f x := fun _ => rfl
    have h : ∀ c : C.toTriangulationB.FlatColouring G,
        (if C.restrictTop c = γ then (ε.weight ω c : ℂ) * (a • f) (C.restrictBottom c) else 0) =
          a * (if C.restrictTop c = γ then (ε.weight ω c : ℂ) * f (C.restrictBottom c)
            else 0) := by
      intro c
      by_cases hc : C.restrictTop c = γ
      · rw [if_pos hc, if_pos hc, hsm, mul_left_comm]
      · rw [if_neg hc, if_neg hc, mul_zero]
    change (_ : ℂ) * (∑ᶠ c : C.toTriangulationB.FlatColouring G, _) = a * ((_ : ℂ) * _)
    rw [finsum_congr h, ← mul_finsum, mul_left_comm]

/-- The value of the state sum operator of a cylinder on a function `f` at a flat colouring
`γ` of the top end. -/
theorem stateSum_apply [Finite G] (C : T.Cylinder) {o : T.Orientation 2} (ε : C.Orientation o)
    (ω : G → G → G → Circle) (f : T.ColouringSpace G) (γ : T.FlatColouring G) :
    C.stateSum ε ω f γ =
      ((Nat.card G : ℂ)⁻¹) ^ (C.toTriangulationB.numVertices - T.numVertices) *
        ∑ᶠ c : C.toTriangulationB.FlatColouring G,
          open Classical in
          if C.restrictTop c = γ then (ε.weight ω c : ℂ) * f (C.restrictBottom c) else 0 :=
  rfl

end Cylinder

end TriangulationB
