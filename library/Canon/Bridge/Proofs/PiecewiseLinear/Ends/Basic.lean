/-
Signed subdivisions of a cone over a surface: basic vocabulary.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.ConeExtension
import Canon.Other.Proofs.Lemmas.Manifold.PL.CutCells
import Canon.Other.Proofs.Lemmas.Manifold.PL.Piece
import Mathlib.Data.Prod.Lex

/-!
# Signed subdivisions of a cone over a surface

A finite complex `K₀` which is the cone from a vertex `v` over a closed connected surface of
triangles is subdivided, and signs are given to the vertices of the subdivision.  The zero level
of the function which is affine on the faces with these values is a surface inside the cone; the
triangles `v * e` and segments `v * w` of the cone measure how far it is from being a copy of the
base.

## Main definitions

* `Canon.Ends.IsPLCell`: piecewise-affine images of cubes with their boundaries.
* `Canon.Ends.nonposSet`, `nonnegSet`, `levelSet`: the two sides and the level.
* `Canon.Ends.IsConeOnSurface`, `IsSignedSubdivision`: the cone and its signed subdivisions.
* `Canon.Ends.IsConeLike`: the inner side is a cone over the level, the vertex going to the apex.
* `Canon.Ends.SameRegions`: the sides of one signed subdivision are carried onto those of another.
* `Canon.Ends.weight`, `IsNormal`: the measure of a level and its normal form.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `B` is a piecewise-affine image of the cube of dimension `n + 1`, the boundary of the
cube going onto `R`. -/
def IsPLCell (n : ℕ) (B R : Set E) : Prop :=
  ∃ j : (Fin (n + 1) → ℝ) → E, IsPiecewiseAffineBijOn j (plBall (n + 1)) B ∧ j '' plSphere n = R

variable (K₀ K : SimplicialComplex ℝ E) (v : E) (P : E → ℝ)

/-- The points at which the map with the given vertex values is at most zero. -/
def nonposSet : Set E :=
  {y | y ∈ K.space ∧ vertexMap K P y ≤ 0}

/-- The points at which the map with the given vertex values is at least zero. -/
def nonnegSet : Set E :=
  {y | y ∈ K.space ∧ 0 ≤ vertexMap K P y}

/-- The zero level of the map with the given vertex values. -/
def levelSet : Set E :=
  {y | y ∈ K.space ∧ vertexMap K P y = 0}

variable {K P} in
/-- The map with the opposite values at the vertices is the opposite map. -/
theorem vertexMap_neg (x : E) : vertexMap K (fun w ↦ -P w) x = -vertexMap K P x := by
  simp only [vertexMap, smul_neg, finsum_neg_distrib]

open Classical in
/-- The vertices with a positive value. -/
def posVertices (hK : K.faces.Finite) : Finset E :=
  (hK.toFinset.biUnion id).filter fun w ↦ 0 < P w

/-- The union of the faces that avoid `v`: the base of a cone with vertex `v`. -/
def baseSet : Set E :=
  ⋃ s ∈ {s ∈ K₀.faces | v ∉ s}, convexHull ℝ (s : Set E)

open Classical in
/-- The triangles that avoid `v`. -/
def baseTriangles (hK₀ : K₀.faces.Finite) : Finset (Finset E) :=
  hK₀.toFinset.filter fun s ↦ v ∉ s ∧ s.card = 3

/-- The complex is the cone from the vertex `v` over a closed connected surface of triangles, and
a manifold off `v`. -/
structure IsConeOnSurface [DecidableEq E] : Prop where
  finite : K₀.faces.Finite
  vertex_mem : {v} ∈ K₀.faces
  insert_mem : ∀ s ∈ K₀.faces, insert v s ∈ K₀.faces
  card_le : ∀ s ∈ K₀.faces, s.card ≤ 4
  exists_triangle : ∀ s ∈ K₀.faces, v ∉ s → ∃ t ∈ baseTriangles K₀ v finite, s ⊆ t
  isSurface : TriangleSurface.IsSurface (baseTriangles K₀ v finite)
  boundary_eq : TriangleSurface.boundary (baseTriangles K₀ v finite) = ∅
  isConnected : TriangleSurface.IsConnected (baseTriangles K₀ v finite)
  exists_chart : ∀ x ∈ K₀.space, x ≠ v → ∃ U f, IsPLChartOn 3 K₀.space U f ∧ x ∈ U

/-- A subdivision with no value zero at a vertex, all the vertices on the base having the sign
`pos` and `v` being negative. -/
structure IsSignedSubdivision (pos : Prop) : Prop where
  finite : K.faces.Finite
  subdivision : IsSubdivision K K₀
  ne_zero : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0
  vertex_neg : P v < 0
  base_sign : ∀ s ∈ K.faces, ∀ w ∈ s, w ∈ baseSet K₀ v → (0 < P w ↔ pos)

/-- The side of the vertex is a cone over the level, by a map which is the identity on the level
and carries the vertex to the apex. -/
def IsConeLike : Prop :=
  ∃ h : E → E × ℝ, IsPiecewiseAffineBijOn h (nonposSet K P)
      (coneOver (((0 : E), (1 : ℝ))) ((fun y ↦ (y, (0 : ℝ))) '' levelSet K P)) ∧
    (∀ y ∈ levelSet K P, h y = (y, 0)) ∧ h v = (0, 1)

/-- Both sides of the level of `P'` on `K'` are carried piecewise affinely onto those of `P` on
`K`, levels to levels, the vertex and the base being kept. -/
def SameRegions (K' : SimplicialComplex ℝ E) (P' : E → ℝ) : Prop :=
  (∃ g : E → E, IsPiecewiseAffineBijOn g (nonposSet K' P') (nonposSet K P) ∧
      g '' levelSet K' P' = levelSet K P ∧ g v = v) ∧
    ∃ g : E → E, IsPiecewiseAffineBijOn g (nonnegSet K' P') (nonnegSet K P) ∧
      g '' levelSet K' P' = levelSet K P ∧ ∀ y ∈ baseSet K₀ v, g y = y

/-- Two vertices of the same sign are joined by an edge in a given set. -/
def SameSignAdj [DecidableEq E] (A : Set E) (a b : E) : Prop :=
  a ∈ A ∧ b ∈ A ∧ {a, b} ∈ K.faces ∧ (0 < P a ↔ 0 < P b)

/-- A vertex of the subdivision in a given set. -/
abbrev VertexIn (A : Set E) : Type _ :=
  {a : E // {a} ∈ K.faces ∧ a ∈ A}

variable [DecidableEq E]

open Classical in
/-- The crossed edges on the segments from `v`, then the pieces of one sign in the triangles from
`v`. -/
def weight (hK₀ : K₀.faces.Finite) (hK : K.faces.Finite) : ℕ ×ₗ ℕ :=
  toLex
    ((hK.toFinset.filter fun e : Finset E ↦ e.card = 2 ∧ (∃ a ∈ e, 0 < P a) ∧ (∃ a ∈ e, P a < 0) ∧
        ∃ s ∈ K₀.faces, v ∈ s ∧ s.card = 2 ∧
          (e : Set E) ⊆ convexHull ℝ (s : Set E)).card,
      ∑ s ∈ hK₀.toFinset.filter (fun s ↦ v ∈ s ∧ s.card = 3),
        Nat.card (Quot fun a b : VertexIn K (convexHull ℝ (s : Set E)) ↦
          SameSignAdj K P (convexHull ℝ (s : Set E)) a b))

/-- The level is in normal form: in each triangle from `v`, each piece of one sign either meets the
opposite edge or `v`, or meets both segments from `v`. -/
def IsNormal : Prop :=
  ∀ s ∈ K₀.faces, v ∈ s → s.card = 3 → ∀ a : VertexIn K (convexHull ℝ (s : Set E)),
    let Linked := fun b : E ↦
      Relation.ReflTransGen (SameSignAdj K P (convexHull ℝ (s : Set E))) a b
    (∃ b, Linked b ∧ (b = v ∨ b ∈ convexHull ℝ ((s.erase v : Finset E) : Set E))) ∨
      ∀ w ∈ s, w ≠ v → ∃ b, Linked b ∧ b ∈ segment ℝ v w

section

omit [DecidableEq E]
variable [LinearOrder E]

/-- The combinatorial level surface: the frontier of the positive vertices in the tetrahedra. -/
abbrev levelSurface (hK : K.faces.Finite) : Finset (Finset (E × E)) :=
  TriangleSurface.frontier (topFaces hK 3) (posVertices K P hK)

end

end Canon.Ends
