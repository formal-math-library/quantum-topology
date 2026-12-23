/-
Quivers of triangulated surfaces for framed `PGL_m` local systems (Fock and Goncharov).
-/
import Canon.Lemmas.Cluster.TorusModel
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

/-!
# The quiver of an `m`-triangulated triangle, amalgamation and flips

For an ideal triangle `ABC`, whose corners `A`, `B`, `C` follow each other clockwise (as in the
figure of Schrader and Shapiro, `A` bottom left, `B` at the top, `C` bottom right), the cluster
coordinates of framed `PGL_m` local systems are labelled by the integer points `(x, y, z)` with
`x + y + z = m`, all three less than `m`: the vertices of the `m`-triangulation other than the
corners.  The quiver has an arrow of weight `1` along every step by `B - A`, `C - B` or `A - C`
inside the triangle and one of weight `1 / 2` along the steps on its sides.  The quiver of a
triangulated surface is obtained from those of its triangles by amalgamation, the push-forward
of matrices along the identification of vertices.

The quiver of a triangle has the exchange matrix `ε`, its weighted adjacency matrix.  The quantum
torus has `X u * X w = q ^ (2 ε w u) X w * X u`, and the integers `W u w = 2 ε w u` are what is
amalgamated here: with `v ^ 2 = q` this torus is `Skein.QuantumTorus k v (Cluster.quiverForm W)`.
An arrow `u → w` of weight `r` contributes `-2 r` to the entry at `(u, w)`.

## Main definitions

* `Cluster.TriangleVertex m`: the vertices of the quiver of a triangle.
* `Cluster.triangleExchange m`: its exchange matrix `ε`.
* `Cluster.triangleMatrix m`: the exponents `2 ε r p` of its quantum torus.
* `Cluster.amalgamate g M`: the amalgamation of the matrix `M` along the map `g`.
* `Cluster.Flip.upper`, `Cluster.Flip.lower`, `Cluster.Flip.mutations`: the two new triangles and
  the mutation sequence of a flip of two triangles.
-/

namespace Cluster

open Skein

/-- The vertices of the quiver of an `m`-triangulated triangle `ABC`: the points `(x, y, z)` of
natural numbers with `x + y + z = m` other than the three corners, so that each of `x`, `y`, `z`
is less than `m`.  Here `x`, `y`, `z` are the weights of the corners `A`, `B`, `C`.

See more: schrader-shapiro-cluster-realization-u p.6 -/
@[ext]
structure TriangleVertex (m : ℕ) : Type where
  /-- The vertex with the given weights of the three corners. -/
  of ::
  /-- The weight of the corner `A`. -/
  x : ℕ
  /-- The weight of the corner `B`. -/
  y : ℕ
  /-- The weight of the corner `C`. -/
  z : ℕ
  /-- The three weights add up to `m`, and none of them is `m`. -/
  valid : x + y + z = m ∧ x < m ∧ y < m ∧ z < m
deriving DecidableEq

namespace TriangleVertex

variable {m : ℕ}

/-- The three weights add up to `m`. -/
theorem sum_eq (p : TriangleVertex m) : p.x + p.y + p.z = m := p.valid.1

/-- The weight of `A` is less than `m`. -/
theorem x_lt (p : TriangleVertex m) : p.x < m := p.valid.2.1

/-- The weight of `B` is less than `m`. -/
theorem y_lt (p : TriangleVertex m) : p.y < m := p.valid.2.2.1

/-- The weight of `C` is less than `m`. -/
theorem z_lt (p : TriangleVertex m) : p.z < m := p.valid.2.2.2

/-- A vertex is the triple of its weights. -/
def equivFin : {p : Fin m × Fin m × Fin m // (p.1 : ℕ) + p.2.1 + p.2.2 = m} ≃ TriangleVertex m where
  toFun p := of p.1.1 p.1.2.1 p.1.2.2 ⟨p.2, p.1.1.isLt, p.1.2.1.isLt, p.1.2.2.isLt⟩
  invFun p := ⟨(⟨p.x, p.x_lt⟩, ⟨p.y, p.y_lt⟩, ⟨p.z, p.z_lt⟩), p.sum_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A triangle has finitely many vertices. -/
instance : Fintype (TriangleVertex m) := Fintype.ofEquiv _ equivFin

/-- The same point read in the triangle `BCA`: a labelling `f` of the triangle `ABC` becomes the
labelling `fun p => f p.fromBCA` of the triangle `BCA`. -/
def fromBCA (p : TriangleVertex m) : TriangleVertex m :=
  of p.z p.x p.y ⟨by have := p.sum_eq; omega, p.z_lt, p.x_lt, p.y_lt⟩

/-- The same point read in the triangle `CAB`: a labelling `f` of the triangle `ABC` becomes the
labelling `fun p => f p.fromCAB` of the triangle `CAB`. -/
def fromCAB (p : TriangleVertex m) : TriangleVertex m :=
  of p.y p.z p.x ⟨by have := p.sum_eq; omega, p.y_lt, p.z_lt, p.x_lt⟩

end TriangleVertex

/-- Twice the weight of the arrow `p → r` of the quiver of an `m`-triangulated triangle `ABC`:
for `r - p` one of `B - A`, `C - B`, `A - C` it is `2` if the step lies inside the triangle and
`1` if it lies on a side, that is, if `p` and `r` have a weight `0` in common; otherwise `0`. -/
def triangleArrow {m : ℕ} (p r : TriangleVertex m) : ℤ :=
  if (r.x + 1 = p.x ∧ r.y = p.y + 1 ∧ r.z = p.z) ∨ (r.x = p.x ∧ r.y + 1 = p.y ∧ r.z = p.z + 1) ∨
      (r.x = p.x + 1 ∧ r.y = p.y ∧ r.z + 1 = p.z) then
    if (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0) ∨ (p.z = 0 ∧ r.z = 0) then 1 else 2
  else 0

/-- The exchange matrix `ε` of the quiver of an `m`-triangulated triangle `ABC`, with corners in
clockwise order: its weighted adjacency matrix, so that `ε p r` is the weight of the arrows from
`p` to `r` less that of the arrows from `r` to `p`.  The arrows run by `B - A`, `C - B` and
`A - C`; those inside the triangle have weight `1`, those along the sides weight `1 / 2`.

See more: schrader-shapiro-cluster-realization-u p.6; schrader-shapiro-cluster-realization-u p.4 -/
def triangleExchange (m : ℕ) : Matrix (TriangleVertex m) (TriangleVertex m) ℚ :=
  Matrix.of fun p r => ((triangleArrow p r - triangleArrow r p : ℤ) : ℚ) / 2

/-- The exponents in the relations of the quantum torus algebra of an `m`-triangulated triangle:
the entry at `(p, r)` is the integer `2 ε r p` of `X p * X r = q ^ (2 ε r p) X r * X p`, for its
exchange matrix `ε = triangleExchange m`.  A dashed arrow `p → r` gives `-1`.  In the drawing with
the point `(x, y, z)` at `(y + 2 z, y)`, that is `A = (0, 0)`, `B = (m, m)`, `C = (2 m, 0)`, the
arrows go right upwards, right downwards and left: counterclockwise around the white triangles.

See more: schrader-shapiro-cluster-realization-u p.6; schrader-shapiro-cluster-realization-u p.5
Convention: these are the exponents `2 ε r p` at `(p, r)` of the displayed relation `X_i X_j = q ^ (2 ε_ji) X_j X_i` (`triangleMatrix_eq_two_mul`); the orientation of the plane is that of the page's figure, `A` bottom left, `B` top, `C` bottom right, so `A → B → C` is clockwise (it is counterclockwise seen from the normal `(1, 1, 1)`, the other side) and the arrows along `B - A`, `C - B`, `A - C` go clockwise on the sides and counterclockwise around the white, inverted triangles. -/
def triangleMatrix (m : ℕ) : Matrix (TriangleVertex m) (TriangleVertex m) ℤ :=
  Matrix.of fun p r => triangleArrow r p - triangleArrow p r

/-- The exponent at `(p, r)` is the doubled weight of the arrows from `r` to `p` less that of
those from `p` to `r`. -/
theorem triangleMatrix_apply {m : ℕ} (p r : TriangleVertex m) :
    triangleMatrix m p r = triangleArrow r p - triangleArrow p r :=
  rfl

/-- The exponent at `(p, r)` is twice the entry at `(r, p)` of the exchange matrix. -/
theorem triangleMatrix_eq_two_mul {m : ℕ} (p r : TriangleVertex m) :
    (triangleMatrix m p r : ℚ) = 2 * triangleExchange m r p := by
  simp only [triangleMatrix, triangleExchange, Matrix.of_apply]
  ring

/-- The skew-symmetric form on exponents given by a doubled exchange matrix `W`, with Gram matrix
`W` in the standard basis.  The quantum torus of a quiver is `Skein.QuantumTorus k v` of this
form: with `v ^ 2 = q` it has `X u X w = q ^ (W u w) X w X u`.

See more: schrader-shapiro-cluster-realization-u p.5
Convention: stated for every integer matrix; the source's `W` is skew-symmetric. -/
def quiverForm {I : Type*} [Fintype I] (W : Matrix I I ℤ) : (I → ℤ) →+ (I → ℤ) →+ ℤ :=
  TorusModel.form W

/-- The value of the form of a matrix. -/
theorem quiverForm_apply {I : Type*} [Fintype I] (W : Matrix I I ℤ) (a b : I → ℤ) :
    quiverForm W a b = ∑ i, a i * ∑ j, W i j * b j :=
  rfl

/-- The amalgamation of a quiver along a map `g` of its vertices: the vertices with the same
image are identified and the weights of the arrows between the images are added.

See more: schrader-shapiro-cluster-realization-u p.7
Convention: `M` is a doubled exchange matrix, `2 ε` or its transpose as for `triangleMatrix`, so weights `1/2` are allowed and entries are integers; the source's two quivers are one here, their disjoint union, and `g` is the identification map, any map of finite sets being allowed. -/
def amalgamate {I J : Type*} [Fintype I] [DecidableEq J] (g : I → J) (M : Matrix I I ℤ) :
    Matrix J J ℤ :=
  Matrix.of fun a b => ∑ i with g i = a, ∑ j with g j = b, M i j

/-- The form of an amalgamation is the pull-back of the form along the identification map. -/
theorem form_amalgamate {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (g : I → J)
    (M : Matrix I I ℤ) (a b : J → ℤ) :
    quiverForm M (a ∘ g) (b ∘ g) = quiverForm (amalgamate g M) a b := by
  simp only [quiverForm_apply, amalgamate, Matrix.of_apply, Function.comp_apply, Finset.mul_sum,
    Finset.sum_mul]
  symm
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]

namespace Flip

variable {m : ℕ} {I : Type*} (T₁ T₂ : TriangleVertex m → I)

/-- The upper new triangle of a flip.  The old triangles are `T₁ = NSW` and `T₂ = SNE`, which
share the diagonal `NS` of the quadrilateral `NESW`; the new one is `WNE`, and each vertex keeps
its label and its place in the quadrilateral.  The labellings
are meant to agree on the diagonal, `T₁ (a, b, 0) = T₂ (b, a, 0)`. -/
def upper (p : TriangleVertex m) : I :=
  if h : p.z ≤ p.x then
    T₁ (.of (p.y + p.z) p.z (p.x - p.z)
      (by have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt; omega))
  else
    T₂ (.of p.x (p.x + p.y) (p.z - p.x)
      (by have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt; omega))

/-- The lower new triangle of a flip.  The old triangles are `T₁ = NSW` and `T₂ = SNE`, which
share the diagonal `NS` of the quadrilateral `NESW`; the new one is `ESW`, and each vertex keeps
its label and its place in the quadrilateral.  The labellings
are meant to agree on the diagonal, `T₁ (a, b, 0) = T₂ (b, a, 0)`. -/
def lower (p : TriangleVertex m) : I :=
  if h : p.x ≤ p.z then
    T₁ (.of p.x (p.x + p.y) (p.z - p.x)
      (by have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt; omega))
  else
    T₂ (.of (p.y + p.z) p.z (p.x - p.z)
      (by have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt; omega))

/-- The centre of the square `(a, b)` in the `i`-by-`(m - i)` rectangle of the step `i` of a
flip, for `i = s + 1`, `a < i` and `b < m - i`: it is in `T₁` if it is on the diagonal or west of
it, and in `T₂` otherwise. -/
def squareCentre (s : Fin (m - 1)) (a : Fin ((s : ℕ) + 1)) (b : Fin (m - 1 - (s : ℕ))) : I :=
  if h : 2 * (a : ℕ) ≤ s then
    T₁ (.of (a + b + 1) (m - 1 - s + a - b) (s - 2 * a)
      (by have := s.isLt; have := a.isLt; have := b.isLt; omega))
  else
    T₂ (.of (m - 1 - a - b) (s + 1 - a + b) (2 * a - s)
      (by have := s.isLt; have := a.isLt; have := b.isLt; omega))

/-- The mutation sequence of the flip of the diagonal shared by `T₁ = NSW` and `T₂ = SNE`: for
`i = 1, …, m - 1` in turn, the centres of the squares of the rectangle with sides `i` and `m - i`
inscribed in the quadrilateral, the side `m - i` along the diagonal.  The first step consists of
the vertices on the old diagonal, the last of those on the new one.

See more: schrader-shapiro-cluster-realization-u p.7
Convention: the labellings agree on the diagonal, `T₁ (a, b, 0) = T₂ (b, a, 0)`; within a step, where the source says that the order does not matter, the centres are listed west to east and, in each column, south to north. -/
def mutations : List I :=
  (List.finRange (m - 1)).flatMap fun (s : Fin (m - 1)) =>
    (List.finRange ((s : ℕ) + 1)).flatMap fun a =>
      (List.finRange (m - 1 - (s : ℕ))).map fun b => squareCentre T₁ T₂ s a b

end Flip

end Cluster
