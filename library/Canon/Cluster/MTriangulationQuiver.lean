import Canon.Cluster.TriangulationQuiver
import Canon.QuantumTrace.SLn.NTriangulation
import Mathlib.Data.Fintype.Quotient

/-!
# The quiver of the `m`-triangulation of a triangulated surface

For an ideal triangulation of a decorated surface the `m`-triangulations of the faces agree on
the common sides.  Fock and Goncharov attach a cluster coordinate to every vertex of the resulting
graph that lies on an internal edge or inside a face; their exchange matrix counts the oriented
edges of this graph between these vertices.

The vertices `0, 1, 2` of a face follow each other counterclockwise, so they are the corners
`A`, `C`, `B` of `Cluster.TriangleVertex`.

## Main definitions

* `Cluster.InnerVertex`: the vertices with coordinates.
* `Cluster.mTriangulationExchange`: the exchange matrix on them.
-/

namespace Cluster

variable {S F E : Type*} [TopologicalSpace S]

/-- The weight of the vertex `i` of a face at a point of its `m`-triangulation. -/
def faceWeight {m : ℕ} (p : TriangleVertex m) : Fin 3 → ℕ :=
  ![p.x, p.z, p.y]

/-- Two vertices of the `m`-triangulations of faces are glued: they lie on two sides with the same
edge and correspond under the gluing of these sides, which opposes their directions. -/
def VertexGlued (side : F → Fin 3 → E) (m : ℕ) (a b : F × TriangleVertex m) : Prop :=
  ∃ k l : Fin 3, (a.1, k) ≠ (b.1, l) ∧ side a.1 k = side b.1 l ∧
    faceWeight a.2 (k + 2) = 0 ∧ faceWeight b.2 (l + 2) = 0 ∧
    faceWeight b.2 l = faceWeight a.2 (k + 1) ∧ faceWeight b.2 (l + 1) = faceWeight a.2 k

/-- A vertex of the `m`-triangulation of a triangulated surface is **inner** when it is not on a
boundary interval: every side of a face that it lies on is glued to another side.  These vertices
are the `m - 1` points of every internal edge and the `(m - 1)(m - 2)/2` points inside every face.

See more: fock-goncharov-moduli-local-systems p.29
Convention: for `side` the labelling of an ideal triangulation `T` this is the set `J_m^T`: boundary intervals and marked points are left out. Generalisation: any labelling of sides; only if each edge has one or two sides is the quotient a surface. -/
def InnerVertex (side : F → Fin 3 → E) (m : ℕ) : Type _ :=
  {v : Quot (VertexGlued side m) // ∀ a, Quot.mk _ a = v → ∀ k : Fin 3,
    faceWeight a.2 (k + 2) = 0 → ∃ q : F × Fin 3, q ≠ (a.1, k) ∧ side q.1 q.2 = side a.1 k}

namespace InnerVertex

variable {side : F → Fin 3 → E} {m : ℕ}

instance [Finite F] : Finite (Quot (VertexGlued side m)) :=
  Finite.of_surjective _ Quot.mk_surjective

noncomputable instance [Finite F] : Fintype (InnerVertex side m) :=
  haveI : Finite (InnerVertex side m) := inferInstanceAs (Finite (Subtype _))
  Fintype.ofFinite _

noncomputable instance : DecidableEq (InnerVertex side m) :=
  Classical.decEq _

end InnerVertex

namespace TriangleVertex

/-- The same point as a small vertex of the face, with the weights of the corners `0, 1, 2`. -/
def toSmallVertex {m : ℕ} (p : TriangleVertex m) : Surface.SmallVertex m :=
  ⟨![⟨p.x, p.x_lt⟩, ⟨p.z, p.z_lt⟩, ⟨p.y, p.y_lt⟩], by
    have := p.sum_eq
    simp
    omega⟩

end TriangleVertex

/-- The weight that is `1` at the point of the surface at which an inner vertex lies, the common
image of the vertices of the faces that are glued to it, and `0` at the other small vertices. -/
noncomputable def InnerVertex.weight (T : Surface.IdealTriangulation S F E) {m : ℕ}
    (u : InnerVertex T.side m) : T.smallVertices m → ℤ :=
  Set.indicator
    ((fun a : F × TriangleVertex m => T.smallVertex a.1 a.2.toSmallVertex) ''
      {a | Quot.mk _ a = u.1}) 1

/-- The **exchange matrix of the Poisson coordinates** of the `m`-triangulation of an ideal
triangulation `T`: the restriction to `J_m^T` of Fock and Goncharov's function `ε` of (1.28), that
is the coefficients `ε_{j₁ j₂}` in their bracket `{X_{j₁}, X_{j₂}}` of (1.29).  At two inner
vertices it is the number of oriented edges from the first to the second less the number of those
in the opposite direction, the form `Surface.IdealTriangulation.exchangeForm` at the two vertices.
The oriented edges are those inside the faces; such an edge is parallel to one of the sides of its
face and runs like that side, from the corner `k` to the corner `k + 1`.  The matrix is a block of
`ε`, which is all of it off the marked points only for a surface without boundary intervals.

See more: fock-goncharov-moduli-local-systems p.29
See more: fock-goncharov-moduli-local-systems p.28
Convention: the block of ε of (1.28) on `J_m^T`, as in (1.29), not all of ε (that is `exchangeForm`; off marked points `GarsideBaxter.seedExchange`); corners `0, 1, 2` of each face run counterclockwise, edges like the sides so directed; self-folded faces get the same count. -/
noncomputable def mTriangulationExchange [Fintype F] (T : Surface.IdealTriangulation S F E)
    (m : ℕ) : Matrix (InnerVertex T.side m) (InnerVertex T.side m) ℤ :=
  Matrix.of fun u w => T.exchangeForm m (u.weight T) (w.weight T)

end Cluster
