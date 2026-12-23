import Canon.Cluster.MTriangulationQuiver

/-!
# The seed of an `m`-triangulation with its frozen vertices

Fock and Goncharov attach coordinates of decorated `SL_m` local systems to all vertices of the
`m`-triangulation of an ideal triangulation but the marked points.  Those on boundary intervals
are frozen: the seed is mutated at the inner vertices only.

## Main definitions

* `GarsideBaxter.SeedVertex`: the vertices of the `m`-triangulation off the marked points.
* `GarsideBaxter.SeedVertex.ofInner`: the inner vertices among them.
* `GarsideBaxter.SeedVertex.ofFace`: the seed vertex at a vertex of a face.
* `GarsideBaxter.innerSeedVertices`: the exchangeable ones, the image of the inner vertices.
* `GarsideBaxter.seedExchange`: the exchange matrix on all of them.
-/

open Cluster

namespace GarsideBaxter

variable {S F E : Type*} [TopologicalSpace S]

/-- The **seed vertices** of the `m`-triangulation of glued triangles: the vertices of the
`m`-triangulation other than the marked points.  They are the vertices inside the faces and the
`m - 1` vertices inside each edge, on internal edges and on boundary intervals alike.

See more: fock-goncharov-moduli-local-systems p.29
Convention: this is the set of (1.27), the vertices at the marked points left out; a vertex is the class of the vertices of the faces that the gluing identifies. Generalisation: any labelling of sides; only if each edge has one or two sides is the quotient a surface. -/
def SeedVertex (side : F → Fin 3 → E) (m : ℕ) : Type _ :=
  Quot (VertexGlued side m)

namespace SeedVertex

variable {side : F → Fin 3 → E} {m : ℕ}

noncomputable instance [Finite F] : Fintype (SeedVertex side m) :=
  haveI : Finite (SeedVertex side m) := inferInstanceAs (Finite (Quot _))
  Fintype.ofFinite _

noncomputable instance : DecidableEq (SeedVertex side m) :=
  Classical.decEq _

/-- The weight that is `1` at the point of the surface at which a seed vertex lies and `0` at
the other small vertices. -/
noncomputable def weight (T : Surface.IdealTriangulation S F E) (u : SeedVertex T.side m) :
    T.smallVertices m → ℤ :=
  Set.indicator
    ((fun a : F × TriangleVertex m => T.smallVertex a.1 a.2.toSmallVertex) ''
      {a | Quot.mk _ a = u}) 1

/-- The **seed vertex at a vertex of a face**: each triangle of the triangulation is
`m`-triangulated, and the vertex `p` of that of the face `f` is this vertex of the
`m`-triangulation of the surface.

See more: fock-goncharov-moduli-local-systems p.28
See more: fock-goncharov-moduli-local-systems p.29
Convention: a vertex of a face has the weights (x, z, y) at the corners 0, 1, 2, counterclockwise, and is sent to its class under the gluing; the corners of a face are no vertices, as in (1.27). -/
def ofFace (f : F) (p : TriangleVertex m) : SeedVertex side m :=
  Quot.mk _ (f, p)

/-- The **inclusion** of the inner vertices among the seed vertices, `J_m^T` inside `I_m^T`.

See more: fock-goncharov-moduli-local-systems p.29
Convention: both are classes of the vertices of the faces, and a class is sent to itself. -/
def ofInner (u : InnerVertex side m) : SeedVertex side m :=
  u.1

end SeedVertex

/-- The **exchangeable vertices** of the seed: the inner vertices, those on no boundary interval.

See more: fock-goncharov-moduli-local-systems p.29
Convention: as a subset of the seed vertices it is `J_m^T` inside `I_m^T`; the others are frozen. -/
noncomputable def innerSeedVertices [Fintype F] (side : F → Fin 3 → E) (m : ℕ) :
    Finset (SeedVertex side m) :=
  Finset.univ.image SeedVertex.ofInner

/-- The **exchange matrix of the seed** of an `m`-triangulation on all its vertices, frozen ones
included: the number of oriented internal edges from one vertex to another less the number of
those in the opposite direction.  On the inner vertices it is `Cluster.mTriangulationExchange`.

See more: fock-goncharov-moduli-local-systems p.29
See more: fock-goncharov-moduli-local-systems p.28
Convention: ε of (1.28): only edges inside the faces count, so the entries between frozen vertices are integers as well; the corners `0, 1, 2` of a face follow each other counterclockwise. -/
noncomputable def seedExchange [Fintype F] (T : Surface.IdealTriangulation S F E) (m : ℕ) :
    Matrix (SeedVertex T.side m) (SeedVertex T.side m) ℤ :=
  Matrix.of fun u w => T.exchangeForm m (u.weight T) (w.weight T)

end GarsideBaxter
