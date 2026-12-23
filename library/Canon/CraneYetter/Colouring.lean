/-
Colourings of an ordered triangulation for the Crane–Yetter state sum.
-/
import Canon.SimplicialComplex.Ordered

/-!
# Colourings of ordered triangulations

The state sum of Crane, Kauffman and Yetter runs over the colourings of a triangulation with
ordered vertices: a label on every triangle and on every tetrahedron, and on every
tetrahedron two basis vectors of coupling spaces.  Here the set of labels is a type `I`, and
the basis of the coupling space of the labels `a`, `b`, `c` is indexed by a type `ι a b c`.

* `CraneYetter.Colouring K I ι`: the colourings of the complex `K`.
* `CraneYetter.Colouring.face`, `CraneYetter.Colouring.tet`, `CraneYetter.Colouring.plus`,
  `CraneYetter.Colouring.minus`: the four parts of a colouring.
-/

namespace CraneYetter

open PreAbstractSimplicialComplex

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {I : Type*}
  {ι : I → I → I → Type*}

/-- The colourings of a complex `K` with linearly ordered vertices, for a set of labels `I`
and index sets `ι a b c` of bases of the coupling spaces from `a ⊗ b` to `c`: a label on
every triangle, a label on every tetrahedron, and on every tetrahedron `τ` with vertices
`a < b < c < d` an index of the basis for the labels of the faces `{b, c, d}` and
`{a, b, d}` and of `τ`, and an index of the basis for the labels of the faces `{a, c, d}`
and `{a, b, c}` and of `τ`. -/
def Colouring (K : PreAbstractSimplicialComplex V) (I : Type*) (ι : I → I → I → Type*) :
    Type _ :=
  Σ (face : K.OrdTriangle → I) (tet : K.OrdTetrahedron → I),
    (∀ τ : K.OrdTetrahedron, ι (face τ.face0) (face τ.face2) (tet τ)) ×
      (∀ τ : K.OrdTetrahedron, ι (face τ.face1) (face τ.face3) (tet τ))

namespace Colouring

/-- The label of a triangle in a colouring. -/
abbrev face (c : Colouring K I ι) : K.OrdTriangle → I :=
  c.1

/-- The label of a tetrahedron in a colouring. -/
abbrev tet (c : Colouring K I ι) : K.OrdTetrahedron → I :=
  c.2.1

/-- The basis vector of a colouring that couples the faces `{b, c, d}` and `{a, b, d}` of a
tetrahedron `a < b < c < d` to the tetrahedron. -/
abbrev plus (c : Colouring K I ι) (τ : K.OrdTetrahedron) :
    ι (c.face τ.face0) (c.face τ.face2) (c.tet τ) :=
  c.2.2.1 τ

/-- The basis vector of a colouring that couples the faces `{a, c, d}` and `{a, b, c}` of a
tetrahedron `a < b < c < d` to the tetrahedron. -/
abbrev minus (c : Colouring K I ι) (τ : K.OrdTetrahedron) :
    ι (c.face τ.face1) (c.face τ.face3) (c.tet τ) :=
  c.2.2.2 τ

end Colouring

end CraneYetter
