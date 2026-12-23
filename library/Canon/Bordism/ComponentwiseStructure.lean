/-
Componentwise signature structures on the bordisms of dimensions one, two and three.
-/
import Canon.Bordism.Signature

/-!
# Componentwise signature structures on bordisms

A bordism of the bordism bicategory of dimensions one, two and three is a closed oriented
1-manifold, an oriented surface between two of them, or an oriented 3-dimensional bordism with
corners between two such surfaces.  A componentwise signature structure on it gives every
connected component a bounding manifold of its own, of one dimension more.

## Main definitions

* `BordismB.CSig.PlainBordism`: the bordisms of the three dimensions, which have not yet
  been given bounding manifolds of their own; those of their boundary pieces are given.
* `BordismB.CSig.StructureOn W`: the componentwise signature structures on the bordism `W`.

## Implementation notes

The structures on the three kinds of bordisms are the data which make them cells of the
componentwise-signature bordism bicategory: a structure on a 1-manifold makes it an object
`BordismB.CSig.Obj`, a structure on a surface makes it a 1-morphism `BordismB.CSig.Hom`, and a
structure on a 3-dimensional bordism makes it a representative `BordismB.CSig.TwoHom` of a
2-morphism.  So a structure on `W` is given as such a cell together with the fact that the
bordism in it is `W`.
-/

noncomputable section

namespace BordismB

namespace CSig

/-- The bordisms of dimension one, two or three, before they are given bounding manifolds of
their own: a closed oriented 1-manifold; or an oriented surface between two closed oriented
1-manifolds; or an oriented 3-dimensional bordism with corners between two oriented surfaces
with the same ends.  The boundary pieces of a surface, and of a 3-dimensional bordism, are given
with their bounding manifolds: the two ends of the surface are objects `A` and `B`, and the two
surfaces are 1-morphisms `f` and `g` between them. -/
def PlainBordism : Type 1 :=
  ClosedOrientedManifold 1 ⊕ (Σ A B : Obj, BordismB A.manifold B.manifold) ⊕
    Σ (A B : Obj) (f g : Hom A B), TwoBordism f.bordism g.bordism

/-- A closed oriented 1-manifold, as a bordism of dimension one. -/
def PlainBordism.curve (Y : ClosedOrientedManifold 1) : PlainBordism :=
  .inl Y

/-- An oriented surface from the 1-manifold of `A` to the 1-manifold of `B`, as a bordism of
dimension two. -/
def PlainBordism.surface {A B : Obj} (S : BordismB A.manifold B.manifold) : PlainBordism :=
  .inr (.inl ⟨A, B, S⟩)

/-- An oriented 3-dimensional bordism with corners from the surface of `f` to the surface of
`g`, as a bordism of dimension three. -/
def PlainBordism.threefold {A B : Obj} {f g : Hom A B} (X : TwoBordism f.bordism g.bordism) :
    PlainBordism :=
  .inr (.inr ⟨A, B, f, g, X⟩)

/-- The object `A` is the closed oriented 1-manifold `Y` with a bounding surface. -/
def Obj.IsOver (A : Obj) (Y : ClosedOrientedManifold 1) : Prop :=
  A.manifold = Y

/-- The 1-morphism `f` is the oriented surface `S` with a bounding 3-manifold. -/
def Hom.IsOver {A B : Obj} (f : Hom A B) (S : BordismB A.manifold B.manifold) : Prop :=
  f.bordism = S

/-- The representative `x` of a 2-morphism is the 3-dimensional bordism `X` with a bounding
4-manifold. -/
def TwoHom.IsOver {A B : Obj} {f g : Hom A B} (x : TwoHom f g)
    (X : TwoBordism f.bordism g.bordism) : Prop :=
  x.bordism = X

/-- A **componentwise signature structure** on a bordism `W` of dimension `d = 1`, `2` or `3`
of the bordism bicategory of dimensions one, two and three: every connected component of `W`
is given a bounding manifold of its own, a compact oriented manifold of dimension `d + 1`
whose boundary contains that component, and is that component when it has no boundary.

* On a closed oriented 1-manifold `Y`: a compact oriented surface with boundary `Y` each of
  whose connected components contains exactly one component of `Y`.  With it `Y` is an object
  `BordismB.CSig.Obj`.
* On an oriented surface `S` between the 1-manifolds of `A` and `B`: a compact oriented
  3-manifold whose boundary is the closed surface made of `S` and of the bounding surfaces of
  `A` and `B` (`BordismB.CSig.IsClosedUpSurface`), each of whose connected components contains
  exactly one component of that closed surface.  With it `S` is a 1-morphism
  `BordismB.CSig.Hom A B`.
* On a 3-dimensional bordism with corners `X` between the surfaces of `f` and `g`: a compact
  oriented 4-manifold whose boundary is the closed 3-manifold made of `X`, of the bounding
  3-manifolds of `f` and `g` and of the cylinders over the bounding surfaces of `A` and `B`
  (`BordismB.CSig.IsClosedUpBordism`), each of whose connected components contains exactly one
  component of that closed 3-manifold.  With it `X` is a representative
  `BordismB.CSig.TwoHom f g` of a 2-morphism.

See more: bdsv-modular-categories-bordism p.2
See more: bdsv-modular-categories-bordism p.2
See more: bdsv-extended-3d-bordism-modular-objects p.7
Convention: the bounding manifolds of the components are given as one manifold, each of whose components contains exactly one component of what it bounds; for a bordism with boundary, the bounding manifolds of its boundary pieces are given first, and its own bounds the bordism closed up by them. -/
def StructureOn : PlainBordism → Type 1
  | .inl Y => {A : Obj // A.IsOver Y}
  | .inr (.inl ⟨A, B, S⟩) => {f : Hom A B // f.IsOver S}
  | .inr (.inr ⟨_, _, f, g, X⟩) => {x : TwoHom f g // x.IsOver X}

end CSig

end BordismB
