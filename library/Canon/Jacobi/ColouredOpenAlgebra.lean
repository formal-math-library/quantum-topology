import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.StackLaws
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The algebra of coloured open Jacobi diagrams

A `p`-coloured Jacobi diagram is a uni-trivalent graph in which every component has a univalent
vertex, with a cyclic order at each trivalent vertex and one of `p` colours at each univalent
vertex. The classes of these diagrams modulo the relations AS and IHX span the space `B(p)`,
and the disjoint union of diagrams makes it an algebra, whose unit is the empty diagram. For one
colour it is the algebra `B` of open Jacobi diagrams.

## Main definitions

* `Jacobi.colouredOpenAlgebra k p`: the algebra `B(p)` over the ring `k`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

/-- The `p` colours that the univalent vertices of a `p`-coloured diagram carry, numbered from
`0` to `p - 1`. -/
abbrev Colour (p : ℕ) : Type :=
  Fin p

/-- The kinds of the sites of a `p`-coloured diagram: the sites are the `p` colours, and each of
them is a free colour, at which the legs are not ordered and no further relation is imposed. -/
def colourKinds (p : ℕ) : Colour p → SiteKind :=
  fun _ => SiteKind.asterisk

theorem colourKinds_free (p : ℕ) :
    ∀ s, colourKinds p s = SiteKind.interval ∨ colourKinds p s = SiteKind.asterisk := fun _ => by
  unfold colourKinds
  decide

variable (k : Type*) [CommRing k] (p : ℕ)

/-- The ring of `p`-coloured open Jacobi diagrams: the product of the classes of two diagrams is
the class of their disjoint union, in which a leg keeps its colour, and the unit is the class of
the empty diagram. -/
instance colouredRing : Ring (TangleSpace k (colourKinds p)) :=
  { (inferInstance : AddCommGroup (TangleSpace k (colourKinds p))) with
    mul := fun a b => stack k (colourKinds p) (colourKinds_free p) a b
    one := of k (colourKinds p) (empty _)
    left_distrib := fun a b c => map_add _ b c
    right_distrib := fun a b c => LinearMap.map_add₂ _ a b c
    zero_mul := fun a => LinearMap.map_zero₂ _ a
    mul_zero := fun a => map_zero _
    mul_assoc := fun a b c => stack_assoc k _ _ a b c
    one_mul := fun a => stack_empty_left k _ _ a
    mul_one := fun a => stack_empty_right k _ _ a }

/-- The product of `p`-coloured open Jacobi diagrams is bilinear over the ring of scalars. -/
instance colouredAlgebra : Algebra k (TangleSpace k (colourKinds p)) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ _ r a b) (fun r _ b => map_smul _ r b)

/-- The algebra `B(p)` of `p`-coloured open Jacobi diagrams over the ring `k`. A `p`-coloured
Jacobi diagram is a finite graph, connected or not, all of whose vertices have one or three
edges, in which every connected component has a vertex with one edge, together with a cyclic
order of the three edges at every trivalent vertex and a colour, one of `p` colours, at every
univalent vertex: a diagram `Jacobi.TangleDiagram` on the `p` colours `Jacobi.Colour p` as
sites, the univalent vertices being its legs.

As a module, `B(p)` is the space `Jacobi.TangleSpace` of the diagrams on `p` free colours: it is
spanned by the classes of the `p`-coloured diagrams; two diagrams have the same class when a
bijection of their vertices carries the edges, the cyclic orders and the colours of the first to
those of the second, and the classes are subject to the relations AS, by which reversing the
cyclic order at one trivalent vertex changes the sign, and IHX, and to no other relation. The
product of the classes of two diagrams is the class of their disjoint union, and the unit is the
class of the empty diagram. For `p = 1` this is the algebra `B` of open Jacobi diagrams.

See more: chmutov-duzhin-kontsevich-integral p.3
See more: chmutov-duzhin-kontsevich-integral p.3
Convention: the colours are `0` to `p - 1`; `p = 0` is allowed and gives the multiples of the empty diagram; any commutative ring; an object of the category of algebras over `k`. IHX has the slot form D = D₁ + D₂ of `Jacobi.TangleSpace`: this is I = H − X, the planar X being D₁ with one cyclic order reversed. -/
abbrev colouredOpenAlgebra : AlgCat k :=
  AlgCat.of k (TangleSpace k (colourKinds p))

end Jacobi

end
