import Canon.Arrow.DiagramOn
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The oriented FI relation

The oriented FI relation of Ohtsuki's problem list (*Problems on invariants of knots and
3-manifolds*, Section 2.7) on formal combinations of arrow diagrams on a skeleton: a diagram
with an isolated arrow, one whose tail and head are next to each other along the skeleton, is
zero, whichever of the two ends comes first. The weight systems of the finite type invariants
of virtual knots are defined on the quotient of the module of arrow diagrams by this relation.

## Main definitions

* `Arrow.DiagramOn.HasIsolatedArrow`: the arrow diagrams that have an isolated arrow.
* `Arrow.orientedFI R V C`: the oriented FI relation, as a submodule of the formal combinations
  of arrow diagrams.
-/

namespace Arrow

universe u v w

variable {V : Type u} [Quiver.{v} V] {C : Type w}

/-- An arrow diagram on a skeleton has an **isolated arrow**: the tail and the head of one of
its arrows are next to each other along the skeleton, on one edge or circle, with no end of
another arrow between them; the tail may come first or the head. In terms of the words of
ends: for some numbering of the arrows and some starting points on the circles, the two ends
of an arrow are consecutive letters of a word. -/
def DiagramOn.HasIsolatedArrow (D : DiagramOn V C) : Prop :=
  ∃ (n : ℕ) (N : Numbered V C n) (a : Fin n) (e : Quiver.Total V ⊕ C),
    DiagramOn.mk N = D ∧
      ([Sum.inl a, Sum.inr a] <:+: N.1 e ∨ [Sum.inr a, Sum.inl a] <:+: N.1 e)

/-- The **oriented FI relation** on the formal combinations, with coefficients in a
commutative ring `R`, of the arrow diagrams on a skeleton: every arrow diagram that contains
an isolated arrow is declared to be zero, for both orientations of the isolated arrow, its
tail first or its head first along the skeleton. It is given as the submodule that these
diagrams span, by which one divides.

See more: ohtsuki-problems-invariants p.38
See more: ohtsuki-problems-invariants p.37
See more: ohtsuki-problems-invariants p.38
Convention: the relation is the submodule of the free module on the arrow diagrams spanned by the diagrams with an isolated arrow; on a circle the two ends of an isolated arrow are next to each other in the cyclic order. -/
noncomputable def orientedFI (R : Type*) [CommRing R] (V : Type u) [Quiver.{v} V] (C : Type w) :
    Submodule R (DiagramOn V C →₀ R) :=
  Submodule.span R {r | ∃ D : DiagramOn V C, D.HasIsolatedArrow ∧ r = Finsupp.single D 1}

end Arrow
