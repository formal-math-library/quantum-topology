import Canon.Jacobi.TangleSpace

/-!
# The spaces of mixed Jacobi diagrams

A mixed Jacobi diagram has legs on the components of a skeleton and free legs that carry labels.
The space `C(x_1, …, x_n | y_1, …, y_m)` is spanned by the mixed diagrams on the skeleton with
components `x_i` whose free legs are labelled by the `y_j`, modulo the STU, IHX and antisymmetry
relations and the link relations of all the labels.

## Main definitions

* `Jacobi.MixedSpace k closed Y`: the space `C(x_1, …, x_n | y_1, …, y_m)`, for components
  indexed by a type `X`, of which `closed` marks the circles, and labels indexed by `Y`.
-/

namespace Jacobi

/-- The kinds of the sites of a space of mixed diagrams: a component `x` of the skeleton is a
circle when `closed x` holds and an interval otherwise, and every label is a colour of free legs
that carries link relations. -/
def mixedKinds {X : Type} (closed : X → Bool) (Y : Type) : X ⊕ Y → SiteKind :=
  Sum.elim (fun x => cond (closed x) SiteKind.circle SiteKind.interval)
    fun _ => SiteKind.circledAsterisk

/-- The space `C(x_1, …, x_n | y_1, …, y_m)` of mixed Jacobi diagrams over `k`. The components
`x_i` of the skeleton are indexed by `X`; each is an oriented circle, when `closed` is true, or
an oriented interval, a component with boundary. The labels `y_j` are indexed by `Y`. The space
is spanned by the mixed diagrams, uni-trivalent graphs with a cyclic order at each trivalent
vertex whose legs lie on the components of the skeleton or carry a label, and it is taken modulo
the STU, IHX and antisymmetry relations and the link relations of every label. It is
`Jacobi.TangleSpace` for the sites `X ⊕ Y`. Both `X` and `Y` may be empty: without labels this
is the space of closed diagrams on the skeleton, without skeleton the space of open diagrams
with legs labelled by `Y` modulo the link relations of the labels.

See more: cdm-vassiliev-book p.157
See more: cdm-vassiliev-book p.156
See more: cdm-vassiliev-book p.157
See more: cdm-vassiliev-book p.156

Convention: components and labels are indexed by arbitrary types X and Y, a Boolean marking the closed components; every connected component of a diagram has a leg; legs on an interval are ordered, on a circle cyclically ordered, and the legs of one label are unordered. -/
abbrev MixedSpace (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) (Y : Type) : Type _ :=
  TangleSpace k (mixedKinds closed Y)

end Jacobi
