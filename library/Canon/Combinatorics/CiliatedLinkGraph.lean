import Mathlib.Order.Circular

/-!
# Ciliated graphs of oriented links

A graph drawn on an oriented surface is recorded by its oriented links: every edge carries two
links with opposite orientations, and every link points towards one vertex. The orientation of
the surface orders the links that point to a vertex cyclically, clockwise around the vertex. A
cilium at a vertex marks the place around the vertex from which these links are counted, which
turns their cyclic order into a linear order.

## Main definitions

* `Combinatorics.CiliatedLinkGraph S L`: a ciliated graph with vertices `S` and oriented
  links `L`.
-/

namespace Combinatorics

/-- A ciliated graph with vertices `S` and oriented links `L`, in the form in which a graph
drawn on an oriented surface presents itself. Every edge carries two oriented links, `i` and
`reverse i`, and `target i` is the vertex towards which the link `i` points. The links that
point to a vertex `x` carry the cyclic order `cyclic x`, in which they are met clockwise around
`x`, and the linear order `order x`, in which they are counted clockwise starting from the
cilium at `x`. By `btw_iff` the linear order refines the cyclic order: three links at `x` are
met clockwise in a given order exactly when, counted from the cilium, they come in this order
up to a cyclic rotation. So the cilium marks the place at which the circle of the links at `x`
is cut open.

See more: alekseev-grosse-schomerus-i p.21
See more: alekseev-grosse-schomerus-i p.21
Convention: the surface enters only through the cyclic orders of the links at the vertices, so any graph with such orders is allowed, with loops, several edges between two vertices, and vertices without links or with infinitely many; `btw i j k` reads: going clockwise from `i` one reaches `j` before `k`. -/
structure CiliatedLinkGraph (S L : Type*) where
  /-- The link on the same edge with the opposite orientation. -/
  reverse : L → L
  /-- The vertex towards which an oriented link points. -/
  target : L → S
  reverse_reverse : ∀ i, reverse (reverse i) = i
  reverse_ne : ∀ i, reverse i ≠ i
  /-- The cyclic order of the links pointing to a vertex, clockwise around the vertex. -/
  cyclic : ∀ x : S, CircularOrder {i : L // target i = x}
  /-- The order in which the links pointing to a vertex are counted clockwise from its cilium. -/
  order : ∀ x : S, LinearOrder {i : L // target i = x}
  btw_iff : ∀ (x : S) (i j k : {i : L // target i = x}),
    (cyclic x).btw i j k ↔
      (order x).le i j ∧ (order x).le j k ∨ (order x).le j k ∧ (order x).le k i ∨
        (order x).le k i ∧ (order x).le i j

end Combinatorics
