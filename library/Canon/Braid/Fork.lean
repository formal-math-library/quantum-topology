import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Path

/-!
# Forks in a planar disc

A fork in a disc `D` of the complex plane with a finite set `P` of marked interior points and a
point `d` of the boundary is an embedded tree with four vertices: `d`, two marked points and one
further vertex `z`, which is joined to each of the other three by an edge.  Forks are the
curves with which Krammer and Bigelow study the Lawrence–Krammer representation of the braid
groups: the edge that ends at `d` is the handle of the fork, and the two other edges form its
tine edge.

## Main definitions

* `Braid.Fork D P d`: a fork in `D` with respect to the marked points `P` and the boundary
  point `d`, a subset of the plane.
* `Braid.IsForkEdges D P handle tine₁ tine₂`: three paths from a point `z` are the edges of a
  fork.
-/

namespace Braid

/-- Three paths from a point `z` of the plane, `handle` to `d` and `tine₁`, `tine₂` to `pᵢ`,
`pⱼ`, are the edges of a fork in the subset `D` with respect to the finite set `P` of marked
points.  Each edge is an injective path that stays in `D`; the handle meets the boundary of `D`,
its frontier in the plane, in its end `d` alone, and the tines do not meet it; the handle passes
through no marked point, and each tine meets `P` exactly in its end; two edges meet only at
their common end `z`. -/
def IsForkEdges (D : Set ℂ) (P : Finset ℂ) {z d pᵢ pⱼ : ℂ} (handle : Path z d)
    (tine₁ : Path z pᵢ) (tine₂ : Path z pⱼ) : Prop :=
  (Function.Injective handle ∧ Function.Injective tine₁ ∧ Function.Injective tine₂) ∧
    ((∀ s, handle s ∈ D) ∧ (∀ s, tine₁ s ∈ D) ∧ ∀ s, tine₂ s ∈ D) ∧
    ((∀ s, handle s ∈ frontier D ↔ s = 1) ∧ (∀ s, tine₁ s ∉ frontier D) ∧
      ∀ s, tine₂ s ∉ frontier D) ∧
    ((∀ s, handle s ∉ P) ∧ (∀ s, tine₁ s ∈ P ↔ s = 1) ∧ ∀ s, tine₂ s ∈ P ↔ s = 1) ∧
    (∀ s s', handle s = tine₁ s' → s = 0) ∧ (∀ s s', handle s = tine₂ s' → s = 0) ∧
      ∀ s s', tine₁ s = tine₂ s' → s = 0

/-- A fork in the subset `D` of the complex plane, with respect to a finite set `P` of marked
points and a point `d`: a subset of the plane that is an embedded tree with the four vertices
`d`, `pᵢ`, `pⱼ` and `z`, each of whose three edges has `z` as an end.  So it is the union of
three arcs from `z`, the handle to `d` and the tines to `pᵢ` and `pⱼ`, that lie in `D` and meet
one another only at `z`; it meets the boundary of `D`, its frontier in the plane, in the point
`d` alone, and it meets `P` exactly in the two ends `pᵢ` and `pⱼ` of the tines, which are
therefore two different marked points.  The handle is the edge that contains `d`; the two tines
together, from `pᵢ` through `z` to `pⱼ`, are the tine edge of the fork.

See more: bigelow-braid-groups-linear p.3
See more: bigelow-braid-groups-linear p.3
Convention: a fork is the subset itself, two forks with the same points being equal; that it is a tree is the existence of three edges from z, whose parametrisations and order are no part of it, while z, the handle and the tine edge depend on the subset alone. D is any subset of ℂ, its boundary its frontier. -/
structure Fork (D : Set ℂ) (P : Finset ℂ) (d : ℂ) where
  /-- The fork, a subset of the plane. -/
  carrier : Set ℂ
  /-- The subset is a tree of the required kind: the union of three edges of a fork. -/
  exists_edges : ∃ (z pᵢ pⱼ : ℂ) (handle : Path z d) (tine₁ : Path z pᵢ) (tine₂ : Path z pⱼ),
    IsForkEdges D P handle tine₁ tine₂ ∧
      carrier = Set.range handle ∪ Set.range tine₁ ∪ Set.range tine₂

end Braid
