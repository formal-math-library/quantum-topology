/-
Box maps: wedges of spheres made of boxes, and collections of little boxes.
-/
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions
import Mathlib.Topology.UnitInterval

/-!
# Box maps

The sphere `S^k` is the unit box `[0, 1]^k` with its boundary collapsed to the base point, and
the wedge sum `⋁_{x ∈ X} S^k` is the disjoint union of one unit box `B_x` for every `x ∈ X`
with all the boundaries collapsed to one point. A disjoint base point is added before
collapsing, so that the wedge over the empty set is a point and `S^0` has two points.

A box in `ℝ^k` is a product `[a₁, b₁] × ⋯ × [aₖ, bₖ]` of intervals with `aᵢ < bᵢ`; it is kept
as its two corners `a` and `b`, and as a set it is `Set.Icc a b` for the coordinatewise order.
For a map `s : A → X` (the source map of a correspondence), a point of `E({B_x}, s)` is a
collection of boxes `B_a`, one for every label `a ∈ A`, each a sub-box of the unit box
`B_{s(a)} = [0, 1]^k`, such that two boxes with different labels that lie in the same unit
box are disjoint.

## Main definitions

* `BoxMap.Wedge X k`: the wedge sum `⋁_{x ∈ X} S^k`, with its quotient topology;
  `BoxMap.Wedge.base` is its base point and `BoxMap.Wedge.mk x p` the point with coordinates
  `p` in the box `B_x`.
* `BoxMap.Config k s`: the space `E({B_x}, s)`, with the topology of the corners.

The maps of wedges that collections of little boxes induce are in `Canon.BoxMap.Induced`.
-/

universe u

namespace BoxMap

/-- The points of the disjoint union of the boxes `B_x` and of one more point that are
collapsed to the base point: the added point, and the points of a box with some coordinate
equal to `0` or to `1`. -/
def Wedge.Collapsed {X : Type u} {k : ℕ} :
    (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} → Prop
  | Sum.inl q => ∃ j, q.2 j = 0 ∨ q.2 j = 1
  | Sum.inr _ => True

/-- The set of points of the wedge sum `⋁_{x ∈ X} S^k` of one `k`-dimensional sphere for every
`x ∈ X`: the quotient `(∐_{x ∈ X} B_x)/∂` of the disjoint union of unit boxes `B_x = [0, 1]^k`
in which the boundaries of all the boxes, and one added point, are collapsed to a single point,
the base point. Its topology is `BoxMap.Wedge.topologicalSpace`. -/
def Wedge (X : Type u) (k : ℕ) : Type u :=
  Quot fun a b : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} =>
    Wedge.Collapsed a ∧ Wedge.Collapsed b

namespace Wedge

variable {X : Type u} {k : ℕ}

/-- The wedge sum `⋁_{x ∈ X} S^k` as a space: `BoxMap.Wedge X k` with the quotient topology of
the disjoint union of the unit boxes `B_x = [0, 1]^k` and the added point.

Convention: one point is added to the disjoint union of the boxes before the boundaries are collapsed, as in the quotient by a subspace that may be empty; so the wedge of no sphere is a point and the sphere of dimension zero has two points.

See more: lawson-lipshitz-sarkar-burnside p.44 -/
instance topologicalSpace (X : Type u) (k : ℕ) : TopologicalSpace (Wedge X k) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The base point of the wedge. -/
def base : Wedge X k :=
  Quot.mk _ (Sum.inr PUnit.unit)

/-- The point of the wedge with coordinates `p` in the box `B_x`. -/
def mk (x : X) (p : Fin k → unitInterval) : Wedge X k :=
  Quot.mk _ (Sum.inl ⟨x, p⟩)

end Wedge

/-- A point of the space `E({B_x}, s)` of collections of little boxes for a map `s : A → X`:
a box `B_a = [a₁, b₁] × ⋯ × [aₖ, bₖ]` with `aᵢ < bᵢ` for every label `a`, given by its corners
`lower a` and `upper a`, such that `B_a` is a sub-box of the unit box `[0, 1]^k`, which stands
for the box `B_{s(a)}`, and `B_a ∩ B_b = ∅` whenever `a ≠ b` and `s a = s b`.

Convention: a term is one collection of boxes, a point of the space `E({B_x}, s)`, whose topology is the instance `BoxMap.Config.topologicalSpace`; a box is given by its two corners, and the one unit box of dimension `k` stands for every `B_x`.

See more: lawson-lipshitz-sarkar-burnside p.42 -/
structure Config (k : ℕ) {A : Type*} {X : Type*} (s : A → X) where
  /-- The lower corner `(a₁, …, aₖ)` of the box of a label. -/
  lower : A → Fin k → ℝ
  /-- The upper corner `(b₁, …, bₖ)` of the box of a label. -/
  upper : A → Fin k → ℝ
  /-- Every side of a box has positive length. -/
  lower_lt_upper : ∀ a j, lower a j < upper a j
  /-- Every box is a sub-box of the unit box. -/
  subset_unit : ∀ a, Set.Icc (lower a) (upper a) ⊆ Set.Icc 0 1
  /-- Boxes with different labels in the same unit box are disjoint. -/
  disjoint : ∀ a b, a ≠ b → s a = s b →
    Disjoint (Set.Icc (lower a) (upper a)) (Set.Icc (lower b) (upper b))

/-- The topology of the space `E({B_x}, s)`: it is a subspace of the space `(ℝ^{2k})^A` of all
families of pairs of corners.

See more: lawson-lipshitz-sarkar-burnside p.42 -/
instance Config.topologicalSpace (k : ℕ) {A : Type*} {X : Type*} (s : A → X) :
    TopologicalSpace (Config k s) :=
  TopologicalSpace.induced (fun e => (e.lower, e.upper)) inferInstance

end BoxMap
