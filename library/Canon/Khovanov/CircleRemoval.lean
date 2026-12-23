/-
The circle-removal map of flat tangles.
-/
import Canon.Lemmas.FlatTangle.ArcPart

/-!
# The circle-removal map of flat tangles

A flat tangle with `2n` bottom and `2m` top end points is a point of the space `FlatTangle m n`.
Its closed circle components can be discarded, which leaves a flat tangle without circles and
with the same end points.  When one base point has been chosen in every connected component of
the space that consists of flat tangles without circles, the circle-removal map of Khovanov
sends a flat tangle to the base point of the component of what is left of it.

## Main definitions

* `FlatTangle.withoutCircles b`: the flat tangle left when the circles of `b` are discarded.
* `FlatTangle.IsBasePoints B`: the set `B` holds exactly one flat tangle from every connected
  component of flat tangles without circles, and nothing else.
* `FlatTangle.circleRemoval hB b`: the circle-removal map `rm` for the set `B` of base points.
-/

open Set Topology

namespace FlatTangle

variable {m n : ℕ}

/-- The flat tangle that is left when all the closed circle components of the flat tangle `b` are
discarded: it consists of the points of `b` whose connected component in `b` reaches the bottom
line `y = 0` or the top line `y = 1` of the strip.  These are the points of the arcs of `b`, and
they form a flat tangle with the same bottom and top end points as `b`. -/
def withoutCircles (b : FlatTangle m n) : FlatTangle m n where
  carrier := {x ∈ b.carrier | ∃ y ∈ connectedComponentIn b.carrier x, y.2 = 0 ∨ y.2 = 1}
  isFlatTangle := isFlatTangle_sep_boundary b.isFlatTangle

/-- Discarding the circles of a flat tangle a second time changes nothing. -/
theorem withoutCircles_withoutCircles (b : FlatTangle m n) :
    withoutCircles (withoutCircles b) = withoutCircles b :=
  FlatTangle.ext (sep_sep_boundary b.carrier)

/-- The set `B` of flat tangles with `2n` bottom and `2m` top end points is a set of *base
points*: one chosen point for every connected component, in the space of these flat tangles,
whose members have no circles.  That is, every member of `B` is a flat tangle without circles,
one that is left unchanged when its circles are discarded, and for every flat tangle `T` without
circles exactly one member of `B` lies in the connected component of `T`. -/
def IsBasePoints (B : Set (FlatTangle m n)) : Prop :=
  (∀ P ∈ B, withoutCircles P = P) ∧
    ∀ T : FlatTangle m n, withoutCircles T = T → ∃! P, P ∈ B ∧ P ∈ connectedComponent T

/-- For a set `B` of base points and a flat tangle `b`, exactly one member of `B` lies in the
connected component of the flat tangle left when the circles of `b` are discarded: there is such
a member, and every such member is equal to it. -/
theorem IsBasePoints.exists_mem_connectedComponent {B : Set (FlatTangle m n)}
    (hB : IsBasePoints B) (b : FlatTangle m n) :
    ∃ P, (P ∈ B ∧ P ∈ connectedComponent (withoutCircles b)) ∧
      ∀ Q, Q ∈ B ∧ Q ∈ connectedComponent (withoutCircles b) → Q = P :=
  hB.2 (withoutCircles b) (withoutCircles_withoutCircles b)

/-- The *circle-removal map* `rm = rm_n^m` from the space of flat tangles with `2n` bottom and
`2m` top end points to a set `B` of base points (`FlatTangle.IsBasePoints`), one chosen flat
tangle in every connected component of flat tangles without circles.  For a flat tangle `b`, all
the closed circle components of `b` are discarded; what remains is a flat tangle `c` without
circles and with the same end points (`FlatTangle.withoutCircles`).  The value `rm(b)` is the
member of `B` that lies in the connected component of `c`; it is the only one, so it is the base
point isotopic to `c`.

See more: khovanov-functor-valued-tangles p.11
See more: khovanov-functor-valued-tangles p.11
Convention: the set B of base points is an argument: any set with exactly one point in each connected component of flat tangles without circles. The source fixes such sets for all n and m at once, compatibly with the flip, which this map does not use. Isotopic means in one connected component of the space of flat tangles. -/
noncomputable def circleRemoval {B : Set (FlatTangle m n)} (hB : IsBasePoints B)
    (b : FlatTangle m n) : B :=
  ⟨(hB.exists_mem_connectedComponent b).choose,
    (hB.exists_mem_connectedComponent b).choose_spec.1.1⟩

end FlatTangle
