import Canon.GroupTheory.OrderableGroup

namespace Group

variable {G : Type*} [Group G]

/-- A relation `r` on a group `G` is a *bi-ordering* if it is a strict total order which is
invariant under multiplication on both sides: it is a left ordering (`Group.IsLeftOrdering`:
`r g h` implies `r (f * g) (f * h)`), and `r g h` implies `r (g * f) (h * f)` for all `f g h`.
The source states the left invariance and does not spell out the right one, read here as its
mirror: the ordering is invariant under both left and right multiplication. The term
"bi-ordering" for the ordering is the source's (Problem 1.1 (3), same page).
See more: Clay–Rolfsen, Ordered groups and topology, §1.1, unnumbered
(pdf p. 8, printed p. 1).
Catalogue: qt-def-bi-orderable-group. -/
def IsBiOrdering (r : G → G → Prop) : Prop :=
  IsLeftOrdering r ∧ ∀ f g h : G, r g h → r (g * f) (h * f)

/-- A group `G` is *bi-orderable* if it carries a strict total ordering that is invariant under
both left and right multiplication: some relation on `G` is a bi-ordering (`Group.IsBiOrdering`).
The trivial group is bi-orderable, by the empty relation; the source does not exclude it.
See more: Clay–Rolfsen, Ordered groups and topology, §1.1, unnumbered
(pdf p. 8, printed p. 1).
Catalogue: qt-def-bi-orderable-group. -/
def IsBiOrderable (G : Type*) [Group G] : Prop :=
  ∃ r : G → G → Prop, IsBiOrdering r

end Group
