/-
Limits of diagrams in ∞-categories.
-/
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley

/-!
# Limits of diagrams in an ∞-category

Let `p : K ⟶ X` be a diagram of shape `K` in an ∞-category `X`.  A cone over `p` is an object
`a` of `X` together with a natural transformation from the constant diagram at `a` to `p`; the
cones over `p` are the objects of an ∞-category, the cone space `SSet.coneSpace p`.  A limit of
`p` is a cone that is a terminal object of the cone space.

## Main definitions

* `SSet.ConeOver p`: the cones over `p`.
* `SSet.IsLimitOfDiagram p c`: the cone `c` over `p` is a limit of `p`.
-/

universe u

open CategoryTheory Limits Simplicial

namespace SSet

/-- The cones over a diagram `p : K ⟶ X`: the vertices of the cone space `SSet.coneSpace p`, the
∞-category of cones over `p`.  A cone is an object `a` of `X`, its apex `SSet.coneApex`, with a
natural transformation from the constant diagram at `a` to `p`, its legs `SSet.coneLegs`: the
diagram `p` is the target of the legs, not their source. -/
abbrev ConeOver {K X : SSet.{u}} (p : K ⟶ X) : Type u :=
  (coneSpace p) _⦋0⦌

/-- The cone `c` over a diagram `p : K ⟶ X` in an ∞-category `X` is a **limit** of `p`: it is a
terminal object of the ∞-category of cones over `p`.  Up to equivalence of cones, the limits are the
final objects of the join slice `X_{/p}` (`SSet.isLimitOfDiagram_iff_trivialFibrations`).

The cones over `p`, `SSet.ConeOver p`, are the vertices of the cone space `SSet.coneSpace p`.
It is the pullback of the map sending an arrow of the ∞-category of functors `Fun(K, X)`, taken
as a functor from `K` to the arrows `Δ¹ ⟶ X` of `X`, to its source and its target, along the map
from `X` to `Fun(K, X) × Fun(K, X)` whose components are the constant-diagram functor and the
constant map at `p`.  So a cone `c` is an object `a` of `X`, its apex `SSet.coneApex c`, together
with a natural transformation from the constant diagram at `a` to `p`, its legs
`SSet.coneLegs c`; the apex and the legs determine the cone.  The cone `c` is terminal
(`SSet.IsHomTerminal`) when for every cone `w` the mapping space from `w` to `c` in the cone
space is contractible.  One then says that the legs of `c` exhibit its apex as a limit of `p`.

See more: standard textbooks
Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.293.
See more: Lurie, Kerodon, Proposition 7.1.2.1 (Tag 02W7); Riehl, Verity, Infinity category theory from
scratch, Proposition 3.5.6; Riehl, Verity, The 2-category theory of quasi-categories,
arXiv:1306.5144, Proposition 5.2.6
Convention: wider than the source, whose X is an ∞-category: X is any simplicial set; the slice of Fun(K, X) over the diagram is taken in its fat form, the arrows Δ¹ ⟶ Fun(K, X) that end at the diagram; terminal means that every mapping space into the cone is contractible. -/
def IsLimitOfDiagram {K X : SSet.{u}} (p : K ⟶ X) (c : ConeOver p) : Prop :=
  IsHomTerminal (coneSpace p) c

end SSet
