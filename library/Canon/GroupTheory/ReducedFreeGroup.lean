/-
Reduced free groups, after Milnor and Habegger–Lin.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Reduced free groups

Milnor's reduced free group is the largest quotient of a free group in which every generator
commutes with all of its conjugates.

## Main definition

* `ReducedFreeGroup α`: the reduced free group on `α`.
-/

open scoped commutatorElement

/-- The relators of the reduced free group: the commutators of a generator `x` with its conjugates
`g * x * g⁻¹`.

See more: Habegger–Lin 1990, Definition 1.3
-/
def FreeGroup.reducedRelators (α : Type*) : Set (FreeGroup α) :=
  Set.range fun q : α × FreeGroup α => ⁅FreeGroup.of q.1, q.2 * FreeGroup.of q.1 * q.2⁻¹⁆

/-- The reduced free group on `α`: the quotient of the free group by the normal subgroup generated
by the commutators of each generator with all its conjugates.

See more: Milnor 1954, Link groups, §2
See more: Habegger–Lin 1990, Definition 1.3
Convention: the commutator of `a` and `b` is `a * b * a⁻¹ * b⁻¹`; the index type is arbitrary. -/
abbrev ReducedFreeGroup (α : Type*) : Type _ :=
  FreeGroup α ⧸ Subgroup.normalClosure (FreeGroup.reducedRelators α)

namespace ReducedFreeGroup

/-- The projection of the free group onto the reduced free group.

See more: Habegger–Lin 1990, Definition 1.3
-/
def mk (α : Type*) : FreeGroup α →* ReducedFreeGroup α :=
  QuotientGroup.mk' (Subgroup.normalClosure (FreeGroup.reducedRelators α))

end ReducedFreeGroup
