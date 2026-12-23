import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Basic

/-!
# Starting and finishing sets in a monoid

The elements of a chosen subset that divide an element on the left, or on the right, and the
special case in which the chosen subset consists of the irreducible elements. For a positive
braid monoid the irreducible elements are the generators, and these sets record the letters with
which a positive word for a braid can begin or end.

## Main definitions

* `Garside.startingSet A p`, `Garside.finishingSet A p`: the members of `A` that divide `p` on
  the left, respectively on the right.
* `Garside.startingSetAt p`, `Garside.finishingSetAt p`: the same for the irreducible elements.
-/

namespace Garside

variable {M : Type*} [Monoid M]

/-- The members of `A` that are left divisors of `p`: an element `a` of `A` belongs to the set
exactly when `p` is `a` multiplied on the right by some element of the monoid. -/
def startingSet (A : Set M) (p : M) : Set M :=
  {a ∈ A | ∃ q, p = a * q}

/-- The members of `A` that are right divisors of `p`: an element `a` of `A` belongs to the set
exactly when `p` is `a` multiplied on the left by some element of the monoid. -/
def finishingSet (A : Set M) (p : M) : Set M :=
  {a ∈ A | ∃ q, p = q * a}

/-- The starting set `S(p)`: the irreducible left divisors of `p`.

See more: standard textbooks
-/
def startingSetAt (p : M) : Set M :=
  startingSet {a | Irreducible a} p

/-- The finishing set `F(p)`: the irreducible right divisors of `p`.

See more: standard textbooks
-/
def finishingSetAt (p : M) : Set M :=
  finishingSet {a | Irreducible a} p

end Garside
