/-
The h-adic topology of modules over a power series ring: convergence and topological bases.
-/
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Convergence and topological bases over `k⟦X⟧`

Let `k` be a commutative ring and write `h = X` for the variable of the power series ring
`k⟦X⟧`. A `k⟦X⟧`-module `V` carries the `h`-adic topology, in which the submodules `hⁿ V`
form a basis of neighbourhoods of `0`. This file states, in terms of the submodules `hⁿ V`
alone, what it means for a family to tend to `0`, for a family to have a sum, and for a family
to be a topological basis.

## Main definitions

* `Hadic.IsZeroConvergent k x`: all but finitely many members of the family `x` lie in `hⁿ V`,
  for every `n`.
* `Hadic.HasSum k x s`: the finite partial sums of the family `x` converge to `s`.
* `Hadic.IsTopologicalBasis k e`: the family `e` is a topological basis of `V`.
* `Hadic.IsTopologicallyFree k V`: the module `V` has a topological basis.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- A family `x` of elements of a `k⟦X⟧`-module `V` is `0`-convergent when, for every `n`, all
but finitely many of its members lie in `hⁿ V`, where `h = X`. Every family on a finite index
type is `0`-convergent.

See more: habiro-le-unified-simple-lie p.12 -/
def IsZeroConvergent (x : ι → V) : Prop :=
  ∀ n : ℕ, {i | ¬ ∃ y : V, x i = (X ^ n : k⟦X⟧) • y}.Finite

/-- The family `x` has sum `s` in the `h`-adic topology of the `k⟦X⟧`-module `V`: for every
`n` there is a finite set of indices such that the sum of `x` over any larger finite set
differs from `s` by an element of `hⁿ V`.

See more: habiro-le-unified-simple-lie p.12
Convention: unordered summation over finite sets of indices; the sum is unique when `V` is separated, and exists for every `0`-convergent family when `V` is moreover complete. -/
def HasSum (x : ι → V) (s : V) : Prop :=
  ∀ n : ℕ, ∃ F : Finset ι, ∀ G : Finset ι, F ⊆ G →
    ∃ y : V, s - ∑ i ∈ G, x i = (X ^ n : k⟦X⟧) • y

/-- A family `e` in a `k⟦X⟧`-module `V` is a topological basis when `V` is separated and
complete in the `h`-adic topology and every element of `V` has exactly one expression as a
convergent sum `∑ aᵢ eᵢ` whose coefficient family `a` in `k⟦X⟧` is `0`-convergent.

See more: habiro-le-unified-simple-lie p.12
See more: habiro-le-unified-simple-lie p.13 -/
structure IsTopologicalBasis (e : ι → V) : Prop where
  /-- `V` is separated and complete for the `h`-adic topology. -/
  isAdicComplete : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V
  /-- Every element is the sum of a unique `0`-convergent combination of the family. -/
  existsUnique_coord : ∀ x : V, ∃! a : ι → k⟦X⟧,
    IsZeroConvergent k a ∧ HasSum k (fun i => a i • e i) x

variable (V)

/-- A `k⟦X⟧`-module is topologically free when it has a topological basis, indexed by a set
of its elements.

See more: habiro-le-unified-simple-lie p.12
Convention: stated through a topological basis rather than through an isomorphism with a module of power series `A⟦h⟧` over a free `k`-module `A`. -/
def IsTopologicallyFree : Prop :=
  ∃ s : Set V, IsTopologicalBasis k (fun x : s => (x : V))

end Hadic
