/-
The two-complex of structures with all changes and relations supported in small regions.
-/
import Canon.Combinatorics.WalkHomotopy
import Mathlib.Data.Set.Lattice

/-!
# Complexes of local changes

Consider structures, such as decompositions of a surface, up to an equivalence, such as isotopy,
with a relation which says that two structures agree outside a region.  The regions are elements
of a generalised Boolean algebra, for example the subsets of a set.  The classes are the
vertices of a two-complex: two classes are joined when some of their members agree outside one
small region, and cells are attached along squares of changes in disjoint small regions and along
the closed walks which take place in one larger region.

## Main definitions

* `FurtherTheory.localChangeGraph s agree small`: the changes in small regions.
* `FurtherTheory.localChangeCells s agree small large`: the cells.
-/

open Set

namespace FurtherTheory

variable {R α : Type*}

/-- The **graph of local changes** of structures, taken up to the equivalence `s`, where
`agree U x y` says that the structures `x` and `y` agree outside the region `U`: two different
classes are joined when they have members which agree outside one of the regions in `small`.

See more: standard textbooks -/
def localChangeGraph (s : Setoid α) (agree : R → α → α → Prop) (small : Set R) :
    SimpleGraph (Quotient s) :=
  SimpleGraph.fromRel fun a b => ∃ U ∈ small, ∃ x y : α, ⟦x⟧ = a ∧ ⟦y⟧ = b ∧ agree U x y

/-- The **cells of the complex of local changes**: the closed walks in the graph of local changes
along which two-cells are attached.  They are

* the squares `x, x₁, x₁₂, x₂, x` of changes in two disjoint small regions `U₁` and `U₂`: the
  steps from `x` to `x₁` and from `x₂` to `x₁₂` take place in `U₁`, those from `x` to `x₂` and from
  `x₁` to `x₁₂` in `U₂`;
* the closed walks whose vertices all have members which agree pairwise outside one region in
  `large`.

See more: standard textbooks -/
def localChangeCells [GeneralizedBooleanAlgebra R] (s : Setoid α) (agree : R → α → α → Prop)
    (small large : Set R) (a : Quotient s) : Set ((localChangeGraph s agree small).Walk a a) :=
  {p | (∃ (x x₁ x₁₂ x₂ : α) (U₁ U₂ : R), U₁ ∈ small ∧ U₂ ∈ small ∧ Disjoint U₁ U₂ ∧
      agree U₁ x x₁ ∧ agree U₁ x₂ x₁₂ ∧ agree U₂ x x₂ ∧ agree U₂ x₁ x₁₂ ∧
      p.support = [⟦x⟧, ⟦x₁⟧, ⟦x₁₂⟧, ⟦x₂⟧, ⟦x⟧]) ∨
    ∃ U ∈ large, ∃ l : List α, (∀ x ∈ l, ∀ y ∈ l, agree U x y) ∧ p.support = l.map (⟦·⟧)}

end FurtherTheory
