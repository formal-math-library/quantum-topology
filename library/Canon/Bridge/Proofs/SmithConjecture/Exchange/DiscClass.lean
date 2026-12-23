/-
Disc patterns with essential rim.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface
import Mathlib.Algebra.Group.Basic

/-!
# The class of disc patterns

The rim of a pattern is its arcs in boundary triangles. A cocycle on the pairs of vertices of
boundary triangles with values in a group labels every such arc by the value at the lesser ends of
its two edges; the rim is essential when no labels of the points are transported by these values,
as when the rim is a loop with a non-trivial image in the fundamental group of the boundary.

## Main definitions

* `SmithConjecture.Exchange.IsBoundaryCocycle`, `SmithConjecture.Exchange.IsEssentialRim`.
* `SmithConjecture.Exchange.IsDisc`: connected acyclic patterns with essential rim.
-/

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {G : Type*} [Group G]

/-- Values in a group on the pairs of vertices of the boundary triangles, multiplicative on each
triangle. -/
def IsBoundaryCocycle (K : TetraComplex V) (g : V → V → G) : Prop :=
  ∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, g a b * g b c = g a c

/-- Labels of the points transported by the cocycle along the rim. -/
def IsRimLabel (P : K.Pattern) (g : V → V → G) (f : Finset V × ℤ → G) : Prop :=
  ∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → ∀ a b : V, IsLeast (↑x.1 : Set V) a →
    IsLeast (↑(P.partner F x).1 : Set V) b → f (P.partner F x) = f x * g a b

/-- The rim is essential: it admits no labels. -/
def IsEssentialRim (P : K.Pattern) (g : V → V → G) : Prop := ∀ f, ¬ IsRimLabel P g f

/-- A disc pattern: connected, acyclic, with essential rim. -/
structure IsDisc (g : V → V → G) (P : K.Pattern) : Prop where
  isConnected : P.IsConnected
  isAcyclic : P.IsAcyclic
  essential : IsEssentialRim P g

/-- An essential rim is not empty. -/
theorem IsEssentialRim.exists_boundary_incidence {g : V → V → G} {P : K.Pattern}
    (h : IsEssentialRim P g) : ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1 := by
  by_contra hno
  exact h (fun _ => 1) fun F x hi hb => absurd ⟨F, x, hi, hb.2⟩ hno

end SmithConjecture.Exchange
