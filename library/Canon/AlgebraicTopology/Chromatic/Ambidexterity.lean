import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Trace
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory Limits Simplicial CartesianMonoidalCategory

namespace SSet

/-- `X` is a `p`-finite `(k - 2)`-type. At `k = 0`, `X` is contractible (`X ⟶ *` is a
trivial fibration). At `k + 1`, `X` is a Kan complex with finitely many components, and for every
vertex `x` the set of components of the loop space `P_{x,x}` (that is, `π₁(X, x)`) has cardinality
a power of `p`. Every path space `P_{x,y}` is then a `p`-finite `(k - 3)`-type.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.4.1.
Catalogue: ht-def-p-finite-space. -/
def IsPFiniteTypeAux (p : ℕ) : ℕ → SSet.{u} → Prop
  | 0, X => trivialFibrations (toUnit X)
  | k + 1, X => KanComplex X ∧ Finite (π₀ X) ∧
      (∀ x : X _⦋0⦌, ∃ m : ℕ, Nat.card (π₀ (pathSpace X x x)) = p ^ m) ∧
      ∀ x y : X _⦋0⦌, IsPFiniteTypeAux p k (pathSpace X x y)

/-- A Kan complex `X` is *`p`-finite*, for a prime `p`, if it satisfies three conditions:
(a) `π₀ X` is finite; (b) for every vertex `x` and every `k > 0`, the homotopy group
`π_k(X, x)` is a finite group of `p`-power order; (c) `X` is truncated, i.e. its homotopy
groups vanish above some degree.

This is stated by recursion on path spaces, using `π_{k+1}(X, x) ≅ π_k(P_{x,x})`. For some `k`,
`X` is a Kan complex with finitely many components, each `π₀ P_{x,x}` has `p`-power cardinality,
and every path space `P_{x,y}` satisfies the same conditions one level down. The recursion
bottoms out in contractible Kan complexes after `k` steps. The empty Kan complex and every finite
discrete simplicial set are `p`-finite.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.4.1.
Catalogue: ht-def-p-finite-space. -/
def IsPFinite (p : ℕ) [Fact p.Prime] (X : SSet.{u}) : Prop :=
  ∃ k : ℕ, IsPFiniteTypeAux p (k + 1) X

end SSet
