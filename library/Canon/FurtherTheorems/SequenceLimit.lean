/-
Limits of sequences of complexes in the homotopy category.
-/
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Limits of sequences of complexes

Over an additive category, a complex counts as small when it is homotopy equivalent to one that ends
in a very negative degree.  A complex `L` is a limit of a sequence `A₀ ⟶ A₁ ⟶ ⋯` of complexes when
the `A i` map to `L`, compatibly up to homotopy, with cones that become arbitrarily small.

## Main definitions

* `FurtherTheorems.SequenceLimit.homologicalOrder`: how small a complex is.
* `FurtherTheorems.SequenceLimit.IsSequenceLimit`: a complex is a limit of a sequence.
-/

open CategoryTheory Limits

namespace FurtherTheorems.SequenceLimit

variable {V : Type*} [Category* V] [Preadditive V]

/-- The **homological order** `|A|` of a complex `A` over an additive category, with differentials
that raise the degree: the supremum of the integers `m` for which `A` is homotopy equivalent to a
complex that ends in the degree `-m`, that is, whose objects in the degrees above `-m` are zero.  It
is `⊤` when there are arbitrarily large such `m`, and `⊥` when there are none.  So `m ≤ |A|` exactly
when `A` is homotopy equivalent to a complex that ends in the degree `-m`
(`FurtherTheorems.SequenceLimit.le_homologicalOrder_iff`), and the order depends only on the homotopy
type (`FurtherTheorems.SequenceLimit.homologicalOrder_eq_of_homotopyEquiv`).

See more: rozansky-infinite-torus-braid p.7 -/
noncomputable def homologicalOrder (A : CochainComplex V ℤ) : WithBot (WithTop ℤ) :=
  ⨆ (m : ℤ) (_ : ∃ B : CochainComplex V ℤ,
    (∀ i, -m < i → IsZero (B.X i)) ∧ Nonempty (HomotopyEquiv A B)), (m : WithBot (WithTop ℤ))

/-- The complex `L` is a **limit of the sequence** `A₀ ⟶ A₁ ⟶ ⋯` of complexes over an additive
category, connected by the chain maps `f i : A i ⟶ A (i + 1)`: there are chain maps
`g i : A i ⟶ L` such that `f i` followed by `g (i + 1)` is homotopic to `g i`, and the homological
order of the cone of `g i` tends to infinity with `i`.

A limit exists exactly when the orders of the cones of the maps `f i` tend to infinity
(`FurtherTheorems.SequenceLimit.exists_isSequenceLimit_iff`), and it is unique up to homotopy
equivalence (`FurtherTheorems.SequenceLimit.IsSequenceLimit.nonempty_homotopyEquiv`).
It is the direct limit in the homotopy category, for chain maps to complexes that are bounded below
(`FurtherTheorems.SequenceLimit.IsSequenceLimit.exists_desc`).

See more: rozansky-infinite-torus-braid p.7 -/
def IsSequenceLimit [HasBinaryBiproducts V] (A : ℕ → CochainComplex V ℤ)
    (f : ∀ i, A i ⟶ A (i + 1)) (L : CochainComplex V ℤ) : Prop :=
  ∃ g : ∀ i, A i ⟶ L, (∀ i, Nonempty (Homotopy (f i ≫ g (i + 1)) (g i))) ∧
    ∀ m : ℤ, ∀ᶠ i in Filter.atTop, m ≤ homologicalOrder (CochainComplex.mappingCone (g i))

end FurtherTheorems.SequenceLimit
