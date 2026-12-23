/-
Open-closed TQFTs and knowledgeable Frobenius objects as symmetric monoidal categories.
-/
import Canon.FurtherTheorems.OpenClosed

/-!
# The symmetric monoidal equivalence of open-closed TQFTs with knowledgeable Frobenius objects

* `FurtherTheorems.OpenClosed.exists_monoidalEquivalence`: the pointwise tensor product of
  open-closed TQFTs corresponds to the componentwise one of knowledgeable Frobenius objects.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherTheorems.OpenClosed

/-- For every symmetric monoidal category `V`, the category of open-closed TQFTs in `V` with the
pointwise tensor product and the category of knowledgeable Frobenius objects in `V` with the
componentwise tensor product are equivalent as symmetric monoidal categories: some equivalence and
its quasi-inverse are symmetric monoidal functors, and its unit and counit are monoidal natural
isomorphisms.

Catalogue: qt-thm-w-part-open-closed-2d-tqft-1 -/
theorem exists_monoidalEquivalence (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [SymmetricCategory V] :
    ∃ E : MonoidalEquivalence (OpenClosedTQFT V) (KnowledgeableFrobenius V), E.IsBraided :=
  sorry

end FurtherTheorems.OpenClosed
