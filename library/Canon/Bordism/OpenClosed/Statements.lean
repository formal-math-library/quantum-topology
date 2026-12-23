/-
The equivalence of open-closed TQFTs and knowledgeable Frobenius algebras.
-/
import Canon.Bordism.OpenClosed.TQFT
import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable
import Mathlib.CategoryTheory.Equivalence

/-!
# Open-closed TQFTs and knowledgeable Frobenius algebras

* `OpenClosedTQFT.nonempty_equivalence_knowledgeableFrobenius`: for every symmetric monoidal
  category `V` the open-closed TQFTs in `V` and the knowledgeable Frobenius algebras in `V` form
  equivalent categories.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace OpenClosedTQFT

/-- The theorem of Lauda and Pfeiffer: for every symmetric monoidal category `V`, the category of
open-closed TQFTs in `V`, strong symmetric monoidal functors from `2Cob^ext` to `V` with monoidal
natural transformations, is equivalent to the category of knowledgeable Frobenius algebras in
`V`, whose morphisms are pairs of homomorphisms of Frobenius algebras compatible with `ι` and
`ι*`.

Catalogue: qt-thm-w-laudapfeiffer-openclosed-tqfts-are-equivalent-to
First proved or stated (we believe): Lauda–Pfeiffer (2008), Open-closed strings: two-dimensional extended TQFTs and Frobenius algebras. -/
theorem nonempty_equivalence_knowledgeableFrobenius (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [SymmetricCategory V] :
    Nonempty (OpenClosedTQFT V ≌ KnowledgeableFrobenius V) :=
  sorry

end OpenClosedTQFT
