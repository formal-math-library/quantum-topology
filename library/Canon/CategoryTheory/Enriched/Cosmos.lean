import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

universe w u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

/-- A *cosmos* is a closed symmetric monoidal category `V` (the instances `MonoidalCategory V`,
`SymmetricCategory V` and `MonoidalClosed V`) with all small limits and colimits: those of diagrams
whose objects and morphisms lie in the universe of the morphisms of `V`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.3.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159, §1.1.
Catalogue: ht-def-cosmos. -/
class IsCosmos (V : Type u) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] : Prop where
  /-- `V` has all small limits. -/
  hasLimits : HasLimits V
  /-- `V` has all small colimits. -/
  hasColimits : HasColimits V

attribute [instance] IsCosmos.hasLimits IsCosmos.hasColimits

end CategoryTheory
