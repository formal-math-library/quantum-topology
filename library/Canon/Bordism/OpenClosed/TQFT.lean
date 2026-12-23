/-
Open-closed topological quantum field theories.
-/
import Canon.Bordism.OpenClosed.Word
import Canon.CategoryTheory.Monoidal.Functor.Strong

/-!
# Open-closed TQFTs

An open-closed TQFT with values in a symmetric monoidal category `V` is a strong symmetric
monoidal functor from `2Cob^ext` to `V`; they form a category with the monoidal natural
transformations as morphisms, which is `CategoryTheory.BraidedFunctor`.

## Main definitions

* `OpenClosedTQFT V`: the category of open-closed TQFTs in `V`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

/-- The category of open-closed topological quantum field theories with values in a symmetric
monoidal category `V`: the strong symmetric monoidal functors from `2Cob^ext` to `V`, with the
monoidal natural transformations as morphisms.

See more: lauda-pfeiffer-open-closed-strings p.39 -/
abbrev OpenClosedTQFT (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V] :=
  BraidedFunctor OpenClosedWord V
