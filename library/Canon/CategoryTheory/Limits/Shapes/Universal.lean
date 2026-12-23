import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.EssentiallySmall

universe v u

namespace CategoryTheory.Limits

/-- A *co-cartesian category* structure on `C` (a category with chosen finite coproducts): a
chosen initial object, given as a colimit cocone of the empty diagram (its point is the initial
object), and for every pair of objects `X`, `Y` a chosen coproduct, given as a colimit cocone on
`pair X Y` (its point is `X + Y`, its legs the injections `ι₁ : X ⟶ X + Y` and
`ι₂ : Y ⟶ X + Y`, and `IsColimit.desc` the copairing `[f, g]`). This is data: a category can carry
several such structures, all isomorphic. The existence-only notion is `HasFiniteCoproducts C`.

See more: Selinger, A survey of graphical languages for monoidal categories, §6.2, unnumbered
(p. 43).
Catalogue: qt-def-categorical-coproduct. -/
structure ChosenFiniteCoproducts (C : Type u) [Category.{v} C] where
  /-- The chosen initial object, as a colimit cocone of the empty diagram. -/
  initial : ColimitCocone (Functor.empty.{0} C)
  /-- The chosen coproduct of `X` and `Y`, as a colimit cocone on `pair X Y`. -/
  coprod : ∀ X Y : C, ColimitCocone (pair X Y)

end CategoryTheory.Limits
