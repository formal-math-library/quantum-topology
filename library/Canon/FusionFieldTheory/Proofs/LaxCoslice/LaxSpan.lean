/-
Triangles with squares on their long sides, and composable pairs of these.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowPaths
import Canon.Lemmas.HigherCat.KanFibration
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Lax triangles and their composable pairs

A triangle with a square on its long side is a point of a fibre product of spaces, and so is a
pair of these in which the top of the first square is the first side of the second triangle. So
paths between such pairs move both halves and their common middle at once.

## Main definitions

* `FusionFieldTheory.LaxSpan.span`: triangles with squares on their long sides.
* `FusionFieldTheory.LaxSpan.pairs`: composable pairs of these.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.LaxSpan

variable (Y : SimplicialObject (SimplicialObject SSet.{0}))

/-- The long side of a triangle. -/
abbrev longSide : (Y _⦋2⦌) _⦋0⦌ ⟶ (Y _⦋1⦌) _⦋0⦌ :=
  (Y.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌)

/-- A row of a square. -/
abbrev row (j : Fin 2) : (Y _⦋1⦌) _⦋1⦌ ⟶ (Y _⦋1⦌) _⦋0⦌ :=
  (Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op

/-- Triangles with squares on their long sides. -/
def span : SSet.{0} :=
  pullback (longSide Y) (row Y 0)

/-- The triangle. -/
def triangle : span Y ⟶ (Y _⦋2⦌) _⦋0⦌ :=
  pullback.fst _ _

/-- The square on the long side. -/
def square : span Y ⟶ (Y _⦋1⦌) _⦋1⦌ :=
  pullback.snd _ _

/-- The square begins at the long side. -/
@[reassoc]
theorem condition : triangle Y ≫ longSide Y = square Y ≫ row Y 0 :=
  pullback.condition

/-- The top of the square. -/
abbrev top : span Y ⟶ (Y _⦋1⦌) _⦋0⦌ :=
  square Y ≫ row Y 1

/-- The first side of the triangle. -/
abbrev side : span Y ⟶ (Y _⦋1⦌) _⦋0⦌ :=
  triangle Y ≫ (Y.map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌)

/-- Composable pairs: the top of the first square is the first side of the second triangle. -/
def pairs : SSet.{0} :=
  pullback (top Y) (side Y)

/-- One of the two halves of a pair. -/
def half : Fin 2 → (pairs Y ⟶ span Y) :=
  ![pullback.fst _ _, pullback.snd _ _]

/-- The halves of a pair meet. -/
@[reassoc]
theorem half_condition : half Y 0 ≫ top Y = half Y 1 ≫ side Y :=
  pullback.condition

end FusionFieldTheory.LaxSpan
