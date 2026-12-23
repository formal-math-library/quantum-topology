/-
The cube category `2^n`.
-/
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Bool.Basic

/-!
# The cube category

The cube category `2^n` has the vertices `{0, 1}^n` of the `n`-dimensional cube as objects,
and exactly one morphism from `v` to `w` when `v ≥ w` coordinatewise, so that its arrows run
from `1` to `0`. Many authors call the opposite category the cube category.

## Main definitions

* `Burnside.Cube n`: a vertex of the cube.
* `Burnside.Cube.category`: the cube category `2^n`.
-/

namespace Burnside

/-- A vertex of the `n`-dimensional cube `{0, 1}^n`: an object of the cube category `2^n`.

Convention: a vertex is a function `Fin n → Bool`, in which `true` is the coordinate `1` and `false` the coordinate `0`; the coordinates are numbered from `0`; `n = 0` is allowed, and then there is exactly one vertex.

See more: lawson-lipshitz-sarkar-burnside p.7 -/
structure Cube (n : ℕ) : Type where
  /-- The coordinates of the vertex; `true` stands for `1` and `false` for `0`. -/
  vertex : Fin n → Bool

/-- The cube category `2^n`: its objects are the vertices of the cube, and there is exactly one
morphism from `v` to `w` when `v ≥ w` coordinatewise, that is, when every coordinate of `w` is at
most the coordinate of `v`, for `0 < 1`; otherwise there is none. So the arrows run from `1` to
`0`.

Convention: the morphisms of `2^n` point from `1` to `0`, which is the source's choice; many authors call the opposite category the cube category; `n = 0` is allowed, and `2^0` has one object and one morphism.

See more: lawson-lipshitz-sarkar-burnside p.7 -/
instance Cube.category (n : ℕ) : CategoryTheory.SmallCategory (Cube n) where
  Hom v w := ULift (PLift (∀ i, w.vertex i ≤ v.vertex i))
  id _ := ⟨⟨fun _ => le_rfl⟩⟩
  comp f g := ⟨⟨fun i => by
    have := f.down.down i
    have := g.down.down i
    exact le_trans ‹_› ‹_›⟩⟩

end Burnside
