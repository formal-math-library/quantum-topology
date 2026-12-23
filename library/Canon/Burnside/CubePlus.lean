/-
The category `2^n_+`: the cube category with one more object.
-/
import Canon.Burnside.Cube
import Mathlib.CategoryTheory.Functor.Basic

/-!
# The cube category with an extra object

The category `2^n_+` is the cube category `2^n` together with one more object `∗`. The new
object receives exactly one morphism from every vertex of the cube other than the vertex
`(0, …, 0)`, and none from that vertex; it has its identity and no other morphism leaves it.
So `2^n_+` is the cube category in which the terminal vertex `(0, …, 0)` is doubled, without
morphisms between the two copies.

A diagram on `2^n` is extended to `2^n_+` by a one-point space at `∗`; the homotopy colimit of
the extended diagram is the mapping cone that realises a cube of spaces.

## Main definitions

* `Burnside.CubePlus n`: the objects of `2^n_+`, with the vertices `Burnside.CubePlus.vertex v`
  and the further object `Burnside.CubePlus.star`.
* `Burnside.CubePlus.category`: the category `2^n_+`.
* `Burnside.CubePlus.toCube`: the functor from `2^n_+` to `2^n` that is the identity on the
  cube and sends `∗` to the vertex `(0, …, 0)`.
-/

open CategoryTheory

namespace Burnside

/-- The objects of the category `2^n_+`: the vertices of the cube `{0, 1}^n` and one further
object `∗`. The vertex `v` is `some v`, and `∗` is `none`. -/
def CubePlus (n : ℕ) : Type :=
  Option (Cube n)

namespace CubePlus

variable {n : ℕ}

/-- The object of `2^n_+` that is the vertex `v` of the cube. -/
@[match_pattern]
def vertex (v : Cube n) : CubePlus n :=
  some v

/-- The further object `∗` of `2^n_+`. -/
@[match_pattern]
def star : CubePlus n :=
  none

/-- Case analysis on the objects of `2^n_+`: an object is a vertex of the cube or `∗`. -/
@[cases_eliminator]
def casesOn' {motive : CubePlus n → Sort*} (x : CubePlus n)
    (vertex : ∀ v : Cube n, motive (vertex v)) (star : motive star) : motive x :=
  match x with
  | some v => vertex v
  | none => star

/-- The condition for a morphism of `2^n_+` from `x` to `y` to exist. Between two vertices of
the cube it is the condition that the cube category has a morphism. There is a morphism from a
vertex `v` to `∗` when `v` is not the vertex `(0, …, 0)`, one from `∗` to `∗`, and none from
`∗` to a vertex. -/
def Arrow : CubePlus n → CubePlus n → Prop
  | vertex v, vertex w => Nonempty (v ⟶ w)
  | vertex v, star => v ≠ ⟨fun _ => false⟩
  | star, vertex _ => False
  | star, star => True

/-- Every object has a morphism to itself. -/
theorem Arrow.refl : ∀ x : CubePlus n, Arrow x x
  | vertex v => ⟨𝟙 v⟩
  | star => trivial

/-- Morphisms can be composed: a vertex with a morphism to a vertex other than `(0, …, 0)` is
not `(0, …, 0)` either. -/
theorem Arrow.trans : ∀ {x y z : CubePlus n}, Arrow x y → Arrow y z → Arrow x z
  | vertex _, vertex _, vertex _, ⟨f⟩, ⟨g⟩ => ⟨f ≫ g⟩
  | vertex _, vertex w, star, ⟨f⟩, h₂ => fun h => h₂ (by
      obtain ⟨w⟩ := w
      refine congrArg Cube.mk (funext fun i => ?_)
      have hi := f.down.down i
      rw [h] at hi
      exact le_antisymm hi (Bool.false_le _))
  | vertex _, star, star, h₁, _ => h₁
  | star, star, _, _, h₂ => h₂

/-- The category `2^n_+`: the cube category `2^n` with one more object `∗`. Between two
vertices of the cube it has the morphisms of the cube category: exactly one from `v` to `w`
when `v ≥ w` coordinatewise, and none otherwise. There is exactly one morphism from a vertex
`v` to `∗` when `v` is not the vertex `(0, …, 0)`, and none from `(0, …, 0)`; the only morphism
that leaves `∗` is its identity.

Convention: the morphisms of the cube point from `1` to `0`, as in `Burnside.Cube.category`, so that `(0, …, 0)` is the terminal vertex of the cube; `n = 0` is allowed, and `2^0_+` has two objects and only identity morphisms.

See more: lawson-lipshitz-sarkar-burnside p.41 -/
instance category (n : ℕ) : CategoryTheory.SmallCategory (CubePlus n) where
  Hom x y := ULift (PLift (Arrow x y))
  id x := ⟨⟨Arrow.refl x⟩⟩
  comp f g := ⟨⟨Arrow.trans f.down.down g.down.down⟩⟩

/-- The vertex of the cube under an object of `2^n_+`: a vertex is sent to itself, and `∗` to
the vertex `(0, …, 0)`. -/
def toVertex : CubePlus n → Cube n
  | vertex v => v
  | star => ⟨fun _ => false⟩

/-- A morphism of `2^n_+` lies over a morphism of the cube. -/
theorem Arrow.toVertex : ∀ {x y : CubePlus n}, Arrow x y →
    ∀ i, (toVertex y).vertex i ≤ (toVertex x).vertex i
  | vertex _, vertex _, ⟨f⟩ => f.down.down
  | vertex _, star, _ => fun _ => Bool.false_le _
  | star, star, _ => fun _ => le_rfl

/-- The functor from `2^n_+` to the cube category `2^n` that is the identity on the cube and
sends the object `∗` to the vertex `(0, …, 0)`. -/
def toCube (n : ℕ) : CategoryTheory.Functor (CubePlus n) (Cube n) where
  obj := toVertex
  map f := ⟨⟨Arrow.toVertex f.down.down⟩⟩

end CubePlus

end Burnside
