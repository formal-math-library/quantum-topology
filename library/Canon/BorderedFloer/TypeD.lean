/-
Type D structures over the torus algebra, their morphisms and homotopy equivalence.
-/
import Canon.BorderedFloer.TorusAlgebra
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal

/-!
# Type D structures over the torus algebra

A type D structure with a finite set `G` of generators is a matrix `δ` over the torus algebra:
the entry at `(x, y)` is the coefficient of `y` in `δ¹ x`.  Morphisms are matrices as well, and
composition of morphisms is the product of matrices in the order of application.

## Main definitions

* `BorderedFloer.TypeD`: type D structures.
* `BorderedFloer.TypeD.IsCompatible`: matrices compatible with the idempotents of two structures.
* `BorderedFloer.TypeD.IsHomotopyEquivalent`: homotopy equivalence of type D structures.
-/

namespace BorderedFloer

open TorusAlgebra

/-- A type D structure over the torus algebra `A` with the finite basis `G`: every generator lies
in one of the two idempotents, `δ` has in the entry `(x, y)` the coefficient in `ι(x) A ι(y)` of
`y` in `δ¹ x`, and the induced map on `A ⊗ V` squares to zero.

See more: hrw-bordered-floer-homology p.12 ; lot-bordered-heegaard-floer p.129
Convention: finite-dimensional over ZMod 2, presented by a basis adapted to the idempotents; ungraded. -/
structure TypeD (G : Type*) [Fintype G] [DecidableEq G] where
  /-- The idempotent of a generator. -/
  idem : G → ZMod 2
  /-- The structure matrix: at `(x, y)` the coefficient of `y` in `δ¹ x`. -/
  δ : Matrix G G TorusAlgebra
  /-- The coefficient of `y` in `δ¹ x` lies in `ι(x) A ι(y)`. -/
  idem_mul_δ_mul_idem : ∀ x y, ι (idem x) * δ x y * ι (idem y) = δ x y
  /-- The structure equation. -/
  δ_mul_δ : δ * δ = 0

namespace TypeD

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']

/-- The matrix of the identity morphism. -/
def idMatrix (N : TypeD G) : Matrix G G TorusAlgebra :=
  Matrix.diagonal fun x => ι (N.idem x)

/-- The matrix `f` is a map of generators `N → A ⊗ N'` over the idempotents. -/
def IsCompatible (N : TypeD G) (N' : TypeD G') (f : Matrix G G' TorusAlgebra) : Prop :=
  ∀ x y, ι (N.idem x) * f x y * ι (N'.idem y) = f x y

/-- The type D structures are homotopy equivalent: there are morphisms commuting with the
structure maps in both directions whose two composites differ from the identities by the boundary
of a homotopy.

See more: hrw-bordered-floer-homology p.12 ; lot-bordered-heegaard-floer p.129
Convention: the composite "first f, then g" is the matrix f * g; signs do not matter over ZMod 2. -/
def IsHomotopyEquivalent (N : TypeD G) (N' : TypeD G') : Prop :=
  ∃ (f : Matrix G G' TorusAlgebra) (g : Matrix G' G TorusAlgebra) (h : Matrix G G TorusAlgebra)
    (k : Matrix G' G' TorusAlgebra),
    N.IsCompatible N' f ∧ N'.IsCompatible N g ∧ N.IsCompatible N h ∧ N'.IsCompatible N' k ∧
      N.δ * f + f * N'.δ = 0 ∧ N'.δ * g + g * N.δ = 0 ∧
      f * g = N.idMatrix + N.δ * h + h * N.δ ∧
      g * f = N'.idMatrix + N'.δ * k + k * N'.δ

end TypeD

end BorderedFloer
