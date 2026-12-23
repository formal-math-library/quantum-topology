/-
Lie algebras over a field of characteristic zero, by an antisymmetric bracket.
-/
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Lie algebras over a field of characteristic zero

A Lie algebra over a field `F` of characteristic zero is an `F`-vector space `g` with a bilinear
bracket that is antisymmetric, `[x, y] = -[y, x]`, and satisfies the Jacobi identity
`[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0`.

## Main definition

* `LieAlgebra.SkewBracket F g`: a structure of Lie algebra over `F` on the vector space `g`, given
  by such a bracket.

`Sanity.lean` shows that these are the Lie algebra structures of
`Canon.Algebra.Lie.Structure`, whose bracket vanishes on the diagonal, and the Lie algebras of
Mathlib.
-/

namespace LieAlgebra

/-- A structure of Lie algebra over a field `F` of characteristic zero on an `F`-vector space
`g`: an `F`-bilinear map `bracket : g × g → g`, written `[x, y]`, that is antisymmetric,
`[x, y] = -[y, x]`, and satisfies the Jacobi identity
`[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0`.  The vector space need not be finite-dimensional.

See more: cdm-vassiliev-book p.463
See more: frenkel-langlands-loop-groups p.389; cdm-vassiliev-book p.463 ; frenkel-langlands-loop-groups p.389 -/
structure SkewBracket (F : Type*) [Field F] [CharZero F] (g : Type*) [AddCommGroup g]
    [Module F g] where
  /-- The Lie bracket, an `F`-bilinear map. -/
  bracket : g →ₗ[F] g →ₗ[F] g
  /-- Antisymmetry of the bracket. -/
  antisymm : ∀ x y, bracket x y = -bracket y x
  /-- The Jacobi identity. -/
  jacobi : ∀ x y z, bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0

end LieAlgebra
