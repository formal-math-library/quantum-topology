import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Lie algebras, by a bilinear bracket

A Lie algebra over a commutative ring `k` as a `k`-module with a bilinear bracket that vanishes
on the diagonal and satisfies the Jacobi identity, and the morphisms of such. `Sanity.lean`
compares the notion with Mathlib's pair of classes `LieRing` and `LieAlgebra`, in both
directions.
-/

/-- A Lie algebra structure over `k` on a `k`-module `g`: a map `bracket : g × g → g`, written
`[x, y]`, that is `k`-linear in each variable, with `[x, x] = 0` for every `x` and the Jacobi
identity `[[x, y], z] + [[y, z], x] + [[z, x], y] = 0`.
Convention: the ground ring is commutative, so that bilinearity of the bracket over it has its usual meaning.
See more: getz-hahn p.10 -/
structure LieAlgebraStructure (k : Type*) [CommRing k] (g : Type*) [AddCommGroup g]
    [Module k g] where
  /-- The Lie bracket, a `k`-bilinear map. -/
  bracket : g →ₗ[k] g →ₗ[k] g
  /-- The bracket vanishes on the diagonal. -/
  bracket_self : ∀ x, bracket x x = 0
  /-- The Jacobi identity. -/
  jacobi : ∀ x y z,
    bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y = 0

namespace LieAlgebraStructure

variable {k : Type*} [CommRing k] {g h : Type*} [AddCommGroup g] [Module k g] [AddCommGroup h]
  [Module k h]

/-- A morphism of Lie algebras over `k`: a `k`-linear map `f` with `f [x, y] = [f x, f y]`.
See more: getz-hahn p.10 -/
structure Hom (B : LieAlgebraStructure k g) (C : LieAlgebraStructure k h) where
  /-- The underlying map of `k`-modules. -/
  toLinearMap : g →ₗ[k] h
  /-- The map respects the brackets. -/
  map_bracket : ∀ x y, toLinearMap (B.bracket x y) = C.bracket (toLinearMap x) (toLinearMap y)

end LieAlgebraStructure
