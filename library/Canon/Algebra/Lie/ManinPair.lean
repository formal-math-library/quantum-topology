import Canon.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank


universe u v

open scoped TensorProduct

variable (K : Type u) [Field K] (g : Type v) [LieRing g] [LieAlgebra K g]

structure CasimirLieAlgebra [FiniteDimensional K g] where
  tensor : g ⊗[K] g
  symm : TensorProduct.comm K g g tensor = tensor
  lie_tensor : ∀ x : g, ⁅x, tensor⁆ = 0

/-- A pre-metric Lie coalgebra structure on the dual `C = g*` of a finite-dimensional Lie algebra
`g` over a field `K`: a quadratic form `q` on `g*` that is invariant under the coadjoint action
of `g = C*`, which means `b(x · ξ, ξ) = 0` for all `x ∈ g` and `ξ ∈ g*`, where
`b(ξ, η) = q(ξ + η) - q(ξ) - q(η)` is the polar form of `q` and `(x · ξ)(y) = -ξ([x, y])`.

Convention: a finite-dimensional Lie coalgebra `C` is given by its dual Lie algebra `g`, with `C = g*`. The source assumes that the characteristic of `K` is not `2`; then the condition says that the symmetric bilinear form `b` is invariant, `b(x · ξ, η) + b(ξ, x · η) = 0`. No hypothesis on the characteristic is made here: in characteristic `2`, outside the source's setting, the condition `b(x · ξ, ξ) = 0` is kept as the definition, and it is stronger than invariance of `b`.

See more: dgno-braided-fusion-i p.4
See more: dgno-braided-fusion-i p.3 -/
structure PreMetricLieCoalgebra [FiniteDimensional K g] where
  form : QuadraticForm K (Module.Dual K g)
  polar_lie_self : ∀ (x : g) (ξ : Module.Dual K g), QuadraticMap.polar form ⁅x, ξ⁆ ξ = 0

/-- A metric Lie coalgebra structure on the dual `C = g*` of a finite-dimensional Lie algebra `g`
over a field `K`: a pre-metric Lie coalgebra structure, that is a quadratic form `q` on `g*`
invariant under the coadjoint action of `g = C*`, which is non-degenerate: the polar form
`b(ξ, η) = q(ξ + η) - q(ξ) - q(η)` of `q` is a non-degenerate bilinear form on `g*`.

Convention: a finite-dimensional Lie coalgebra `C` is given by its dual Lie algebra `g`, with `C = g*`, as for `PreMetricLieCoalgebra`; non-degeneracy of `q` is non-degeneracy of its polar form. The source assumes that the characteristic of `K` is not `2`. No hypothesis on the characteristic is made here: in characteristic `2`, outside the source's setting, the polar form is alternating, and for instance the dual of a line carries no such structure.

See more: dgno-braided-fusion-i p.4 -/
structure MetricLieCoalgebra [FiniteDimensional K g] extends PreMetricLieCoalgebra K g where
  nondegenerate : LinearMap.BilinForm.Nondegenerate (QuadraticMap.polarBilin form)

structure LieSubcoalgebra [FiniteDimensional K g] where
  toSubmodule : Submodule K (Module.Dual K g)
  lie_mem_dualCoannihilator : ∀ x y : g, y ∈ toSubmodule.dualCoannihilator →
    ⁅x, y⁆ ∈ toSubmodule.dualCoannihilator

variable {K g}

structure LieSubalgebra.IsLagrangian [FiniteDimensional K g] (B : LinearMap.BilinForm K g)
    (a : LieSubalgebra K g) : Prop where
  isotropic : ∀ x ∈ a, ∀ y ∈ a, B x y = 0
  two_mul_finrank : 2 * Module.finrank K a = Module.finrank K g

variable (K g)

structure ManinPair [FiniteDimensional K g] where
  form : LinearMap.BilinForm K g
  isSymm : form.IsSymm
  lieInvariant : form.lieInvariant g
  nondegenerate : form.Nondegenerate
  lagrangian : LieSubalgebra K g
  isLagrangian : lagrangian.IsLagrangian form

variable {K g}

def ManinPair.IsPointed [FiniteDimensional K g] (P : ManinPair K g) : Prop :=
  ∀ x y : g, y ∈ P.lagrangian → ⁅x, y⁆ ∈ P.lagrangian
