import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RepresentationTheory.Basic

/-!
# Simple roots of a reflection representation of a Coxeter group

For a Coxeter system `cs` and a linear representation `ρ` of its group on a vector space `h`,
`cs.SimpleRoots ρ` is a choice, for every simple reflection `s`, of a linear form `α_s` on `h`
that cuts out the set of fixed points of `s`, a hyperplane.
-/

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {k : Type*} [Field k] {h : Type*} [AddCommGroup h] [Module k h]

/-- A choice of *simple roots* for a linear action `ρ` of a Coxeter group `W` on a vector space
`h`: for every simple reflection `s`, a linear form `α_s` on `h`, not zero, whose zero set is the
set of points of `h` fixed by `s`. So every simple reflection fixes a hyperplane pointwise, and
`α_s` is a chosen equation of that hyperplane.
See more: elias-williamson-soergel-calculus p.5 -/
structure SimpleRoots (ρ : Representation k W h) where
  /-- The simple root `α_s` of the simple reflection `s = cs.simple i`. -/
  root : B → Module.Dual k h
  /-- The zero set of `α_s` is the set of points fixed by `s`. -/
  ker_root (i : B) :
    LinearMap.ker (root i) = LinearMap.eqLocus (ρ (cs.simple i)) LinearMap.id
  /-- The linear form `α_s` is not zero, so that its zero set is a hyperplane. -/
  root_ne_zero (i : B) : root i ≠ 0

end CoxeterSystem
