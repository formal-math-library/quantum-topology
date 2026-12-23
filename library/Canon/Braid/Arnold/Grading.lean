import Canon.Braid.Arnold
import Mathlib.Algebra.Algebra.Operations

/-!
# The grading of Arnold's algebra

Arnold's algebra is the quotient of an exterior algebra by relations that are homogeneous of
degree two, so it is graded by the number of generators in a product.

## Main definitions

* `Braid.ArnoldAlgebra.grading n d`: the degree `d` part of Arnold's algebra on `n` points.
-/

namespace Braid.ArnoldAlgebra

/-- The **degree `d` part** of Arnold's algebra `A_n`, every generator `e_ij` having degree one:
the integral combinations of products of exactly `d` generators, so the multiples of `1` for
`d = 0`. That these parts form a grading is part of Arnold's theorem.

See more: standard textbooks -/
noncomputable def grading (n d : ℕ) : Submodule ℤ (ArnoldAlgebra n) :=
  Submodule.span ℤ (Set.range fun p : Fin n × Fin n => gen p.1 p.2) ^ d

end Braid.ArnoldAlgebra
