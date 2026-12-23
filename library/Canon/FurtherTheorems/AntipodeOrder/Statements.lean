/-
The order of the antipode of a finite-dimensional Hopf algebra: statement.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The order of the antipode: statement

* `FurtherTheorems.antipode_iterate_four_mul_finrank`: the order of the antipode of a
  finite-dimensional Hopf algebra `H` over a field divides `4 * dim H` (Radford).
-/

universe u v

namespace FurtherTheorems

/-- **The order of the antipode divides `4 * dim H`** (Radford).  Let `H` be a finite-dimensional
Hopf algebra over a field `k`, with antipode `S`.  The composite of `4 * dim H` copies of `S` is
the identity of `H`; that is, the order of `S`, in the monoid of the `k`-linear maps from `H` to
itself under composition, divides `4 * dim H`.

Catalogue: qt-thm-w-part-radford-s4-formula-1

See more: egno-tensor-categories p.232 -/
theorem antipode_iterate_four_mul_finrank (k : Type u) (H : Type v) [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] :
    (HopfAlgebra.antipode k : H →ₗ[k] H)^[4 * Module.finrank k H] = id ∧
      orderOf (HopfAlgebra.antipode k : Module.End k H) ∣ 4 * Module.finrank k H := sorry

end FurtherTheorems
