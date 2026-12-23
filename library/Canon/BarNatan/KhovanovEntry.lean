/-
The coefficients of Khovanov's topological field theory on a cobordism.
-/
import Canon.BarNatan.Cobordism
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# The matrix of Khovanov's topological field theory on a cobordism

Khovanov's topological field theory belongs to the Frobenius algebra `V`, free on `v₊` (the unit)
and `v₋`, with `v₋ * v₋ = 0` and counit `v₊ ↦ 0`, `v₋ ↦ 1`.  On a cobordism between collections
of loops its matrix in the bases of pure tensors of `v₊` and `v₋` is a product over the
components of the surface, because a connected surface acts as a multiplication followed by
handles and by a comultiplication, and a handle multiplies by `2 v₋`.

## Main definitions

* `BarNatan.Cobordism.khovanovEntry`: the coefficient of one pure tensor in the image of another.
-/

namespace BarNatan

namespace Cobordism

open Finset

variable {O O' : Smoothing 0}

/-- The factor that a component of genus `g` with `m` marks contributes to a matrix entry of
Khovanov's topological field theory: `2 ^ g` if `g + m = 1`, and `0` otherwise. -/
def markFactor (g m : ℕ) : ℤ := if g + m = 1 then 2 ^ g else 0

/-- The number of marked loops among the ports in `r`, for the state `S` of the bottom smoothing
and the state `S'` of the top smoothing: a bottom loop is marked when it lies in `S`, a top loop
when it does not lie in `S'`. -/
def markCount (S : Finset O.Loop) (S' : Finset O'.Loop) (r : Finset (Port O O')) : ℕ :=
  #{l ∈ S | Sum.inr (Sum.inl l) ∈ r} + #{l ∈ S'ᶜ | Sum.inr (Sum.inr l) ∈ r}

/-- The **matrix entry** of Khovanov's topological field theory on the cobordism `C` between two
smoothings without boundary points: the coefficient, in the image under `C` of the pure tensor of
the state `S`, of the pure tensor of the state `S'`.  A state of a smoothing is the set of its
loops that carry `v₋`, the other loops carrying `v₊`.

The entry is a product over the components of `C`.  A component of genus `g` whose bottom loops
carry `a` times `v₋` and whose top loops carry `b` times `v₊` has the factor `2 ^ g` when
`g + a + b = 1` and the factor `0` otherwise; for a component without boundary `a = b = 0`.

See more: standard textbooks
Convention: Khovanov's Frobenius algebra over the integers, with `v₊` the unit, `v₋ * v₋ = 0` and the counit `v₊ ↦ 0`, `v₋ ↦ 1`, as in Bar-Natan's Definition 7.1; the matrix has its row at the bottom state and its column at the top state. -/
def khovanovEntry (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) : ℤ :=
  (∏ r ∈ univ.image C.cls, markFactor (r.sup C.genus) (markCount S S' r)) *
    (C.closed.map fun g => markFactor g 0).prod

end Cobordism

end BarNatan
