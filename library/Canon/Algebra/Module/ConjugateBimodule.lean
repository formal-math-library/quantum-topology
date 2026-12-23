import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Ring.Equiv

/-!
# The conjugate of an `A`-`Aᵐᵒᵖ`-bimodule

An `A`-`Aᵐᵒᵖ`-bimodule `M` has a left action of `A` and a right action of `Aᵐᵒᵖ`. As elsewhere in
Mathlib, the right action of a ring `B` is written as a left action of `Bᵐᵒᵖ`, so the right action
of `Aᵐᵒᵖ` is a left action of `Aᵐᵒᵖᵐᵒᵖ`: `m · a^op` is `MulOpposite.op (MulOpposite.op a) • m`.
`Module.conjugateBimodule` swaps the roles of the two actions.
-/

namespace Module

open MulOpposite

/-- The conjugate `M̄` of an `A`-`Aᵐᵒᵖ`-bimodule `M`: the same underlying additive group with the
left `A`-action `a ⋆ m = m · a^op` (the old right action of `a^op`) and the right `Aᵐᵒᵖ`-action
`m ⋆ a^op = a · m` (the old left action of `a`). The value is the pair of these two module
structures on `M`, over `A` and over `Aᵐᵒᵖᵐᵒᵖ`.

See more: schommer-pries-thesis-2d-extended-tqft p.270
Convention: a right action of `Aᵐᵒᵖ` is a left module structure over `Aᵐᵒᵖᵐᵒᵖ`, with `m · a^op` written `op (op a) • m`; the ground ring `k` of the source does not enter, and `A` may be any ring; the two given actions are not asked to commute, and when they do, so do the new ones. -/
def conjugateBimodule (A M : Type*) [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖᵐᵒᵖ M] :
    Module A M × Module Aᵐᵒᵖᵐᵒᵖ M :=
  (Module.compHom M (RingEquiv.opOp A).toRingHom,
    Module.compHom M (RingEquiv.opOp A).symm.toRingHom)

end Module
