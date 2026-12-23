import Canon.Algebra.Ring.Elementary
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Exponent

namespace AddCommGroup

variable {G : Type*} [AddCommGroup G] {n : ℕ}

/-- **A group of exponent dividing `n` as a `ℤ/nℤ`-module.** If `G` is an additive abelian group
whose exponent divides `n`, then `[k]_n • α := k α` (the integer multiple) is well defined, since
`k ≡ k' (mod n)` gives `k α - k' α = (k - k') α = 0`, and makes `G` a module over `ZMod n`.

The exponent is Mathlib's `AddMonoid.exponent G`: the least positive `m` with `m • α = 0` for all
`α`, and `0` if there is none, which is Shoup's convention. The construction is Mathlib's
`AddCommGroup.zmodModule`, transported along `AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero`.
For `n = 0` the hypothesis is vacuous and the result is the `ℤ`-module structure (`ZMod 0 = ℤ`),
a harmless widening of the source, whose `n` is positive. A reducible non-instance, as in Mathlib:
it depends on the proof `h`. Here `G : Type*` is in any universe and `n : ℕ`.

Not claimed here: that the structure is an instance, or that it is definitionally equal to another
`Module (ZMod n) G` structure in scope (such as `Semiring.toModule` for `G = ZMod n`); two such
structures are equal by `ZMod.instSubsingletonModule`. The multiplicative form of Shoup's Example 13.8 is not declared: a group written
multiplicatively is reached through `Additive`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.1, Example 13.7.
Catalogue: nt-con-a-group-of-bounded-exponent-as-a-z-n-module. -/
abbrev zmodModuleOfExponentDvd (h : AddMonoid.exponent G ∣ n) : Module (ZMod n) G :=
  AddCommGroup.zmodModule (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp h)

end AddCommGroup
