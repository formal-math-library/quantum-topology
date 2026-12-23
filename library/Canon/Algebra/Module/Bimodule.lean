import Mathlib.Algebra.Module.Opposite

/-!
# Bimodules over a pair of rings

An `X`-`Y` bimodule structure on an abelian group `Z` consists of a left action of the ring `X`
and a right action of the ring `Y` which commute with each other. Following Mathlib, a right
`Y`-module structure is recorded as a module structure over the opposite ring `Yᵐᵒᵖ`, so that the
product `z y` is `MulOpposite.op y • z`.
-/

/-- An `X`-`Y` bimodule structure on the abelian group `Z`, for rings `X` and `Y`: a left
`X`-module structure `module`, a right `Y`-module structure `opModule` (a module structure over
the opposite ring `Yᵐᵒᵖ`, with `z y = MulOpposite.op y • z`), and the law `(x z) y = x (z y)`
that the two actions commute.

See more: ohtsuki-problems-invariants p.135
See more: webb-finite-group-rep-theory p.66
See more: webb-finite-group-rep-theory p.66 -/
structure Bimodule (X Y Z : Type*) [Ring X] [Ring Y] [AddCommGroup Z] where
  /-- The left `X`-module structure `x z = x • z`. -/
  [module : Module X Z]
  /-- The right `Y`-module structure `z y = MulOpposite.op y • z`. -/
  [opModule : Module Yᵐᵒᵖ Z]
  /-- The two actions commute: `(x z) y = x (z y)`. -/
  smul_assoc : ∀ (x : X) (y : Y) (z : Z),
    MulOpposite.op y • x • z = x • MulOpposite.op y • z
