import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The regular module of a ring

Every ring `A` acts on itself by left multiplication. The left `A`-module so obtained is the
regular module of `A`, also called its regular representation. The sources take `A` to be a
finite-dimensional algebra over the complex numbers; nothing in the definition needs this.
-/

universe u

/-- The regular module of a ring `A`: the additive group of `A` with `a : A` acting on `x` by
left multiplication, `a • x = a * x`, as a left `A`-module.

See more: ridout-saint-aubin-temperley-lieb p.48
See more: ridout-saint-aubin-temperley-lieb p.35 -/
def ModuleCat.regular (A : Type u) [Ring A] : ModuleCat.{u} A :=
  ModuleCat.of A A
