/-
The standard loops of a surface with one boundary circle.
-/
import Mathlib.Data.Fintype.Basic

/-!
# The standard loops of a surface

The surface of genus `g` with one disk removed is the union of `g` handles; its fundamental
group is free on the loops `a i`, `b i`.

* `ChainFactorization.SurfaceLoop g`: these loops and their inverses.
-/

namespace ChainFactorization

/-- The standard free generators `a i`, `b i` of the fundamental group of the surface of genus
`g` with one disk removed, and their inverses; they label the matrices that generate the moduli
algebra and the functions on the framed character variety.

See more: ganev-jordan-safronov p.40
Convention: the generators are called `a i`, `b i`, and their inverses are loops of their own. -/
inductive SurfaceLoop (g : ℕ)
  /-- The first loop of a handle. -/
  | a (i : Fin g)
  /-- The second loop of a handle. -/
  | b (i : Fin g)
  /-- The inverse of the first loop. -/
  | aInv (i : Fin g)
  /-- The inverse of the second loop. -/
  | bInv (i : Fin g)
  deriving DecidableEq

namespace SurfaceLoop

variable {g : ℕ}

/-- The inverse loop. -/
def inv : SurfaceLoop g → SurfaceLoop g
  | a i => aInv i
  | b i => bInv i
  | aInv i => a i
  | bInv i => b i

/-- The handle that carries a loop. -/
def handle : SurfaceLoop g → Fin g
  | a i | b i | aInv i | bInv i => i

@[simp]
theorem inv_inv (l : SurfaceLoop g) : l.inv.inv = l := by
  cases l <;> rfl

@[simp]
theorem handle_inv (l : SurfaceLoop g) : l.inv.handle = l.handle := by
  cases l <;> rfl

end SurfaceLoop

end ChainFactorization
