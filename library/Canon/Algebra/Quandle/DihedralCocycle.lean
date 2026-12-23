/-
The 3-cocycle of the dihedral quandle of order three.
-/
import Canon.Algebra.Quandle.Cocycle
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A `3`-cocycle of the dihedral quandle of order three

The dihedral quandle `R₃` is `ℤ/3` with `x * y = 2y - x`.  Its `3`-cocycle `θ` with values in the
cyclic group of order three, written multiplicatively with generator `t`, tells the 2-twist-spun
trefoil from its reverse.

## Main definitions

* `Quandle.dihedralThreeCocycle`: the cocycle `χ₀₁₂ χ₀₂₁ χ₁₀₁ χ₂₀₁ χ₂₀₂ χ₁₀₂`.
-/

namespace Quandle

/-- The function `θ = χ₀₁₂ χ₀₂₁ χ₁₀₁ χ₂₀₁ χ₂₀₂ χ₁₀₂` on triples of the dihedral quandle of order
three: it is the generator `t` of the cyclic group of order three at these six triples and `1` at
all the others.

See more: kamada-knot-invariants-derived p.9
Convention: `⟨t | t³ = 1⟩` is `Multiplicative (ZMod 3)` with `t = Multiplicative.ofAdd 1`. -/
def dihedralThreeCocycle (x y z : Dihedral 3) : Multiplicative (ZMod 3) :=
  if ((x, y, z) : ZMod 3 × ZMod 3 × ZMod 3) ∈
      [(0, 1, 2), (0, 2, 1), (1, 0, 1), (2, 0, 1), (2, 0, 2), (1, 0, 2)] then
    Multiplicative.ofAdd 1
  else 1

end Quandle
