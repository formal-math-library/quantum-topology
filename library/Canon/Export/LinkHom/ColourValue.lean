/-
The values of cobordisms between smoothings whose loops carry two colours.
-/
import Canon.BarNatan.Cob3
import Canon.ClarkMorrisonWalker.Category

/-!
# Colour values of cobordisms

Setting the closed surface of genus three to a nonzero number turns Bar-Natan's theory into
Lee's.  Here that number is `2`, rather than the `8` of Lee's own normalisation.  A circle then has
two orthogonal colours, multiples of Lee's `a` and `b`, and a cobordism between coloured smoothings
has a value, its matrix entry: the product over its components.

## Main definitions

* `Export.colourValue x y z`: the value of a formal combination of cobordisms between the colours
  `x` and `y` of the loops of its two ends.
-/

noncomputable section

namespace Export

open BarNatan

variable {O O' : Smoothing 0}

/-- The weight of a component of Euler characteristic `e` in the colour `b`: the `e`-th power of
`i` for the colour `true`, one for the colour `false`. -/
def colourPower (b : Bool) (e : ℤ) : GaussianInt :=
  if b then ((ClarkMorrisonWalker.gaussianI ^ e : GaussianIntˣ) : GaussianInt) else 1

/-- The value of one cobordism between coloured smoothings: the product over its components of
the sum, over the colours that all its boundary loops have, of their weights. -/
def cobordismValue (x : O.Loop → Bool) (y : O'.Loop → Bool) (C : Cobordism O O') : GaussianInt :=
  (∏ K ∈ Finset.univ.image C.cls, ∑ b : Bool,
      if ∀ p ∈ K, Sum.elim Fin.elim0 (Sum.elim x y) p = b then
        colourPower b (partWeight O O' (K.sup C.genus) K) else 0) *
    (C.closed.map fun g : ℕ => 1 + colourPower true (2 - 2 * (g : ℤ))).prod

/-- The **value between two colourings** of a formal combination of cobordisms between smoothings
without ends, the loops of the source being coloured by `x` and those of the target by `y`: the
matrix entry, between the colour bases, of its map in the theory where the closed surface of genus
three is `2`, a form of Lee's theory.  It is linear; a component all of whose loops have the colour
`true` counts the power of `i` by its Euler characteristic, one all of whose loops have the colour
`false` counts one, one with loops of both colours zero, and one without boundary the sum for both
colours.

In Lee's normalisation a component of genus `g` with `p` source and `q` target loops counts
`2 ^ (g + p - 1)` times this value, times `i ^ (q - p)` in the colour `b`.  The relations S, T and
4Tu are respected, not built in.

See more: clark-morrison-walker-functoriality p.14 ; rasmussen-slice-genus p.4 ; bar-natan-tangles-cobordisms p.41
Convention: the genus-three surface is 2, a nonzero number as CMW p.14 allows, not the 8 of Lee's TQFT, so Rasmussen's products 2a, -2b are not kept; `false`, `true` are Lee's a, b rescaled so that their discs count 1 and i; the value is on formal sums and respects S, T, 4Tu. -/
def colourValue (x : O.Loop → Bool) (y : O'.Loop → Bool)
    (z : Cob3.freeOf O ⟶ Cob3.freeOf O') : GaussianInt :=
  (z : Cobordism O O' →₀ ℤ).sum fun C r => r • cobordismValue x y C

end Export

end
