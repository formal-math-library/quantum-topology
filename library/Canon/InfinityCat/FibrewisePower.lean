import Canon.Lemmas.InfinityCat.RelativeCones

/-!
# Fibrewise powers by simplicial sets

The power of a simplicial set `X` over `B` by a simplicial set `K` has, over a vertex `b`, the maps
from `K` to the fibre of `X` at `b`: it is the pullback of the maps from `K` to the total space
along the constant maps to `B`.

## Main definitions

* `InfinityCat.fibrewisePower K X`: the power.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Limits

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}}

/-- The *fibrewise power* of `X` over `B` by a simplicial set `K`: its simplices are the maps from
`K` to `X` over constant maps to `B`, so that its fibre over a vertex is the simplicial set of
maps from `K` to the fibre.

See more: standard notion (cotensor by a simplicial set in the simplicial category of simplicial sets over a base; Lurie, Higher Topos Theory, 2.1.4.8) -/
def fibrewisePower (K : SSet.{u}) (X : Over B) : Over B :=
  Over.mk (Y := relativeDiagrams X.hom K) (pullback.snd ((ihom K).map X.hom) _)

end InfinityCat
