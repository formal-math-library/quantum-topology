/-
The chain group of the odd Khovanov complex.
-/
import Canon.Khovanov.Odd.EdgeMap

/-!
# The odd Khovanov chain group

The chains of the odd Khovanov complex of a diagram are the sum, over the vertices of the cube of
resolutions, of the exterior algebras on the circles.

## Main definitions

* `OddKhovanov.ChainGroup R D`: the chains.
-/

noncomputable section

namespace OddKhovanov

open Diagram

universe u

/-- The chain group `C(D)`: the direct sum over the vertices `s` of the cube of resolutions of
the exterior algebras on the circles of `D_s`, written as the product over the finitely many
vertices.

See more: ors-odd-khovanov-homology p.6 -/
abbrev ChainGroup (R : Type u) [CommRing R] (D : PD) : Type u :=
  (s : Fin D.numCrossings → Bool) → CircleExterior R D s

end OddKhovanov
