/-
The unnormalized and the normalized Khovanov complex of a link diagram over a commutative ring.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.PieceComplex

/-!
# The Khovanov complexes of a diagram over a ring

Bar-Natan attaches to a link diagram a cube of graded vector spaces, one for each way of
smoothing all the crossings, and from the cube the Khovanov bracket, a complex of graded spaces
whose differential keeps the degree; his constructions work over the integers and over any
commutative ring.  The bracket does not see the orientation of the link and changes under the
Reidemeister moves.  Moving it in both gradings, by numbers read off the signs of the crossings,
gives the Khovanov complex, whose homology is the link invariant.  This file builds both
complexes over a commutative ring, one degree of the grading at a time.  The complex over a
graded ring with Khovanov's parameter `c` is `KhovanovB.gradedComplex`.

## Main definitions

* `KhovanovB.unnormalizedComplex R D j`: the part of degree `j` of the Khovanov bracket `⟦D⟧`
  over the ring `R`, a cochain complex of `R`-modules.
* `KhovanovB.normalizedComplex R D o j`: the part of degree `j` of the Khovanov complex
  `C(D) = ⟦D⟧[-n₋]{n₊ - 2n₋}` of the diagram `D` with the orientation `o`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The Khovanov bracket `⟦D⟧` of the link diagram `D` over the commutative ring `R`, the
unnormalized Khovanov complex: a complex of graded `R`-modules with a differential that keeps
the degree, of which `unnormalizedComplex R D j` is the part of degree `j`, a cochain complex of
`R`-modules.  The module in place `r` is that of the chains of height `r` and degree `j`: it is
free on the smoothings of `D` with the 1-smoothing at `r` crossings, each circle carrying one of
the two basis vectors `v₊`, `v₋` of the module `V`, and the degree of such a generator is the
number of circles with `v₊` minus the number with `v₋`, plus `r`.  The differential is the
Khovanov differential, the signed sum of the maps of the edges of the cube of smoothings.  No
orientation of the link enters.

See more: bar-natan-khovanov-2002 p.4
See more: bar-natan-khovanov-2002 p.7
Convention: a diagram is a code `Diagram.PD`; the ground ring is any commutative ring, not only a field or the integers; the complex of graded modules is given by its part in each degree `j`; an edge of the cube has the sign `-1` to the number of 1-smoothed crossings before the one that changes. -/
noncomputable def unnormalizedComplex (R : Type u) [CommRing R] (D : PD) (j : ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ModuleComplex.ofPieces (differential R D) (fun r => bracketPiece R D r j)
    (fun _ _ hx => differential_mem_bracketPiece R D.isPlanar hx)
    fun _ x _ => LinearMap.congr_fun (differential_comp_differential R D.isPlanar) x

/-- The Khovanov complex `C(D) = ⟦D⟧[-n₋]{n₊ - 2n₋}` of the link diagram `D` with the
orientation `o`, over the commutative ring `R`, the normalized complex whose homology is the
Khovanov homology of the link: `normalizedComplex R D o j` is its part of degree `j`, a cochain
complex of `R`-modules.  Here `n₋` is the number of the negative crossings and `n₊` the number
of the positive crossings; the shift `[-n₋]` puts the chains of height `r + n₋` in the place `r`
and `{n₊ - 2n₋}` raises the degree of every chain by `n₊ - 2n₋`: the module in place `r` and
degree `j` is the module of the bracket `⟦D⟧` in place `r + n₋` and degree `j + 2n₋ - n₊`, and
the differential is the same Khovanov differential.

See more: bar-natan-khovanov-2002 p.4
See more: lawson-lipshitz-sarkar-burnside p.8
Convention: a diagram is a code `Diagram.PD` and the signs of its crossings are `Diagram.PD.sign`; the ground ring is any commutative ring, not only a field or the integers; the complex of graded modules is given by its part in each degree `j`; the height shift changes no sign of the differential. -/
noncomputable def normalizedComplex (R : Type u) [CommRing R] (D : PD) (o : D.Orientation)
    (j : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  ModuleComplex.ofPieces (differential R D)
    (fun r => bracketPiece R D
      (r + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card))
    (bracketPiece_condition R D.isPlanar _ _).1 (bracketPiece_condition R D.isPlanar _ _).2

end KhovanovB
