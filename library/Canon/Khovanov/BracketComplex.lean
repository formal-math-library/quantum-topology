/-
The Khovanov bracket of a link diagram as a cochain complex of abelian groups.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Homology.Pieces
import Canon.Lemmas.Khovanov.Incidence

/-!
# The Khovanov bracket as a cochain complex

The chains of the Khovanov bracket of a link diagram are the integer combinations of its enhanced
states, and the Khovanov differential is an endomorphism of this group.  The differential raises
the height by one, keeps the degree and squares to zero, so the chains of one degree form a
cochain complex graded by the height.  This file builds that complex.

## Main definitions

* `KhovanovB.bracketComplex D j`: the part of degree `j` of the Khovanov bracket of `D` over the
  integers, a cochain complex of abelian groups.
-/

namespace KhovanovB

open Diagram

/-- The Khovanov bracket `⟦D⟧` of the link diagram `D`, with integer coefficients: the value
`bracketComplex D j` is its part of degree `j`, a cochain complex of abelian groups, and the
bracket, a complex of graded groups, is the family of these complexes for all degrees `j`.  In
height `r` the group is that of the chains of height `r` and degree `j`, which is free on the
enhanced states of this height and degree: the smoothings of `D` with the 1-smoothing at `r`
crossings, each circle of the smoothing carrying the label `v₊` or `v₋`, where the degree is the
number of labels `v₊` minus the number of labels `v₋` plus `r`.  The differential from height `r`
to height `r + 1` is the Khovanov differential: the sum over the edges of the cube of smoothings
of the maps that merge two circles by the multiplication `m` or split one circle by the
comultiplication `Δ`, each with the sign `-1` to the number of crossings with the 1-smoothing
that come before the crossing that changes.

See more: bar-natan-khovanov-2002 p.34
See more: bar-natan-khovanov-2002 p.2
Convention: a diagram is a code `Diagram.PD`, whose crossings are numbered; the complex of graded groups is given by its part in each degree `j`, the shift `{r}` of the source being in the degree of an enhanced state. -/
noncomputable def bracketComplex (D : PD) (j : ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  ModuleComplex.ofPieces (differential ℤ D) (fun r => bracketPiece ℤ D r j)
    (fun _ _ hx => differential_mem_bracketPiece ℤ D.isPlanar hx)
    fun _ x _ => LinearMap.congr_fun (differential_comp_differential ℤ D.isPlanar) x

end KhovanovB
