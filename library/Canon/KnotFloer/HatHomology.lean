/-
The hat link Floer and knot Floer homology groups of the link of a grid diagram.
-/
import Canon.Grid.Homology
import Canon.Grid.SignAssignment
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# Combinatorial hat knot Floer homology of a link

A grid diagram of an oriented link `L` with `l` components gives two families of abelian groups, by
counting rectangles on a torus.  The combinatorial hat link Floer homology `HL-hat_d(L, s)` has an
integer Maslov grading `d` and an Alexander multi-grading `s` with one entry for each component.
The combinatorial hat knot Floer homology `HFK-hat_d(L, i)` has an Alexander grading `i` that is an
integer and a Maslov grading `d` that is an integer plus `(l - 1) / 2`.  The second family is
obtained from the first by adding the entries of the Alexander multi-grading and shifting the
Maslov grading by `(l - 1) / 2`; for a knot the two families coincide.

These are the grid versions of the groups, with integer coefficients and the signs of a sign
assignment; holomorphic curves do not enter.  The groups of a knot that are counted by holomorphic
disks are `FurtherNotions.KnotFloer.IsHatHomology`, those of a link
`FurtherNotions.KnotFloer.IsLinkHatHomology`.

## Main definitions

* `KnotFloer.hatLinkHomology G S u d s`: the group `HL-hat_d(L, s)` of the link `L` of the grid
  diagram `G`, computed with the sign assignment `S` and the choice `u` of one column on each
  component.
* `KnotFloer.hatHomology G S u d i`: the group `HFK-hat_d(L, i)` of the same link.
-/

open scoped DirectSum

namespace KnotFloer

/-- The hat link Floer homology group `HL-hat_d(L, s)` of the oriented link `L` drawn by the grid
diagram `G`, in Maslov grading `d` and Alexander multi-grading `s`, with integer coefficients, in
its combinatorial form: the part of bidegree `(d, s)` of the homology of the associated graded
object of the grid complex of `G` in which the variable of one column on each component is set
to zero.  The signs of the complex are those of the sign assignment `S`, and the column chosen
on the component `c` is `u c`.  It is the hat version of `Grid.Diagram.gridHomology`, over the
integers.

See more: most-combinatorial-link-floer p.47
See more: most-combinatorial-link-floer p.11
Convention: integer coefficients, with the signs of a sign assignment; on each component the variable set to zero is that of a chosen column; the multi-grading has one rational entry for each component, and the group is zero unless the entries are gradings of the complex; the empty diagram is allowed. -/
noncomputable def hatLinkHomology {n : ℕ} (G : Grid.Diagram n) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (d : ℤ) (s : G.Component → ℚ) :
    ModuleCat ℤ :=
  G.gridHomology ℤ S.sign (Finset.univ.image u.1) d s

/-- The *combinatorial hat knot Floer homology* group `HFK-hat_d(L, i)` of the oriented link `L`
drawn by the grid diagram `G`, in Maslov grading `d` and Alexander grading `i`, with integer
coefficients.  This is the grid version of hat knot Floer homology, which counts rectangles on a
torus and no holomorphic disks.  It is the direct sum of the combinatorial hat link Floer homology
groups `HL-hat_m(L, s)` of the diagram (`KnotFloer.hatLinkHomology`) over the integers `m` with
`m + (l - 1) / 2 = d` and the Alexander multi-gradings `s` whose entries add up to `i`; here `l`
is the number of components of `L`, the signs are those of the sign assignment `S`, and the
column chosen on the component `c` is `u c`.  For a knot this is the group `HL-hat_d(L, i)`; the
group is zero unless `d - (l - 1) / 2` is an integer.

Up to isomorphism the groups depend only on the link, not on the grid diagram that draws it, on the
sign assignment or on the chosen columns.  For every link with at least one component they are
isomorphic to the groups `FurtherNotions.KnotFloer.IsLinkHatHomology` that count holomorphic disks, by
`ComparisonTheorems.HatHomology.isLinkHatHomology_iff_and_isHatHomology_iff`.

See more: ozsvath-szabo-knot-invariants p.1 ; ozsvath-szabo-knot-invariants p.2 ; manolescu-ozsvath-khovanov-knot-floer p.2
Convention: combinatorial form on a grid diagram, for knots isomorphic to the count of holomorphic disks; integer coefficients, signs of a sign assignment: sum of the link Floer groups at Maslov grading d - (l - 1)/2 over multi-gradings of sum i; zero unless d is in (l - 1)/2 + Z; the empty diagram is allowed. -/
noncomputable def hatHomology {n : ℕ} (G : Grid.Diagram n) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (d : ℚ) (i : ℤ) : ModuleCat ℤ :=
  ModuleCat.of ℤ (⨁ p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
    hatLinkHomology G S u p.1.1 p.1.2)

end KnotFloer
