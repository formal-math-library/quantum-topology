/-
The three grid link homologies of a grid diagram: the minus, hat and tilde versions.
-/
import Canon.Grid.Homology
import Mathlib.Data.ZMod.Basic

/-!
# The grid link homologies

For a grid diagram `G` the grid complex `C⁻(G)` over the field with two elements gives three
complexes: itself, the complex `Ĉ(G)` in which the variable of one `O` on every component of
the link is set to zero, and the complex `C̃(G)` in which all variables are set to zero.  The
homologies of their associated graded objects for the Alexander filtration are the grid link
homologies `HL⁻(G)`, `ĤL(G)` and `H̃L(G)`.  Each is the notion `Grid.Diagram.gridHomology` for
the corresponding set of variables; here the three are collected into one object.

## Main definitions

* `Grid.Diagram.gridLinkHomology`: the triple of the minus, hat and tilde grid link homologies.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The grid link homologies `HL⁻(G)`, `ĤL(G)` and `H̃L(G)` of a grid diagram `G` of grid number
`n`, with coefficients in the field with two elements, as a triple.  Each of the three is given
by its summands: its value at an integer `d` and a family `s` of rational numbers indexed by the
components of the link is the summand of Maslov grading `d` and Alexander multi-grading `s`, a
vector space over the field with two elements.

* The first is the minus version: the homology of the associated graded object, for the
  Alexander filtration, of the grid complex `C⁻(G)`.
* The second is the hat version, for the choice `u` of one `O` on every component of the link,
  `u c` being the column of an `O` on the component `c`: the homology of the associated graded
  object of the complex obtained from `C⁻(G)` by setting the variables of the chosen `O`s to
  zero.
* The third is the tilde version: the homology of the associated graded object of the complex
  obtained from `C⁻(G)` by setting all variables to zero.

See more: most-combinatorial-link-floer p.11
See more: most-combinatorial-link-floer p.10
See more: most-combinatorial-link-floer p.11
See more: most-combinatorial-link-floer p.10
Convention: coefficients in the field with two elements; the triple is (minus, hat, tilde), each recorded by its summands of Maslov grading d and Alexander multi-grading s; u c is the column of the O chosen on the component c, whose variable the hat version sets to zero. -/
noncomputable def gridLinkHomology (G : Diagram n) (u : G.Component → Fin n)
    (_hu : ∀ c, G.comp (u c) = c) :
    (ℤ → (G.Component → ℚ) → ModuleCat (ZMod 2)) ×
      (ℤ → (G.Component → ℚ) → ModuleCat (ZMod 2)) ×
        (ℤ → (G.Component → ℚ) → ModuleCat (ZMod 2)) :=
  (G.gridHomology (ZMod 2) (fun _ => 1) ∅,
    G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u),
    G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ)

end Diagram

end Grid
