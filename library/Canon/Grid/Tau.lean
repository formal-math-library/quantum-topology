/-
The grid τ-invariant of a grid diagram.
-/
import Canon.Grid.MinusHomology
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# The τ-invariant of a grid diagram

The minus grid homology `GH⁻(G)` of a grid diagram `G` of a knot, with coefficients in the field
with two elements, is a bigraded module over the polynomial ring in the variables of the `O`s, all
of which act in the same way; write `U` for this action.  Modulo its `U`-torsion it is a free
module of rank one over the polynomial ring in `U`, and `τ(G)` is minus the Alexander grading of
a generator: minus the largest Alexander grading of a bihomogeneous element that is not
`U`-torsion.

## Main definitions

* `Grid.Diagram.tau`: the integer `τ(G)`.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The grid `τ`-invariant of a grid diagram `G` of a knot: `τ(G) = -max A`, where `A` runs over
the Alexander gradings `a` of the bihomogeneous elements of the minus grid homology of `G` over
the field with two elements that are not `U`-torsion.  Here an element `ξ` is not `U`-torsion when
`U ^ m • ξ ≠ 0` for all `m ≥ 0`, where `U` acts as the variable of any `O`.

The same number is the least level of the filtered complex `Ĉ(G) = C⁻(G) / U C⁻(G)` with a non-zero
class, the value `Grid.Diagram.IsHatTau`: this is `Grid.Diagram.isHatTau_iff_eq_tau`.  For a grid
diagram of a knot the greatest grading exists (`Grid.Diagram.isGreatest_sSup_nonTorsion`), and
isotopic knots have the same number (`Grid.Diagram.tau_eq_of_presents_proved`).

See more: Dey, Doğa, A combinatorial description of the knot concordance invariant epsilon,
arXiv:2010.08505, §2; Sarkar, Grid diagrams and the Ozsváth-Szabó tau-invariant, arXiv:1011.5265
Convention: coefficients in ZMod 2, all signs 1; a class is non-torsion when no power of the variable of any column kills it (for a knot these variables act alike); the Alexander gradings of all components equal the integer a (one component for a knot); the value is 0 if no greatest such a exists. -/
noncomputable def tau (G : Diagram n) : ℤ :=
  -sSup {a : ℤ | ∃ d : ℤ, ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
    ∀ (i : Fin n) (m : ℕ), (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0}

end Diagram

end Grid
