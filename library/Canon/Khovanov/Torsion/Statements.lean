/-
Shumakovitch's theorem on 2-torsion in the Khovanov homology of alternating knots: statement.
-/
import Canon.Khovanov.LinkCohomology
import Canon.Knot.Alternating
import Canon.Knot.HopfChain
import Canon.Knot.SplitLink
import Canon.Knot.Standard
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Torsion of order two in Khovanov homology

Shumakovitch proved that alternating links other than a short list of exceptions have torsion of
order two in their integral Khovanov homology.  Knots and links are smooth knots and links in
`ℝ³`, the complement of a point in the 3-sphere, up to isotopy.
-/

open scoped Manifold

namespace KhovanovB

/-- **Nontrivial alternating knots have 2-torsion in Khovanov homology** (Shumakovitch).  Let
`K` be a knot in `ℝ³` that has an alternating diagram and is not the unknot.  Then for some
integers `i` and `j` the integral Khovanov group `Kh^{i,j}(K)` has an element of additive order
exactly `2`, and has, as a direct summand, a finite cyclic subgroup of even order.

Catalogue: qt-thm-w-shumakovitch-nontrivial-alternating-knots-have-2
First proved or stated (we believe): Shumakovitch (2004), Torsion of the Khovanov homology; Asaeda, Przytycki (2004), Khovanov homology: torsion and thickness. -/
theorem exists_addOrderOf_eq_two_of_isAlternating
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hA : K.IsAlternating)
    (hK : ¬K.IsUnknot) :
    ∃ i j : ℤ, (∃ x : K.khovanovCohomology i j, addOrderOf x = 2) ∧
      ∃ S T : AddSubgroup (K.khovanovCohomology i j), IsCompl S T ∧ IsAddCyclic S ∧
        0 < Nat.card S ∧ Even (Nat.card S) :=
  sorry

/-- **Non-split alternating links have 2-torsion, the Hopf chains excepted** (Shumakovitch).  Let
`L` be an oriented link in `ℝ³` with at least two components that is non-split, has an
alternating diagram, and is not a Hopf chain.  Then for some integers `i` and `j` the integral
Khovanov group `Kh^{i,j}(L)` has an element of additive order exactly `2`.

Catalogue: qt-thm-w-shumakovitch-2-torsion-in-khovanov-homology-of-n
First proved or stated (we believe): Shumakovitch (2004), Torsion of the Khovanov homology; Asaeda, Przytycki (2004), Khovanov homology: torsion and thickness. -/
theorem exists_addOrderOf_eq_two_of_isAlternating_of_not_isHopfChain {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 2 ≤ n) (hA : L.IsAlternating)
    (hS : ¬L.IsSplitLink) (hH : ¬L.IsHopfChain) :
    ∃ i j : ℤ, ∃ x : L.khovanovCohomology i j, addOrderOf x = 2 :=
  sorry

end KhovanovB
