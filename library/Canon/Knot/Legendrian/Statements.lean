/-
Ng's Khovanov bound on the Thurston–Bennequin number: statement.
-/
import Canon.Khovanov.LinkCohomology
import Canon.Knot.Legendrian

/-!
# Ng's bound on the Thurston–Bennequin number

The Thurston–Bennequin number of a Legendrian link is at most the least `j - i` for which the
Khovanov group in homological degree `i` and quantum degree `j` is non-zero.
-/

open scoped Manifold

namespace Knot.Link

/-- **Ng's Khovanov bound.**  Let `Λ` be a Legendrian link with at least one component in `ℝ³`
with `ker (dz - y dx)`.  The set of the integers `j - i` over the bidegrees `(i, j)` in which the
Khovanov cohomology of the oriented link, with integer coefficients, is non-zero is non-empty and
bounded below; `Λ` has a Thurston–Bennequin number, and every such number is at most each member
of this set.  Here `i` is the homological and `j` the quantum degree, normalised so that a
positive diagram has its groups in degrees `i ≥ 0`.

Catalogue: qt-thm-w-ng-s-khovanov-homology-upper-bound-on-the-thurst
First proved or stated (we believe): Ng (2005), A Legendrian Thurston–Bennequin bound from Khovanov homology. -/
theorem isThurstonBennequinNumber_le_khovanovCohomology {n : ℕ} (hn : 1 ≤ n)
    (Λ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hΛ : Λ.IsLegendrian) :
    {m : ℤ | ∃ i j : ℤ, j - i = m ∧ Nontrivial (Λ.khovanovCohomology i j)}.Nonempty ∧
      BddBelow {m : ℤ | ∃ i j : ℤ, j - i = m ∧ Nontrivial (Λ.khovanovCohomology i j)} ∧
      (∃ z : ℤ, Λ.IsThurstonBennequinNumber z) ∧
      ∀ z : ℤ, Λ.IsThurstonBennequinNumber z → ∀ i j : ℤ,
        Nontrivial (Λ.khovanovCohomology i j) → z ≤ j - i :=
  sorry

end Knot.Link
