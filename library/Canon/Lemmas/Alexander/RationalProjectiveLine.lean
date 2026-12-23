import Canon.Lemmas.Alexander.RationalGroupPolynomial
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Manifold3.ProjectiveLinking

/-!
# The rational Alexander polynomial of the projective line

The projective line of real projective three-space `Knot.projectiveLine` is a knot in a rational
homology sphere that is not an integral one: the first homology group of the ambient manifold
has two elements.  The complement of the knot is a circle up to homotopy, so its group is
infinite cyclic, the Alexander module is trivial, and the rational Alexander polynomial of the
group normalised to `n ≠ 0` is the constant `n`
(`Alexander.isRationalAlexanderPolynomialOfGroup_projectiveLine_iff`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open LaurentPolynomial

open scoped Manifold

namespace Alexander

/-- The complement of the projective line of real projective three-space is path connected. -/
theorem pathConnectedSpace_complement_projectiveLine :
    PathConnectedSpace ↥Knot.projectiveLine.complement :=
  Knot.pathConnectedSpace_compl_projectiveLine

/-- The group of the projective line of real projective three-space is infinite cyclic. -/
theorem nonempty_mulEquiv_fundamentalGroup_complement_projectiveLine
    (x : ↥Knot.projectiveLine.complement) :
    Nonempty (FundamentalGroup ↥Knot.projectiveLine.complement x ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := Knot.nonempty_homotopyEquiv_compl_projectiveLine
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e x).trans
    (Circle.fundamentalGroupEquiv (e x))⟩

/-- The first integral homology group of real projective three-space has two elements. -/
theorem card_singularHomology_one_projective :
    Nat.card (AlgebraicTopology.singularHomology ℤ 1
      (Manifold3.SphereQuotient Quaternion.signSubgroup)) = 2 :=
  Manifold3.card_homology_one_projective

/-- **The projective line.** The rational Alexander polynomial of the group of the projective
line of real projective three-space, normalised to `n ≠ 0`, is the constant `n`. -/
theorem isRationalAlexanderPolynomialOfGroup_projectiveLine_iff
    (x : ↥Knot.projectiveLine.complement) {n : ℕ} (hn : n ≠ 0) (Δ : ℚ[T;T⁻¹]) :
    IsRationalAlexanderPolynomialOfGroup
      (FundamentalGroup ↥Knot.projectiveLine.complement x) n Δ ↔ Δ = C (n : ℚ) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_fundamentalGroup_complement_projectiveLine x
  exact isRationalAlexanderPolynomialOfGroup_iff_of_mulEquiv e hn Δ

end Alexander
