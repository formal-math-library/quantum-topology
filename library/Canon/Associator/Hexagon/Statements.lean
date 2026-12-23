import Mathlib.Algebra.Algebra.Rat
import Canon.Associator.ComplexSeries
import Canon.Associator.Hexagon

/-!
# Furusho's theorem: the pentagon equation and the hexagon equations

For a group-like series in two noncommuting variables with complex coefficients that satisfies
the pentagon equation, some scalar makes the two hexagon equations hold, and any two such
scalars agree up to sign.
-/

namespace Associator

/-- Furusho's theorem, existence.  Let `φ` be a formal series in two noncommuting variables with
complex coefficients.  If `φ` is group-like and satisfies the pentagon equation, then some
complex number `μ` makes the pair `(μ, φ)` satisfy both hexagon equations.

Catalogue: qt-thm-w-furusho-the-pentagon-equation-forces-the-hexagon
First proved or stated (we believe): Furusho (2007), Pentagon and hexagon equations. -/
theorem exists_satisfiesHexagons_of_satisfiesPentagon
    (φ : ComplexSeriesAB)
    (hφ : IsGroupLike φ) (h5 : SatisfiesPentagon φ) :
    ∃ μ : ℂ, SatisfiesHexagons μ φ :=
  sorry

/-- Furusho's theorem, uniqueness.  For a group-like series `φ` with complex coefficients that
satisfies the pentagon equation, two scalars with which it satisfies the hexagon equations are
equal or opposite.

Catalogue: qt-thm-w-furusho-s-theorem-the-hexagon-constant-of-a-pent
First proved or stated (we believe): Drinfeld (1990), On quasitriangular quasi-Hopf algebras and a group closely connected with Gal(Q̄/Q); Furusho (2007), Pentagon and hexagon equations. -/
theorem eq_or_eq_neg_of_satisfiesHexagons
    (φ : ComplexSeriesAB)
    (hφ : IsGroupLike φ) (h5 : SatisfiesPentagon φ) (μ₁ μ₂ : ℂ)
    (h₁ : SatisfiesHexagons μ₁ φ) (h₂ : SatisfiesHexagons μ₂ φ) :
    μ₁ = μ₂ ∨ μ₁ = -μ₂ :=
  sorry

end Associator
