/-
Formal Gaussian integration of Jacobi series along some of the colours.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.Parts
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Gaussian integration along a set of variables

A series on the colours `C ⊕ S` is Gaussian in the variable `S` when it is the exponential of the
struts of a symmetric `S × S` matrix times an `S`-substantial series. If the matrix is invertible
the series can be integrated along `S`; the colours in `C` stay.

## Main definitions

* `FiniteTypeFoundations.IsGaussianAlong L G`: `G = [L/2] ⊔ P` with `P` substantial in `S`.
* `FiniteTypeFoundations.gaussianIntegralAlong L G`: the integral `⟨[-L⁻¹/2], P⟩_S`.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {C S : Type} [Fintype S] [DecidableEq S]

/-- The series `P = [-L/2] ⊔ G` that is left of `G` when the struts of `L` between the colours in
`S` are taken out, so that `G = [L/2] ⊔ P`. -/
def gaussianRemainder (L : Matrix S S ℚ) (G : JacobiSeries ℚ (C ⊕ S)) : JacobiSeries ℚ (C ⊕ S) :=
  JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L)) * G

/-- The series `G` on the colours `C ⊕ S` is **Gaussian in the variable `S`** with the matrix `L`:
`L` is symmetric and `G = [L/2] ⊔ P` for a series `P` in which no strut has both ends coloured
by `S`, so `L` is its covariance matrix. It is non-degenerate when moreover `L` is invertible.

See more: chm-functorial-lmo-invariant p.16
See more: bgrt-aarhus-integral-rational p.13
Convention: the covariance matrix, which a series starting with the empty diagram determines, is an argument, so `G` is Gaussian in `S` if some `L` fits; rational coefficients; the skeleton is empty; components without legs are allowed. -/
def IsGaussianAlong (L : Matrix S S ℚ) (G : JacobiSeries ℚ (C ⊕ S)) : Prop :=
  L.IsSymm ∧ gaussianRemainder L G ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)

/-- The **formal Gaussian integral** `∫_S G = ⟨[-L⁻¹/2], P⟩_S` of `G = [L/2] ⊔ P` along the
colours in `S`: the legs of `P` coloured by `S` are glued in pairs through struts weighted by
minus the entries of `L⁻¹`. The result is a series on the colours `C`.

See more: chm-functorial-lmo-invariant p.16
Convention: meant for a non-degenerate Gaussian; on other pairs the same formula, with the junk value `0` for the inverse of a singular matrix. -/
def gaussianIntegralAlong (L : Matrix S S ℚ) (G : JacobiSeries ℚ (C ⊕ S)) : JacobiSeries ℚ C :=
  JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
    (JacobiSeries.pairing ℚ C Empty S (gaussianRemainder L G)
      (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L⁻¹))))

end FiniteTypeFoundations

end
