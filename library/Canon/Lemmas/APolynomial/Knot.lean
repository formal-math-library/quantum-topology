/-
The deformation variety and the A-polynomial of a knot: independence of the peripheral pair,
invariance under isotopy, existence and uniqueness.
-/
import Canon.APolynomial
import Canon.Lemmas.APolynomial.Basic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.PeripheralPairInvariance

/-!
# The A-polynomial of a knot in the 3-sphere

The deformation variety `Knot.deformationVariety K` and the A-polynomials `Knot.IsAPolynomial K A`
of a knot `K` in the 3-sphere are the eigenvalue set and the A-polynomials of the group of `K`
with a peripheral pair, a meridian together with the preferred longitude.  Two peripheral pairs
of one knot, at any base points, correspond under an isomorphism of the groups, and so do the
peripheral pairs of isotopic knots; hence:

* `Knot.deformationVariety_eq`, `Knot.isAPolynomial_iff`: the deformation variety of `K` is the
  eigenvalue set, and the A-polynomials of `K` are the A-polynomials, of the group of `K` at any
  base point with any peripheral pair.
* `Knot.zeroLocus_vanishingIdeal_deformationVariety`: the Zariski closure of the deformation
  variety of `K` is the closed deformation variety of the group of `K` with a peripheral pair.
* `Knot.Link.IsotopicB.deformationVariety_eq`, `Knot.Link.IsotopicB.isAPolynomial_iff`: isotopic
  knots have the same deformation variety and the same A-polynomials.
* `Knot.exists_isAPolynomial`, `Knot.IsAPolynomial.eq_or_eq_neg`: every knot has an A-polynomial,
  unique up to sign.
-/

open Metric
open scoped Manifold

namespace Knot

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every knot in the 3-sphere has a peripheral pair at some base point: the meridian class and
the parallel class of a zero-framed tube that preserves orientation. -/
theorem exists_basePoint_isPeripheralPair
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x), IsPeripheralPair K μ ℓ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, hz, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  exact ⟨_, _, _, T, hz, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

/-- Isotopic knots with peripheral pairs `(μ, ℓ)` and `(μ', ℓ')` have the same eigenvalue set:
the set of pairs of eigenvalues of the longitude and the meridian on a common eigenvector of a
representation of the group of the knot in `SL₂(ℂ)`. -/
theorem Link.IsotopicB.eigenvalueSet_eq (h : K.IsotopicB K') {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ) {x' : K'.complement}
    {μ' ℓ' : FundamentalGroup K'.complement x'} (hp' : IsPeripheralPair K' μ' ℓ') :
    APolynomial.eigenvalueSet (FundamentalGroup K.complement x) ℓ μ =
      APolynomial.eigenvalueSet (FundamentalGroup K'.complement x') ℓ' μ' := by
  obtain ⟨e, rfl, rfl⟩ := h.exists_mulEquiv_of_isPeripheralPair hp hp'
  exact (APolynomial.eigenvalueSet_map_mulEquiv e ℓ μ).symm

/-- The deformation variety of a knot is the eigenvalue set of the group of the knot, at any base
point, with any peripheral pair: the set of the pairs of eigenvalues of the longitude and the
meridian on a common eigenvector of a representation in `SL₂(ℂ)`. -/
theorem deformationVariety_eq {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (hp : IsPeripheralPair K μ ℓ) :
    deformationVariety K =
      APolynomial.eigenvalueSet (FundamentalGroup K.complement x) ℓ μ := by
  ext p
  refine ⟨?_, fun hx => ⟨x, μ, ℓ, hp, hx⟩⟩
  rintro ⟨x', μ', ℓ', hp', hx⟩
  rwa [(Link.IsotopicB.refl K).eigenvalueSet_eq hp hp']

/-- The Zariski closure in `ℂ²` of the deformation variety of a knot is the closed deformation
variety of the group of the knot, at any base point, with any peripheral pair. -/
theorem zeroLocus_vanishingIdeal_deformationVariety {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ) :
    MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (deformationVariety K)) =
      APolynomial.deformationVariety (FundamentalGroup K.complement x) ℓ μ := by
  rw [deformationVariety_eq hp, APolynomial.deformationVariety]

/-- The A-polynomials of a knot are the A-polynomials of the group of the knot, at any base
point, with any peripheral pair. -/
theorem isAPolynomial_iff {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (hp : IsPeripheralPair K μ ℓ) {A : MvPolynomial (Fin 2) ℤ} :
    IsAPolynomial K A ↔ _root_.IsAPolynomial (FundamentalGroup K.complement x) ℓ μ A := by
  refine ⟨?_, fun hA => ⟨x, μ, ℓ, hp, hA⟩⟩
  rintro ⟨x', μ', ℓ', hp', hA⟩
  exact (_root_.IsAPolynomial.congr ((Link.IsotopicB.refl K).eigenvalueSet_eq hp' hp)).1 hA

/-- Isotopic knots have the same deformation variety. -/
theorem Link.IsotopicB.deformationVariety_eq (h : K.IsotopicB K') :
    deformationVariety K = deformationVariety K' := by
  obtain ⟨x, μ, ℓ, hp⟩ := exists_basePoint_isPeripheralPair K
  obtain ⟨x', μ', ℓ', hp'⟩ := exists_basePoint_isPeripheralPair K'
  rw [Knot.deformationVariety_eq hp, Knot.deformationVariety_eq hp', h.eigenvalueSet_eq hp hp']

/-- Isotopic knots have the same A-polynomials. -/
theorem Link.IsotopicB.isAPolynomial_iff (h : K.IsotopicB K') {A : MvPolynomial (Fin 2) ℤ} :
    IsAPolynomial K A ↔ IsAPolynomial K' A := by
  obtain ⟨x, μ, ℓ, hp⟩ := exists_basePoint_isPeripheralPair K
  obtain ⟨x', μ', ℓ', hp'⟩ := exists_basePoint_isPeripheralPair K'
  rw [Knot.isAPolynomial_iff hp, Knot.isAPolynomial_iff hp']
  exact _root_.IsAPolynomial.congr (h.eigenvalueSet_eq hp hp')

/-- Every knot in the 3-sphere has an A-polynomial. -/
theorem exists_isAPolynomial (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ A : MvPolynomial (Fin 2) ℤ, IsAPolynomial K A := by
  obtain ⟨x, μ, ℓ, hp⟩ := exists_basePoint_isPeripheralPair K
  obtain ⟨A, hA⟩ := _root_.IsAPolynomial.exists_polynomial ℓ μ
  exact ⟨A, x, μ, ℓ, hp, hA⟩

/-- Two A-polynomials of a knot are equal up to sign. -/
theorem IsAPolynomial.eq_or_eq_neg {A B : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial K A)
    (hB : IsAPolynomial K B) : B = A ∨ B = -A := by
  obtain ⟨x, μ, ℓ, hp, hA'⟩ := hA
  exact APolynomial.eq_or_eq_neg_of_isAPolynomial hA' ((Knot.isAPolynomial_iff hp).1 hB)

end Knot
