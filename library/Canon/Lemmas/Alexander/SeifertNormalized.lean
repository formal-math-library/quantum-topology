/-
The symmetrised determinant of a Seifert matrix is Conway-normalised.
-/
import Canon.Alexander.Normalized
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant

/-!
# The symmetrised Seifert determinant is Conway-normalised

Let `S` be an integral square matrix of even size `2 g` with `det (S - Sᵀ) = 1`, as is every
Seifert matrix of a knot on a surface of genus `g`.  Then the Laurent polynomial
`Δ = T ^ (-g) * det (T S - Sᵀ)` is Conway-normalised in the sense of
`Alexander.IsConwayNormalized`, and `Δ` with all its exponents doubled is the symmetric
determinant `det (T S - T⁻¹ Sᵀ)`.  This restates `Matrix.seifert_normalized` with the predicate
`Alexander.IsConwayNormalized`.
-/

open scoped LaurentPolynomial

open LaurentPolynomial

namespace Alexander

/-- For an integral matrix `S` of size `2 g` with `det (S - Sᵀ) = 1`, the Laurent polynomial
`T ^ (-g) * det (T S - Sᵀ)` is Conway-normalised, and doubling its exponents gives
`det (T S - T⁻¹ Sᵀ)`. -/
theorem isConwayNormalized_det_seifert {g : ℕ} (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hdet : (S - S.transpose).det = 1) :
    IsConwayNormalized
        ((T (-(g : ℤ)) : ℤ[T;T⁻¹]) * ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det) ∧
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
          ((T (-(g : ℤ)) : ℤ[T;T⁻¹]) * ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det) =
        ((T 1 : ℤ[T;T⁻¹]) • S.map C - (T (-1) : ℤ[T;T⁻¹]) • S.transpose.map C).det := by
  obtain ⟨h₁, h₂, h₃⟩ := Matrix.seifert_normalized S g (Fintype.card_fin _) hdet
  exact ⟨⟨h₁, h₂⟩, h₃⟩

end Alexander
