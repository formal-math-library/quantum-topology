import Canon.KhovanovRozansky.Resolution
import Canon.MatrixFactorization.Functors
import Mathlib.Algebra.Homology.Double

/-!
# The complex of factorizations of a crossing

The maps `χ₀` and `χ₁` between the factorizations of the two resolutions of a crossing, and the
complex of two factorizations that Khovanov and Rozansky attach to a positive and to a negative
crossing.

## Main definitions

* `KhovanovRozansky.chiZeroB`, `KhovanovRozansky.chiOneB`: the homomorphisms `χ₀`, `χ₁`.
* `KhovanovRozansky.crossingComplexB`: the complex of factorizations of a crossing.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-- The homomorphism `χ₀ : C(Γ⁰){1 - n} → C(Γ¹){-n}` given by the matrices `U₀`, `U₁` with the
integer parameter `μ`; as a map `C(Γ⁰) → C(Γ¹)` it has degree `1`. -/
noncomputable def chiZeroB (n : ℕ) (μ : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n)
      ⟶ (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n) :=
  ⟨Matrix.toLin' (Matrix.fromBlocks
      (chiZeroMatrices n μ (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)).1 0 0
      (chiZeroMatrices n μ (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)).2),
    isGradedMap_toLin'_fromBlocks
      (fun g => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + (1 - n))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) + (-n)) _ _
      (fun i j => (hasDegree_chiZeroMatrices_fst n i₁ i₂ i₃ i₄ μ i j).congr
        (by fin_cases i <;> fin_cases j <;> simp <;> ring))
      (fun i j => (hasDegree_chiZeroMatrices_snd n i₁ i₂ i₃ i₄ μ i j).congr
        (by fin_cases i <;> fin_cases j <;> simp <;> ring)),
    toLin'_fromBlocks_comp (chiZeroMatrices_snd_mul n _ _ _ _ μ)
      (chiZeroMatrices_fst_mul n _ _ _ _ μ)⟩

/-- The homomorphism `χ₁ : C(Γ¹){n} → C(Γ⁰){n - 1}` given by the matrices `V₀`, `V₁` with the
integer parameter `l`; as a map `C(Γ¹) → C(Γ⁰)` it has degree `1`. -/
noncomputable def chiOneB (n : ℕ) (l : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionOne n i₁ i₂ i₃ i₄).gradingShift n
      ⟶ (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) :=
  ⟨Matrix.toLin' (Matrix.fromBlocks
      (chiOneMatrices n l (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)).1 0 0
      (chiOneMatrices n l (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)).2),
    isGradedMap_toLin'_fromBlocks
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) + n)
      (fun g => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + (n - 1)) _ _
      (fun i j => (hasDegree_chiOneMatrices_fst n i₁ i₂ i₃ i₄ l i j).congr
        (by fin_cases i <;> fin_cases j <;> simp <;> ring))
      (fun i j => (hasDegree_chiOneMatrices_snd n i₁ i₂ i₃ i₄ l i j).congr
        (by fin_cases i <;> fin_cases j <;> simp <;> ring)),
    toLin'_fromBlocks_comp (chiOneMatrices_snd_mul n _ _ _ _ l)
      (chiOneMatrices_fst_mul n _ _ _ _ l)⟩

/-- The complex of factorizations `Cᵖ` of a crossing `p` with marks `i₁`, `i₂` on the outgoing
strands and `i₃`, `i₄` on the incoming ones. For a positive crossing it is
`0 → C(Γ⁰){1 - n} → C(Γ¹){-n} → 0` with differential `χ₀`, and for a negative crossing it is
`0 → C(Γ¹){n} → C(Γ⁰){n - 1} → 0` with differential `χ₁`; in both cases the factorization of the
oriented resolution `Γ⁰` sits in cohomological degree `0`.

See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.82
Convention: the maps `χ₀` and `χ₁` are taken with the parameters `μ = 0` and `λ = 0`; other values give homotopic maps. -/
noncomputable def crossingComplexB (n : ℕ) (positive : Bool) (i₁ i₂ i₃ i₄ : ι) :
    CochainComplex (GradedFactorization ι n (crossingPotential n i₁ i₂ i₃ i₄)) ℤ :=
  if positive then
    HomologicalComplex.double (chiZeroB n 0 i₁ i₂ i₃ i₄)
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  else
    HomologicalComplex.double (chiOneB n 0 i₁ i₂ i₃ i₄)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)

end KhovanovRozansky
