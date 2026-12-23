import Canon.KhovanovRozansky.Crossing

/-!
# Tests for the complex of factorizations of a crossing

The two terms of the complex of a positive and of a negative crossing and the vanishing of all
other terms, the graded Euler characteristics of the two complexes and the skein relation
between them, the differential as the map `χ₀`, respectively `χ₁`, with its two matrices, the
independence of the choice of the parameters `μ` and `λ` up to homotopy, and the composites
`χ₁ χ₀` and `χ₀ χ₁`, both homotopic to the multiplication by `x₁ - x₃`.
-/

namespace KhovanovRozansky

open CategoryTheory MatrixFactorization MvPolynomial

variable {ι : Type}

/-- Value. The complex of a positive crossing has `C(Γ⁰){1 - n}` in cohomological degree `0`. -/
theorem crossingComplex_true_X_zero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingComplexB n true i₁ i₂ i₃ i₄).X 0
      = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n) :=
  if_pos rfl

/-- Value. The complex of a positive crossing has `C(Γ¹){-n}` in cohomological degree `1`. -/
theorem crossingComplex_true_X_one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingComplexB n true i₁ i₂ i₃ i₄).X 1
      = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n) :=
  (if_neg (by decide)).trans (if_pos rfl)

/-- Value. The complex of a negative crossing has `C(Γ¹){n}` in cohomological degree `-1`. -/
theorem crossingComplex_false_X_neg_one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingComplexB n false i₁ i₂ i₃ i₄).X (-1)
      = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift n :=
  if_pos rfl

/-- Value. The complex of a negative crossing has `C(Γ⁰){n - 1}` in cohomological degree `0`. -/
theorem crossingComplex_false_X_zero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingComplexB n false i₁ i₂ i₃ i₄).X 0
      = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) :=
  (if_neg (by decide)).trans (if_pos rfl)

/-- Value. The complex of a positive crossing is zero outside the cohomological degrees `0` and
`1`. -/
theorem isZero_crossingComplex_true_X (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) (h0 : k ≠ 0)
    (h1 : k ≠ 1) : Limits.IsZero ((crossingComplexB n true i₁ i₂ i₃ i₄).X k) :=
  HomologicalComplex.isZero_double_X (chiZeroB n 0 i₁ i₂ i₃ i₄)
    (show (ComplexShape.up ℤ).Rel 0 1 by simp) k h0 h1

/-- Value. The complex of a negative crossing is zero outside the cohomological degrees `-1` and
`0`. -/
theorem isZero_crossingComplex_false_X (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) (h0 : k ≠ -1)
    (h1 : k ≠ 0) : Limits.IsZero ((crossingComplexB n false i₁ i₂ i₃ i₄).X k) :=
  HomologicalComplex.isZero_double_X (chiOneB n 0 i₁ i₂ i₃ i₄)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) k h0 h1

/-- The number of basis elements of degree `k` of a graded factorization: the coefficient of
`qᵏ` in the graded rank of its module. -/
noncomputable def gradedRank {n : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (k : ℤ) : ℤ :=
  Nat.card {g : M.Gen // M.deg g = k}

/-- The coefficient of `qᵏ` in the graded Euler characteristic of a complex of factorizations
that vanishes outside the cohomological degrees `-1`, `0` and `1`: the graded rank of the term
in degree `0` minus those of the terms in the degrees `1` and `-1`. -/
noncomputable def gradedEulerChar {n : ℕ} {w : MvPolynomial ι ℚ}
    (C : CochainComplex (GradedFactorization ι n w) ℤ) (k : ℤ) : ℤ :=
  gradedRank (C.X 0) k - gradedRank (C.X 1) k - gradedRank (C.X (-1)) k

/-- A grading shift by `s` multiplies the graded rank by `qˢ`. -/
theorem gradedRank_gradingShift {n : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (s k : ℤ) : gradedRank (M.gradingShift s) k = gradedRank M (k - s) := by
  unfold gradedRank
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by
    show M.deg g + s = k ↔ M.deg g = k - s
    constructor <;> intro h <;> omega)

/-- A zero object has no basis elements, so its graded rank vanishes. -/
theorem gradedRank_of_isZero {n : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (h : Limits.IsZero M) (k : ℤ) : gradedRank M k = 0 := by
  have h0 : (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) = 0 :=
    congrArg Subtype.val (h.eq_of_src (𝟙 _) 0)
  have hG : IsEmpty M.Gen :=
    ⟨fun g => M.basis.ne_zero g (by simpa using LinearMap.congr_fun h0 (M.basis g))⟩
  unfold gradedRank
  simp

/-- Value. The graded Euler characteristic of the complex of a positive crossing is
`q¹⁻ⁿ rank C(Γ⁰) - q⁻ⁿ rank C(Γ¹)`, coefficient by coefficient: the first line of the source's
reduction of a crossing to planar graphs. -/
theorem gradedEulerChar_crossingComplex_true (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    gradedEulerChar (crossingComplexB n true i₁ i₂ i₃ i₄) k
      = gradedRank (resolutionZero n i₁ i₂ i₃ i₄) (k - (1 - n))
        - gradedRank (resolutionOne n i₁ i₂ i₃ i₄) (k + n) := by
  unfold gradedEulerChar
  rw [gradedRank_of_isZero _
      (isZero_crossingComplex_true_X n i₁ i₂ i₃ i₄ (-1) (by decide) (by decide)),
    crossingComplex_true_X_zero, crossingComplex_true_X_one, gradedRank_gradingShift,
    gradedRank_gradingShift, sub_zero, sub_neg_eq_add]

/-- Value. The graded Euler characteristic of the complex of a negative crossing is
`qⁿ⁻¹ rank C(Γ⁰) - qⁿ rank C(Γ¹)`, coefficient by coefficient: the second line of the source's
reduction of a crossing to planar graphs. -/
theorem gradedEulerChar_crossingComplex_false (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    gradedEulerChar (crossingComplexB n false i₁ i₂ i₃ i₄) k
      = gradedRank (resolutionZero n i₁ i₂ i₃ i₄) (k - (n - 1))
        - gradedRank (resolutionOne n i₁ i₂ i₃ i₄) (k - n) := by
  unfold gradedEulerChar
  rw [gradedRank_of_isZero _
      (isZero_crossingComplex_false_X n i₁ i₂ i₃ i₄ 1 (by decide) (by decide)),
    crossingComplex_false_X_zero, crossingComplex_false_X_neg_one, gradedRank_gradingShift,
    gradedRank_gradingShift, sub_zero]

/-- Property. The skein relation. With `χ` the graded Euler characteristic, the complexes `C⁺`
of a positive and `C⁻` of a negative crossing satisfy `qⁿ χ(C⁺) - q⁻ⁿ χ(C⁻) = (q - q⁻¹) rank C(Γ⁰)`,
coefficient by coefficient: the relation defining the polynomial `P_n`, the specialisation
`a = qⁿ`, `b = q - q⁻¹` of the HOMFLY polynomial, with the oriented resolution on the right. -/
theorem gradedEulerChar_crossingComplex_skein (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    gradedEulerChar (crossingComplexB n true i₁ i₂ i₃ i₄) (k - n)
        - gradedEulerChar (crossingComplexB n false i₁ i₂ i₃ i₄) (k + n)
      = gradedRank (resolutionZero n i₁ i₂ i₃ i₄) (k - 1)
        - gradedRank (resolutionZero n i₁ i₂ i₃ i₄) (k + 1) := by
  rw [gradedEulerChar_crossingComplex_true, gradedEulerChar_crossingComplex_false]
  have e1 : k - n - (1 - (n : ℤ)) = k - 1 := by ring
  have e2 : k + n - ((n : ℤ) - 1) = k + 1 := by ring
  have e3 : k - n + (n : ℤ) = k := by ring
  have e4 : k + n - (n : ℤ) = k := by ring
  rw [e1, e2, e3, e4]
  ring

/-- Value. The differential of the complex of a positive crossing is the map `χ₀` with `μ = 0`,
from the term in degree `0` to the term in degree `1`. -/
theorem crossingComplex_true_d (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingComplexB n true i₁ i₂ i₃ i₄).d 0 1
      = eqToHom (crossingComplex_true_X_zero n i₁ i₂ i₃ i₄) ≫ chiZeroB n 0 i₁ i₂ i₃ i₄
        ≫ eqToHom (crossingComplex_true_X_one n i₁ i₂ i₃ i₄).symm :=
  HomologicalComplex.double_d (chiZeroB n 0 i₁ i₂ i₃ i₄)
    (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide)

/-- Value. The differential of the complex of a negative crossing is the map `χ₁` with `λ = 0`,
from the term in degree `-1` to the term in degree `0`. -/
theorem crossingComplex_false_d (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingComplexB n false i₁ i₂ i₃ i₄).d (-1) 0
      = eqToHom (crossingComplex_false_X_neg_one n i₁ i₂ i₃ i₄) ≫ chiOneB n 0 i₁ i₂ i₃ i₄
        ≫ eqToHom (crossingComplex_false_X_zero n i₁ i₂ i₃ i₄).symm :=
  HomologicalComplex.double_d (chiOneB n 0 i₁ i₂ i₃ i₄)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (by decide)

/-- The differential of the complex of a positive crossing, between the terms `C(Γ⁰){1 - n}` and
`C(Γ¹){-n}` themselves. -/
noncomputable def positiveCrossingHom (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n)
      ⟶ (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n) :=
  eqToHom (crossingComplex_true_X_zero n i₁ i₂ i₃ i₄).symm
    ≫ (crossingComplexB n true i₁ i₂ i₃ i₄).d 0 1
    ≫ eqToHom (crossingComplex_true_X_one n i₁ i₂ i₃ i₄)

/-- The differential of the complex of a negative crossing, between the terms `C(Γ¹){n}` and
`C(Γ⁰){n - 1}` themselves. -/
noncomputable def negativeCrossingHom (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionOne n i₁ i₂ i₃ i₄).gradingShift n
      ⟶ (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) :=
  eqToHom (crossingComplex_false_X_neg_one n i₁ i₂ i₃ i₄).symm
    ≫ (crossingComplexB n false i₁ i₂ i₃ i₄).d (-1) 0
    ≫ eqToHom (crossingComplex_false_X_zero n i₁ i₂ i₃ i₄)

/-- The differential of a positive crossing between the terms themselves is `χ₀` with `μ = 0`. -/
theorem positiveCrossingHom_eq (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    positiveCrossingHom n i₁ i₂ i₃ i₄ = chiZeroB n 0 i₁ i₂ i₃ i₄ := by
  unfold positiveCrossingHom
  rw [crossingComplex_true_d]
  simp

/-- The differential of a negative crossing between the terms themselves is `χ₁` with `λ = 0`. -/
theorem negativeCrossingHom_eq (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    negativeCrossingHom n i₁ i₂ i₃ i₄ = chiOneB n 0 i₁ i₂ i₃ i₄ := by
  unfold negativeCrossingHom
  rw [crossingComplex_false_d]
  simp

/-- The differential of the complex of a positive crossing as a linear map from the module of
`C(Γ⁰)` to the module of `C(Γ¹)`; the grading shifts do not change the modules. -/
noncomputable def positiveCrossingMap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionZero n i₁ i₂ i₃ i₄).carrier
      →ₗ[MvPolynomial ι ℚ] (resolutionOne n i₁ i₂ i₃ i₄).carrier :=
  (positiveCrossingHom n i₁ i₂ i₃ i₄).1

/-- The differential of the complex of a negative crossing as a linear map from the module of
`C(Γ¹)` to the module of `C(Γ⁰)`; the grading shifts do not change the modules. -/
noncomputable def negativeCrossingMap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionOne n i₁ i₂ i₃ i₄).carrier
      →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier :=
  (negativeCrossingHom n i₁ i₂ i₃ i₄).1

/-- Value. The differential of a positive crossing is given by the matrices `U₀`, on the even
parts, and `U₁`, on the odd parts, of the map `χ₀` with `μ = 0`: the rows of `U₀` are
`(x₄ - x₂, 0)` and `(a₁, 1)` with `a₁ = -u₂ + (u₁ + x₁ u₂ - π₂₃) / (x₁ - x₄)`, and the rows of
`U₁` are `(x₄, -x₂)` and `(-1, 1)`. -/
theorem positiveCrossingMap_eq_toLin' (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    positiveCrossingMap n i₁ i₂ i₃ i₄ = Matrix.toLin' (Matrix.fromBlocks
      !![X i₄ - X i₂, 0;
        crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄) - wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄), 1]
      0 0 !![X i₄, -X i₂; -1, 1]) := by
  unfold positiveCrossingMap
  rw [positiveCrossingHom_eq]
  show Matrix.toLin' (Matrix.fromBlocks (chiZeroMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).1 0 0
    (chiZeroMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).2) = _
  congr 2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices]

/-- Value. The differential of a negative crossing is given by the matrices `V₀`, on the even
parts, and `V₁`, on the odd parts, of the map `χ₁` with `λ = 0`: the rows of `V₀` are `(1, 0)`
and `(a₂, x₁ - x₃)` with `a₂ = (u₁ + x₁ u₂ - π₂₃) / (x₄ - x₁)`, and the rows of `V₁` are
`(1, x₃)` and `(1, x₁)`. -/
theorem negativeCrossingMap_eq_toLin' (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    negativeCrossingMap n i₁ i₂ i₃ i₄ = Matrix.toLin' (Matrix.fromBlocks
      !![1, 0; -crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄), X i₁ - X i₃]
      0 0 !![1, X i₃; 1, X i₁]) := by
  unfold negativeCrossingMap
  rw [negativeCrossingHom_eq]
  show Matrix.toLin' (Matrix.fromBlocks (chiOneMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).1 0 0
    (chiOneMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).2) = _
  congr 2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chiOneMatrices]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chiOneMatrices]

/-- Value. The quotient in the entries `a₁` and `a₂` is the quotient of `u₁ + x₁ u₂ - π₂₃` by
`x₁ - x₄`. -/
theorem crossingQuot_mul_X_sub_X (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    crossingQuot n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄) * (X i₁ - X i₄)
      = wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄) + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)
        - arcPoly n (X i₂) (X i₃) :=
  crossingQuot_mul_sub n _ _ _ _

/-- A difference of block diagonal maps is `h d + d' h` for a block antidiagonal map `h` as soon
as this holds for the blocks. -/
theorem toLin'_fromBlocks_sub_eq_homotopy {R : Type} [CommRing R]
    (A₀ A₁ B₀ B₁ H₀ H₁ D₀ D₁ D₀' D₁' : Matrix (Fin 2) (Fin 2) R)
    (h₀ : A₀ - B₀ = H₁ * D₀ + D₁' * H₀) (h₁ : A₁ - B₁ = H₀ * D₁ + D₀' * H₁) :
    Matrix.toLin' (Matrix.fromBlocks A₀ 0 0 A₁) - Matrix.toLin' (Matrix.fromBlocks B₀ 0 0 B₁)
      = Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
        + Matrix.toLin' (Matrix.fromBlocks 0 D₁' D₀' 0)
          ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) := by
  have e : Matrix.fromBlocks A₀ 0 0 A₁ - Matrix.fromBlocks B₀ 0 0 B₁
      = Matrix.fromBlocks (A₀ - B₀) 0 0 (A₁ - B₁) := by
    ext (i | i) (j | j) <;> simp
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add, ← map_sub,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, e, h₀, h₁]
  simp

/-- The linear map of a block antidiagonal matrix reverses parity and has degree `k` as soon as
the entries of both blocks are homogeneous of the degrees prescribed by the degrees of the basis
elements. -/
theorem isGradedMap_toLin'_fromBlocks_antidiagonal (dG dH : Fin 2 ⊕ Fin 2 → ℤ) (k : ℤ)
    (H₀ H₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
    (h₀ : ∀ i j, HasDegree (H₀ i j) (dG (Sum.inl j) + k - dH (Sum.inr i)))
    (h₁ : ∀ i j, HasDegree (H₁ i j) (dG (Sum.inr j) + k - dH (Sum.inl i))) :
    IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) dG (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) dH (Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0)) 1
      k := by
  rw [isGradedMap_matrix_iff]
  rintro (g | g) (h | h)
  · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  · exact ⟨fun hne => absurd (zero_add 1).symm hne, h₀ h g⟩
  · exact ⟨fun hne => absurd (show (0 : ZMod 2) = 1 + 1 by decide) hne, h₁ h g⟩
  · exact ⟨fun _ => rfl, HasDegree.zero _⟩

/-- Property. The choice `μ = 0` is harmless: the differential of the complex of a positive
crossing is homotopic to the map `χ₀` taken with any integer `μ`. -/
theorem homotopic_positiveCrossingHom_chiZero (n : ℕ) (μ : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization.Homotopic (positiveCrossingHom n i₁ i₂ i₃ i₄)
      (chiZeroB n μ i₁ i₂ i₃ i₄) := by
  rw [positiveCrossingHom_eq]
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 0 !![-(μ : MvPolynomial ι ℚ), 0; 0, 0] 0),
    isGradedMap_toLin'_fromBlocks_antidiagonal _ _ _ _ _ (fun i j => ?_)
      (fun i j => HasDegree.zero _), ?_⟩
  · fin_cases i <;> fin_cases j
    · refine (HasDegree.intCast (ι := ι) μ).neg.congr ?_
      show (0 : ℤ) = 0 + (1 - n) + -(n + 1) - (1 - n + -1 + -n)
      ring
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · exact HasDegree.zero _
  · refine toLin'_fromBlocks_sub_eq_homotopy _ _ _ _ _ 0 _ _ _ _ ?_ ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices, resolutionOneMatrices]
      all_goals ring
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices, resolutionZeroMatrices]
      all_goals ring

/-- Property. The choice `λ = 0` is harmless: the differential of the complex of a negative
crossing is homotopic to the map `χ₁` taken with any integer `λ`. -/
theorem homotopic_negativeCrossingHom_chiOne (n : ℕ) (l : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization.Homotopic (negativeCrossingHom n i₁ i₂ i₃ i₄)
      (chiOneB n l i₁ i₂ i₃ i₄) := by
  rw [negativeCrossingHom_eq]
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 !![0, 0; 0, -(l : MvPolynomial ι ℚ)] 0 0),
    isGradedMap_toLin'_fromBlocks_antidiagonal _ _ _ _ _ (fun i j => HasDegree.zero _)
      (fun i j => ?_), ?_⟩
  · fin_cases i <;> fin_cases j
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · refine (HasDegree.intCast (ι := ι) l).neg.congr ?_
      show (0 : ℤ) = 3 - n + -1 + n + -(n + 1) - (2 - 2 * n + (n - 1))
      ring
  · refine toLin'_fromBlocks_sub_eq_homotopy _ _ _ _ 0 _ _ _ _ _ ?_ ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [chiOneMatrices, resolutionOneMatrices]
      all_goals ring
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [chiOneMatrices, resolutionZeroMatrices]
      all_goals ring

/-- A composite of block diagonal maps minus a multiple of the identity is `h d + d h` for a
block antidiagonal map `h` as soon as this holds for the blocks. -/
theorem toLin'_fromBlocks_comp_sub_smul_eq_homotopy {R : Type} [CommRing R] (c : R)
    (F₀ F₁ G₀ G₁ H₀ H₁ D₀ D₁ : Matrix (Fin 2) (Fin 2) R)
    (h₀ : G₀ * F₀ - c • 1 = H₁ * D₀ + D₁ * H₀) (h₁ : G₁ * F₁ - c • 1 = H₀ * D₁ + D₀ * H₁) :
    Matrix.toLin' (Matrix.fromBlocks G₀ 0 0 G₁) ∘ₗ Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁)
        - c • LinearMap.id
      = Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
        + Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
          ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) := by
  have e : c • (LinearMap.id : (Fin 2 ⊕ Fin 2 → R) →ₗ[R] (Fin 2 ⊕ Fin 2 → R))
      = Matrix.toLin' (Matrix.fromBlocks (c • 1) 0 0 (c • 1)) := by
    rw [← Matrix.toLin'_one, ← map_smul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      smul_zero]
  have e' : Matrix.toLin' (Matrix.fromBlocks G₀ 0 0 G₁)
      ∘ₗ Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁)
        = Matrix.toLin' (Matrix.fromBlocks (G₀ * F₀) 0 0 (G₁ * F₁)) := by
    rw [← Matrix.toLin'_mul, Matrix.fromBlocks_multiply]
    simp
  rw [e, e']
  exact toLin'_fromBlocks_sub_eq_homotopy _ _ _ _ _ _ _ _ _ _ h₀ h₁

/-- Property. The composite `χ₁ χ₀` of the differentials of a negative and of a positive crossing
is homotopic to the multiplication by `x₁ - x₃` on `C(Γ⁰)`, by a homotopy of degree `1 - n`. -/
theorem negativeCrossingMap_comp_positiveCrossingMap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ h : (resolutionZero n i₁ i₂ i₃ i₄).carrier
        →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier,
      IsGradedMap (resolutionZero n i₁ i₂ i₃ i₄).basis (resolutionZero n i₁ i₂ i₃ i₄).parity
          (resolutionZero n i₁ i₂ i₃ i₄).deg (resolutionZero n i₁ i₂ i₃ i₄).basis
          (resolutionZero n i₁ i₂ i₃ i₄).parity (resolutionZero n i₁ i₂ i₃ i₄).deg h 1 (1 - n)
        ∧ negativeCrossingMap n i₁ i₂ i₃ i₄ ∘ₗ positiveCrossingMap n i₁ i₂ i₃ i₄
            - (X i₁ - X i₃ : MvPolynomial ι ℚ) • (LinearMap.id :
              (resolutionZero n i₁ i₂ i₃ i₄).carrier
                →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier)
          = h ∘ₗ (resolutionZero n i₁ i₂ i₃ i₄).d + (resolutionZero n i₁ i₂ i₃ i₄).d ∘ₗ h := by
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 0 !![-1, 0; -1, 0] 0),
    isGradedMap_toLin'_fromBlocks_antidiagonal _ _ _ _ _ (fun i j => ?_)
      (fun i j => HasDegree.zero _), ?_⟩
  · fin_cases i <;> fin_cases j
    · refine (HasDegree.one (ι := ι)).neg.congr ?_
      show (0 : ℤ) = 0 + (1 - n) - (1 - n)
      ring
    · exact HasDegree.zero _
    · refine (HasDegree.one (ι := ι)).neg.congr ?_
      show (0 : ℤ) = 0 + (1 - n) - (1 - n)
      ring
    · exact HasDegree.zero _
  · rw [positiveCrossingMap_eq_toLin', negativeCrossingMap_eq_toLin']
    have h1 := arcPoly_eq_add_crossingQuot n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)
    have h2 := arcPoly_eq_sub_crossingQuot n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)
    refine toLin'_fromBlocks_comp_sub_smul_eq_homotopy _ _ _ _ _ _ 0 _ _ ?_ ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices]
      all_goals first | ring1 | (rw [h1, h2]; ring1)
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices]
      all_goals ring

/-- Property. The composite `χ₀ χ₁` of the differentials of a positive and of a negative crossing
is homotopic to the multiplication by `x₁ - x₃` on `C(Γ¹)`, by a homotopy of degree `1 - n`. -/
theorem positiveCrossingMap_comp_negativeCrossingMap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ h : (resolutionOne n i₁ i₂ i₃ i₄).carrier
        →ₗ[MvPolynomial ι ℚ] (resolutionOne n i₁ i₂ i₃ i₄).carrier,
      IsGradedMap (resolutionOne n i₁ i₂ i₃ i₄).basis (resolutionOne n i₁ i₂ i₃ i₄).parity
          (resolutionOne n i₁ i₂ i₃ i₄).deg (resolutionOne n i₁ i₂ i₃ i₄).basis
          (resolutionOne n i₁ i₂ i₃ i₄).parity (resolutionOne n i₁ i₂ i₃ i₄).deg h 1 (1 - n)
        ∧ positiveCrossingMap n i₁ i₂ i₃ i₄ ∘ₗ negativeCrossingMap n i₁ i₂ i₃ i₄
            - (X i₁ - X i₃ : MvPolynomial ι ℚ) • (LinearMap.id :
              (resolutionOne n i₁ i₂ i₃ i₄).carrier
                →ₗ[MvPolynomial ι ℚ] (resolutionOne n i₁ i₂ i₃ i₄).carrier)
          = h ∘ₗ (resolutionOne n i₁ i₂ i₃ i₄).d + (resolutionOne n i₁ i₂ i₃ i₄).d ∘ₗ h := by
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 0 !![-1, 0; 0, 0] 0),
    isGradedMap_toLin'_fromBlocks_antidiagonal _ _ _ _ _ (fun i j => ?_)
      (fun i j => HasDegree.zero _), ?_⟩
  · fin_cases i <;> fin_cases j
    · refine (HasDegree.one (ι := ι)).neg.congr ?_
      show (0 : ℤ) = 0 + -1 + (1 - n) - (1 - n + -1)
      ring
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · exact HasDegree.zero _
  · rw [positiveCrossingMap_eq_toLin', negativeCrossingMap_eq_toLin']
    refine toLin'_fromBlocks_comp_sub_smul_eq_homotopy _ _ _ _ _ _ 0 _ _ ?_ ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [resolutionOneMatrices]
      all_goals ring
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [resolutionOneMatrices]
      all_goals ring

/-- Non-example. The differential of the complex of a positive crossing is not zero. -/
theorem crossingComplex_true_d_ne_zero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingComplexB n true i₁ i₂ i₃ i₄).d 0 1 ≠ 0 := by
  intro h
  have h0 : positiveCrossingMap n i₁ i₂ i₃ i₄ = 0 := by
    unfold positiveCrossingMap positiveCrossingHom
    rw [h]
    simp
    rfl
  rw [positiveCrossingMap_eq_toLin'] at h0
  have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single (Sum.inl 1) 1)) (Sum.inl 1)
  simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1
  exact one_ne_zero h1

/-- Non-example. The term in cohomological degree `1` of the complex of a positive crossing is
not zero, while that of a negative crossing is: the sign of the crossing matters. -/
theorem not_isZero_crossingComplex_true_X_one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ¬ Limits.IsZero ((crossingComplexB n true i₁ i₂ i₃ i₄).X 1)
      ∧ Limits.IsZero ((crossingComplexB n false i₁ i₂ i₃ i₄).X 1) := by
  refine ⟨?_, isZero_crossingComplex_false_X n i₁ i₂ i₃ i₄ 1 (by decide) (by decide)⟩
  rw [crossingComplex_true_X_one]
  intro h
  have h0 : (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)
      →ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)) = 0 :=
    congrArg Subtype.val (h.eq_of_src (𝟙 _) 0)
  have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single (Sum.inl 0) 1)) (Sum.inl 0)
  simp at h1

end KhovanovRozansky
