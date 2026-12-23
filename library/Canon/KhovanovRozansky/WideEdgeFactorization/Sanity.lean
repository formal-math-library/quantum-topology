/-
Tests for the factorization of a wide edge.
-/
import Canon.KhovanovRozansky.WideEdgeFactorization
import Canon.KhovanovRozansky.Resolution.Sanity
import Canon.Lemmas.KhovanovRozansky.TwoValues
import Canon.Lemmas.KhovanovRozansky.OneCrossing
import Canon.Lemmas.MatrixFactorization.OfMatrixIso
import Canon.Lemmas.MatrixFactorization.BasisIso

/-!
# Tests for the factorization `C_t` of a wide edge

Write `s = x₁ + x₂ - x₃ - x₄` and `p = x₁ x₂ - x₃ x₄`, and `e₀`, `e₁` for the even and the odd
basis element of each of the two factors, so that `C_t` has the basis `e₀ ⊗ e₀`, `e₁ ⊗ e₀`,
`e₀ ⊗ e₁`, `e₁ ⊗ e₁`, named `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)` below.

* The module: free of rank four, two basis elements in each parity, of the degrees `0` and
  `2 n - 4` (even), `n - 1` and `n - 3` (odd).
* The differential on the basis, with the quotients `u₁`, `u₂` of the source: it is the
  differential of the tensor product of `R → R → R`, with the maps `s` and `u₁`, and of
  `R → R → R`, with the maps `p` and `u₂`; its square is the multiplication by
  `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`.
* Values for `n = 1` (where `u₂ = -2`, and the factorization has no cohomology) and for `n = 2`
  (where `u₂ = -3 (x₃ + x₄)`).
* The link with the factorization `KhovanovRozansky.resolutionOne` of the resolution of a
  crossing with a wide edge: the same factorization up to a shift of the grading by `2 n - 3`.
* The cohomology for `n ≥ 2`: of dimension one at each basis element; so `C_t` is not the
  factorization of the oriented resolution, with any shift of the grading.
* The two edges at each end of the wide edge play the same role.
-/

namespace KhovanovRozansky

open MatrixFactorization CategoryTheory TensorProduct

variable {ι : Type}

/-! ### The module -/

/-- Value. The factorization of a wide edge is free of rank four: its basis has four
elements. -/
theorem natCard_gen_wideEdgeFactorization (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    Nat.card (wideEdgeFactorization n i₁ i₂ i₃ i₄).Gen = 4 := by
  show Nat.card (Fin 2 × Fin 2) = 4
  rw [Nat.card_eq_fintype_card]
  rfl

/-- Value. The basis elements `(0, 0)` and `(1, 1)` are even, of the degrees `0` and `2 n - 4`;
the basis elements `(1, 0)` and `(0, 1)` are odd, of the degrees `n - 1` and `n - 3`: the middle
copies of `R` of the two factors are `R{n - 1}` and `R{n - 3}`. -/
theorem wideEdgeFactorization_parity_deg (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (wideEdgeFactorization n i₁ i₂ i₃ i₄).parity ((0, 0) : Fin 2 × Fin 2) = 0
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).deg ((0, 0) : Fin 2 × Fin 2) = 0
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).parity ((1, 0) : Fin 2 × Fin 2) = 1
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).deg ((1, 0) : Fin 2 × Fin 2) = n - 1
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).parity ((0, 1) : Fin 2 × Fin 2) = 1
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).deg ((0, 1) : Fin 2 × Fin 2) = n - 3
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).parity ((1, 1) : Fin 2 × Fin 2) = 0
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).deg ((1, 1) : Fin 2 × Fin 2) = 2 * n - 4 := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · show (0 : ℤ) + 0 = 0
    norm_num
  · show ((n : ℤ) + 1 - 2) + 0 = n - 1
    ring
  · show (0 : ℤ) + ((n : ℤ) + 1 - 4) = n - 3
    ring
  · show (1 : ZMod 2) + 1 = 0
    decide
  · show ((n : ℤ) + 1 - 2) + ((n : ℤ) + 1 - 4) = 2 * n - 4
    ring

/-! ### The differential -/

/-- Value. The differential on the four basis elements, with the two quotients written as the
polynomials `KhovanovRozansky.wideEdgeU₁` and `KhovanovRozansky.wideEdgeU₂` of the library:
`(0, 0) ↦ s (1, 0) + p (0, 1)`, `(1, 0) ↦ u₁ (0, 0) - p (1, 1)`, `(0, 1) ↦ s (1, 1) + u₂ (0, 0)`
and `(1, 1) ↦ u₁ (0, 1) - u₂ (1, 0)`. -/
theorem wideEdgeFactorization_d_basis (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (wideEdgeFactorization n i₁ i₂ i₃ i₄).d
        ((wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 0) : Fin 2 × Fin 2))
      = (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 0) : Fin 2 × Fin 2)
        + (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 1) : Fin 2 × Fin 2)
    ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).d
        ((wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 0) : Fin 2 × Fin 2))
      = wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)
          • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 0) : Fin 2 × Fin 2)
        - (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 1) : Fin 2 × Fin 2)
    ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).d
        ((wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 1) : Fin 2 × Fin 2))
      = (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 1) : Fin 2 × Fin 2)
        + wideEdgeU₂ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)
          • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 0) : Fin 2 × Fin 2)
    ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).d
        ((wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 1) : Fin 2 × Fin 2))
      = wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)
          • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 1) : Fin 2 × Fin 2)
        - wideEdgeU₂ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)
          • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 0) : Fin 2 × Fin 2) := by
  have hs : HasDegree (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃
      - MvPolynomial.X i₄ : MvPolynomial ι ℚ) 2 :=
    (((HasDegree.X i₁).add (HasDegree.X i₂)).sub (HasDegree.X i₃)).sub (HasDegree.X i₄)
  have hu₁ : HasDegree (wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)) (2 * (n + 1) - 2) :=
    (hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄).congr (by ring)
  have hp : HasDegree (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃
      * MvPolynomial.X i₄ : MvPolynomial ι ℚ) 4 :=
    (((HasDegree.X i₁).mul (HasDegree.X i₂)).sub ((HasDegree.X i₃).mul (HasDegree.X i₄))).congr
      (by ring)
  have hu₂ : HasDegree (wideEdgeU₂ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)) (2 * (n + 1) - 4) :=
    (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄).congr (by ring)
  set K₁ := koszul n (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃
      - MvPolynomial.X i₄ : MvPolynomial ι ℚ) (wideEdgeU₁ n (MvPolynomial.X i₁)
      (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)) 2 hs hu₁ with hK₁
  set K₂ := koszul n (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃
      * MvPolynomial.X i₄ : MvPolynomial ι ℚ) (wideEdgeU₂ n (MvPolynomial.X i₁)
      (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)) 4 hp hu₂ with hK₂
  have hb : ∀ g h : Fin 2, (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((g, h) : Fin 2 × Fin 2)
      = K₁.basis g ⊗ₜ[MvPolynomial ι ℚ] K₂.basis h :=
    fun g h => Module.Basis.tensorProduct_apply K₁.basis K₂.basis g h
  have h0 := fun y => (koszul_tensor_d_tmul n _ _ 2 hs hu₁ K₂ y).1
  have h1 := fun y => (koszul_tensor_d_tmul n _ _ 2 hs hu₁ K₂ y).2
  have k0 := koszul_d_basis_zero n _ _ 4 hp hu₂
  have k1 := koszul_d_basis_one n _ _ 4 hp hu₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb, hb, hb]
    refine (h0 _).trans ?_
    rw [k0, TensorProduct.tmul_smul]
    rfl
  · rw [hb, hb, hb]
    refine (h1 _).trans ?_
    rw [k0, TensorProduct.tmul_smul]
    rfl
  · rw [hb, hb, hb]
    refine (h0 _).trans ?_
    rw [k1, TensorProduct.tmul_smul]
    rfl
  · rw [hb, hb, hb]
    refine (h1 _).trans ?_
    rw [k1, TensorProduct.tmul_smul]
    rfl

/-- Property. The differential is that of the tensor product of `R → R → R`, with first map `s`
and second map `u₁`, and of `R → R → R`, with first map `p` and second map `u₂`, for the
quotients of the source: there is a polynomial `g` in two variables with
`g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹`, and polynomials `u₁`, `u₂` with
`u₁ s = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - g(x₃ + x₄, x₁ x₂)` and `u₂ p = g(x₃ + x₄, x₁ x₂) - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`, such
that `(0, 0) ↦ s (1, 0) + p (0, 1)`, `(1, 0) ↦ u₁ (0, 0) - p (1, 1)`,
`(0, 1) ↦ s (1, 1) + u₂ (0, 0)` and `(1, 1) ↦ u₁ (0, 1) - u₂ (1, 0)`. -/
theorem exists_wideEdgeFactorization_d_basis (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ (g : MvPolynomial (Fin 2) ℚ) (u₁ u₂ : MvPolynomial ι ℚ),
      (∀ x y : MvPolynomial ι ℚ, MvPolynomial.aeval ![x + y, x * y] g = x ^ (n + 1) + y ^ (n + 1))
      ∧ u₁ * (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)
        = MvPolynomial.X i₁ ^ (n + 1) + MvPolynomial.X i₂ ^ (n + 1)
          - MvPolynomial.aeval ![(MvPolynomial.X i₃ + MvPolynomial.X i₄ : MvPolynomial ι ℚ),
            MvPolynomial.X i₁ * MvPolynomial.X i₂] g
      ∧ u₂ * (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄)
        = MvPolynomial.aeval ![(MvPolynomial.X i₃ + MvPolynomial.X i₄ : MvPolynomial ι ℚ),
            MvPolynomial.X i₁ * MvPolynomial.X i₂] g
          - MvPolynomial.X i₃ ^ (n + 1) - MvPolynomial.X i₄ ^ (n + 1)
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).d
          ((wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 0) : Fin 2 × Fin 2))
        = (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄
              : MvPolynomial ι ℚ)
            • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 0) : Fin 2 × Fin 2)
          + (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄
              : MvPolynomial ι ℚ)
            • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 1) : Fin 2 × Fin 2)
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).d
          ((wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 0) : Fin 2 × Fin 2))
        = u₁ • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 0) : Fin 2 × Fin 2)
          - (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄
              : MvPolynomial ι ℚ)
            • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 1) : Fin 2 × Fin 2)
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).d
          ((wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 1) : Fin 2 × Fin 2))
        = (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄
              : MvPolynomial ι ℚ)
            • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 1) : Fin 2 × Fin 2)
          + u₂ • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 0) : Fin 2 × Fin 2)
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).d
          ((wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 1) : Fin 2 × Fin 2))
        = u₁ • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((0, 1) : Fin 2 × Fin 2)
          - u₂ • (wideEdgeFactorization n i₁ i₂ i₃ i₄).basis ((1, 0) : Fin 2 × Fin 2) := by
  have hg : ∀ s₁ s₂ : MvPolynomial ι ℚ,
      MvPolynomial.aeval ![s₁, s₂] (powerSumPoly n (MvPolynomial.X 0) (MvPolynomial.X 1)
        : MvPolynomial (Fin 2) ℚ) = powerSumPoly n s₁ s₂ := by
    intro s₁ s₂
    have e := map_powerSumPoly ((MvPolynomial.aeval ![s₁, s₂] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial ι ℚ) : MvPolynomial (Fin 2) ℚ →+* MvPolynomial ι ℚ)
      n (MvPolynomial.X 0) (MvPolynomial.X 1)
    simpa using e
  obtain ⟨h0, h1, h2, h3⟩ := wideEdgeFactorization_d_basis n i₁ i₂ i₃ i₄
  refine ⟨powerSumPoly n (MvPolynomial.X 0) (MvPolynomial.X 1), _, _, fun x y => ?_, ?_, ?_,
    h0, h1, h2, h3⟩
  · rw [hg, powerSumPoly_add_mul]
  · rw [hg, ← powerSumPoly_add_mul, ← wideEdgeU₁_mul, sub_sub]
  · rw [hg, sub_sub, ← powerSumPoly_add_mul, ← wideEdgeU₂_mul]

/-- Property. `C_t` is a factorization of the potential of the wide edge: the square of its
differential is the multiplication by `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`. -/
theorem wideEdgeFactorization_d_d (n : ℕ) (i₁ i₂ i₃ i₄ : ι)
    (m : (wideEdgeFactorization n i₁ i₂ i₃ i₄).carrier) :
    (wideEdgeFactorization n i₁ i₂ i₃ i₄).d ((wideEdgeFactorization n i₁ i₂ i₃ i₄).d m)
      = (MvPolynomial.X i₁ ^ (n + 1) + MvPolynomial.X i₂ ^ (n + 1) - MvPolynomial.X i₃ ^ (n + 1)
          - MvPolynomial.X i₄ ^ (n + 1) : MvPolynomial ι ℚ) • m :=
  (wideEdgeFactorization n i₁ i₂ i₃ i₄).d_sq m

/-! ### Values for `n = 2` and `n = 1` -/

/-- Value. For `n = 2`, where `g(s, p) = s³ - 3 s p`, the quotients are
`u₁ = (x₁ + x₂)² + (x₁ + x₂) (x₃ + x₄) + (x₃ + x₄)² - 3 x₁ x₂` and `u₂ = -3 (x₃ + x₄)`:
`(1, 0) ↦ u₁ (0, 0) - p (1, 1)` and `(0, 1) ↦ s (1, 1) + u₂ (0, 0)`. -/
theorem wideEdgeFactorization_two_d_basis (i₁ i₂ i₃ i₄ : ι) :
    (wideEdgeFactorization 2 i₁ i₂ i₃ i₄).d
        ((wideEdgeFactorization 2 i₁ i₂ i₃ i₄).basis ((1, 0) : Fin 2 × Fin 2))
      = ((MvPolynomial.X i₁ + MvPolynomial.X i₂) ^ 2
            + (MvPolynomial.X i₁ + MvPolynomial.X i₂) * (MvPolynomial.X i₃ + MvPolynomial.X i₄)
            + (MvPolynomial.X i₃ + MvPolynomial.X i₄) ^ 2
            - 3 * (MvPolynomial.X i₁ * MvPolynomial.X i₂) : MvPolynomial ι ℚ)
          • (wideEdgeFactorization 2 i₁ i₂ i₃ i₄).basis ((0, 0) : Fin 2 × Fin 2)
        - (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • (wideEdgeFactorization 2 i₁ i₂ i₃ i₄).basis ((1, 1) : Fin 2 × Fin 2)
    ∧ (wideEdgeFactorization 2 i₁ i₂ i₃ i₄).d
        ((wideEdgeFactorization 2 i₁ i₂ i₃ i₄).basis ((0, 1) : Fin 2 × Fin 2))
      = (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • (wideEdgeFactorization 2 i₁ i₂ i₃ i₄).basis ((1, 1) : Fin 2 × Fin 2)
        + (-3 * (MvPolynomial.X i₃ + MvPolynomial.X i₄) : MvPolynomial ι ℚ)
          • (wideEdgeFactorization 2 i₁ i₂ i₃ i₄).basis ((0, 0) : Fin 2 × Fin 2) := by
  obtain ⟨-, h1, h2, -⟩ := wideEdgeFactorization_d_basis 2 i₁ i₂ i₃ i₄
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · exact congrArg (fun t : MvPolynomial ι ℚ => t • _ - _) (wideEdgeU₁_two _ _ _ _)
  · exact congrArg (fun t : MvPolynomial ι ℚ => _ + t • _) (wideEdgeU₂_two _ _ _ _)

/-- Value. For `n = 1`, where `g(s, p) = s² - 2 p`, the quotient `u₂` is the constant `-2`:
`(0, 1) ↦ s (1, 1) - 2 (0, 0)`. -/
theorem wideEdgeFactorization_one_d_basis (i₁ i₂ i₃ i₄ : ι) :
    (wideEdgeFactorization 1 i₁ i₂ i₃ i₄).d
        ((wideEdgeFactorization 1 i₁ i₂ i₃ i₄).basis ((0, 1) : Fin 2 × Fin 2))
      = (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • (wideEdgeFactorization 1 i₁ i₂ i₃ i₄).basis ((1, 1) : Fin 2 × Fin 2)
        + (-2 : MvPolynomial ι ℚ)
          • (wideEdgeFactorization 1 i₁ i₂ i₃ i₄).basis ((0, 0) : Fin 2 × Fin 2) := by
  obtain ⟨-, -, h2, -⟩ := wideEdgeFactorization_d_basis 1 i₁ i₂ i₃ i₄
  exact h2.trans (congrArg (fun t : MvPolynomial ι ℚ => _ + t • _) (wideEdgeU₂_one _ _ _ _))

/-! ### The factorization of the resolution of a crossing with a wide edge -/

/-- Property. The factorization `KhovanovRozansky.resolutionOne` of the resolution of a crossing
with a wide edge, in which the two maps of each factor come in the other order and the grading
is shifted down by `1`, is `C_t` up to a shift of the grading: `C_t` is isomorphic, as a graded
factorization, to `C(Γ¹){2 n - 3}`. -/
theorem nonempty_wideEdgeFactorization_iso_resolutionOne (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    Nonempty (wideEdgeFactorization n i₁ i₂ i₃ i₄
      ≅ (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (2 * n - 3)) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  have hs : HasDegree (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃
      - MvPolynomial.X i₄ : MvPolynomial ι ℚ) 2 :=
    (((hx i₁).add (hx i₂)).sub (hx i₃)).sub (hx i₄)
  have hu₁ : HasDegree (wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)) (2 * (n + 1) - 2) :=
    (hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄).congr (by ring)
  have hp : HasDegree (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃
      * MvPolynomial.X i₄ : MvPolynomial ι ℚ) 4 :=
    (((hx i₁).mul (hx i₂)).sub ((hx i₃).mul (hx i₄))).congr (by ring)
  have hu₂ : HasDegree (wideEdgeU₂ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)) (2 * (n + 1) - 4) :=
    (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄).congr (by ring)
  have hw : (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)
        * wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
          (MvPolynomial.X i₃) (MvPolynomial.X i₄)
      + (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄)
        * wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
          (MvPolynomial.X i₄)
      = crossingPotential n i₁ i₂ i₃ i₄ := by
    unfold crossingPotential
    rw [← wideEdge_potential n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)]
    ring
  have h₀ : ∀ i j, HasDegree ((!![MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃
        - MvPolynomial.X i₄,
      wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄);
      MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄,
      -wideEdgeU₁ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) i j)
      ((![0, 2 * ((n : ℤ) + 1) - 2 - 4] : Fin 2 → ℤ) j + (n + 1)
        - (![(n : ℤ) + 1 - 2, (n : ℤ) + 1 - 4] : Fin 2 → ℤ) i) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hs.congr (by simp)
    · exact hu₂.congr (by simp; ring)
    · exact hp.congr (by simp)
    · exact hu₁.neg.congr (by simp; ring)
  have h₁ : ∀ i j, HasDegree ((!![wideEdgeU₁ n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄),
      wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄);
      MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄,
      -(MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)]
        : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) i j)
      ((![(n : ℤ) + 1 - 2, (n : ℤ) + 1 - 4] : Fin 2 → ℤ) j + (n + 1)
        - (![0, 2 * ((n : ℤ) + 1) - 2 - 4] : Fin 2 → ℤ) i) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hu₁.congr (by simp; ring)
    · exact hu₂.congr (by simp; ring)
    · exact hp.congr (by simp; ring)
    · exact hs.neg.congr (by simp; ring)
  have h₁₀ : (!![wideEdgeU₁ n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄),
      wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄);
      MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄,
      -(MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)]
        : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
      * !![MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄,
      wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄);
      MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄,
      -wideEdgeU₁ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)]
      = crossingPotential n i₁ i₂ i₃ i₄ • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) := by
    rw [← hw]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h₀₁ : (!![MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄,
      wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄);
      MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄,
      -wideEdgeU₁ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
      * !![wideEdgeU₁ n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄),
      wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄);
      MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄,
      -(MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)]
      = crossingPotential n i₁ i₂ i₃ i₄ • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) := by
    rw [← hw]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  obtain ⟨e₁⟩ := nonempty_ofMatrix_iso_koszul_tensor_koszul_of_eq n _ _ _ _ 2 4 hs hu₁ hp hu₂ hw
    ![0, 2 * ((n : ℤ) + 1) - 2 - 4] ![(n : ℤ) + 1 - 2, (n : ℤ) + 1 - 4] _ _ h₀ h₁ h₁₀ h₀₁
    rfl rfl rfl rfl
  have h₀' : ∀ i j, HasDegree ((resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
        (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 i j)
      ((fun g => (![0, 4 - 2 * (n : ℤ)] : Fin 2 → ℤ) g + (-1) + (2 * n - 3)) j + (n + 1)
        - (fun g => (![1 - (n : ℤ), 3 - n] : Fin 2 → ℤ) g + (-1) + (2 * n - 3)) i) :=
    fun i j => (hasDegree_resolutionOneMatrices_fst n i₁ i₂ i₃ i₄ i j).congr (by ring)
  have h₁' : ∀ i j, HasDegree ((resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
        (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2 i j)
      ((fun g => (![1 - (n : ℤ), 3 - n] : Fin 2 → ℤ) g + (-1) + (2 * n - 3)) j + (n + 1)
        - (fun g => (![0, 4 - 2 * (n : ℤ)] : Fin 2 → ℤ) g + (-1) + (2 * n - 3)) i) :=
    fun i j => (hasDegree_resolutionOneMatrices_snd n i₁ i₂ i₃ i₄ i j).congr (by ring)
  have h₁₀' : (resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
        (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2
      * (resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
        (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1
      = crossingPotential n i₁ i₂ i₃ i₄ • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) :=
    (resolutionOneMatrices_snd_mul_fst n _ _ _ _).trans (by unfold crossingPotential; ring_nf)
  have h₀₁' : (resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
        (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1
      * (resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
        (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2
      = crossingPotential n i₁ i₂ i₃ i₄ • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) :=
    (resolutionOneMatrices_fst_mul_snd n _ _ _ _).trans (by unfold crossingPotential; ring_nf)
  have h1 : HasDegree (1 : MvPolynomial ι ℚ) 0 := HasDegree.one
  have e₂ : GradedFactorization.ofMatrix (n := n) (w := crossingPotential n i₁ i₂ i₃ i₄)
        ![0, 2 * ((n : ℤ) + 1) - 2 - 4] ![(n : ℤ) + 1 - 2, (n : ℤ) + 1 - 4] _ _ h₀ h₁ h₁₀ h₀₁
      ≅ GradedFactorization.ofMatrix (n := n) (w := crossingPotential n i₁ i₂ i₃ i₄)
        (fun g => (![0, 4 - 2 * (n : ℤ)] : Fin 2 → ℤ) g + (-1) + (2 * n - 3))
        (fun g => (![1 - (n : ℤ), 3 - n] : Fin 2 → ℤ) g + (-1) + (2 * n - 3))
        _ _ h₀' h₁' h₁₀' h₀₁' :=
    GradedFactorization.ofMatrixIso !![0, -1; 1, 0] !![0, 1; -1, 0] !![0, 1; -1, 0]
      !![0, -1; 1, 0]
      (by
        intro i j
        fin_cases i <;> fin_cases j
        · exact HasDegree.zero _
        · exact h1.neg.congr (by simp; ring)
        · exact h1.congr (by simp; ring)
        · exact HasDegree.zero _)
      (by
        intro i j
        fin_cases i <;> fin_cases j
        · exact HasDegree.zero _
        · exact h1.congr (by simp; ring)
        · exact h1.neg.congr (by simp; ring)
        · exact HasDegree.zero _)
      (by
        intro i j
        fin_cases i <;> fin_cases j
        · exact HasDegree.zero _
        · exact h1.congr (by simp; ring)
        · exact h1.neg.congr (by simp; ring)
        · exact HasDegree.zero _)
      (by
        intro i j
        fin_cases i <;> fin_cases j
        · exact HasDegree.zero _
        · exact h1.neg.congr (by simp; ring)
        · exact h1.congr (by simp; ring)
        · exact HasDegree.zero _)
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [resolutionOneMatrices, Matrix.mul_apply, Fin.sum_univ_two]
        ring)
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [resolutionOneMatrices, Matrix.mul_apply, Fin.sum_univ_two])
  have e₃ : GradedFactorization.ofMatrix (n := n) (w := crossingPotential n i₁ i₂ i₃ i₄)
        (fun g => (![0, 4 - 2 * (n : ℤ)] : Fin 2 → ℤ) g + (-1) + (2 * n - 3))
        (fun g => (![1 - (n : ℤ), 3 - n] : Fin 2 → ℤ) g + (-1) + (2 * n - 3))
        _ _ h₀' h₁' h₁₀' h₀₁'
      ≅ (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (2 * n - 3) :=
    GradedFactorization.isoOfBasisEquiv LinearMap.id (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun g => by rcases g with g | g <;> rfl) (fun _ => rfl)
  exact ⟨e₁.symm ≪≫ e₂ ≪≫ e₃⟩

/-! ### The cohomology -/

/-- The number of the pairs of elements of `Fin 2` with a property. -/
theorem natCard_subtype_fin_two_prod_fin_two (P : Fin 2 × Fin 2 → Prop) [DecidablePred P] :
    Nat.card {g // P g} = (if P (0, 0) then 1 else 0) + (if P (1, 1) then 1 else 0)
      + (if P (1, 0) then 1 else 0) + (if P (0, 1) then 1 else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Value. For `n ≥ 2` the cohomology of `C_t` has the four basis elements for a basis: it is of
dimension one in even parity and each of the degrees `0` and `2 n - 4`, and in odd parity and
each of the degrees `n - 1` and `n - 3`; for `n = 2` the two even degrees are equal and the
dimension there is two. -/
theorem finrank_cohomology_wideEdgeFactorization (n : ℕ) (hn : 2 ≤ n) (i₁ i₂ i₃ i₄ : ι)
    (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((wideEdgeFactorization n i₁ i₂ i₃ i₄).cohomology ε j)
      = (if ε = 0 ∧ j = 0 then 1 else 0) + (if ε = 0 ∧ j = 2 * n - 4 then 1 else 0)
        + (if ε = 1 ∧ j = n - 1 then 1 else 0) + (if ε = 1 ∧ j = n - 3 then 1 else 0) := by
  classical
  have hfin : Finite (wideEdgeFactorization n i₁ i₂ i₃ i₄).Gen :=
    inferInstanceAs (Finite (Fin 2 × Fin 2))
  have hall : ∀ g : Fin 2 × Fin 2, g = (0, 0) ∨ g = (1, 0) ∨ g = (0, 1) ∨ g = (1, 1) := by
    decide
  obtain ⟨p00, d00, p10, d10, p01, d01, p11, d11⟩ :=
    wideEdgeFactorization_parity_deg n i₁ i₂ i₃ i₄
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hdeg : ∀ g h : (wideEdgeFactorization n i₁ i₂ i₃ i₄).Gen,
      (wideEdgeFactorization n i₁ i₂ i₃ i₄).parity h
        = (wideEdgeFactorization n i₁ i₂ i₃ i₄).parity g + 1 →
      (wideEdgeFactorization n i₁ i₂ i₃ i₄).deg h
        ≠ (wideEdgeFactorization n i₁ i₂ i₃ i₄).deg g + (n + 1) := by
    intro g h
    rcases hall g with rfl | rfl | rfl | rfl <;> rcases hall h with rfl | rfl | rfl | rfl <;>
      simp only [p00, p10, p01, p11, d00, d10, d01, d11] <;> intro hp <;>
      first | exact absurd hp (by decide) | omega
  have key := GradedFactorization.finrank_cohomology_of_deg_ne
    (wideEdgeFactorization n i₁ i₂ i₃ i₄) hdeg ε j
  have hcard := natCard_subtype_fin_two_prod_fin_two
    (fun g : Fin 2 × Fin 2 => (wideEdgeFactorization n i₁ i₂ i₃ i₄).parity g = ε
      ∧ (wideEdgeFactorization n i₁ i₂ i₃ i₄).deg g = j)
  refine key.trans (hcard.trans ?_)
  simp only [p00, p10, p01, p11, d00, d10, d01, d11]
  congr 1
  · congr 1
    · congr 1 <;>
        exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl
    · exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl
  · exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

/-- Value. For `n = 1` the factorization of a wide edge has no cohomology: the quotient `u₂` is
a nonzero constant, and the identity is homotopic to zero. -/
theorem subsingleton_cohomology_wideEdgeFactorization_one (i₁ i₂ i₃ i₄ : ι) (ε : ZMod 2)
    (j : ℤ) : Subsingleton ((wideEdgeFactorization 1 i₁ i₂ i₃ i₄).cohomology ε j) := by
  obtain ⟨e⟩ := nonempty_wideEdgeFactorization_iso_resolutionOne 1 i₁ i₂ i₃ i₄
  obtain ⟨f⟩ := nonempty_cohomology_linearEquiv_of_iso
    ((toHmfAll ι 1 (crossingPotential 1 i₁ i₂ i₃ i₄)).mapIso e) ε j
  have f' : (wideEdgeFactorization 1 i₁ i₂ i₃ i₄).cohomology ε j
      ≃ₗ[ℚ] ((resolutionOne 1 i₁ i₂ i₃ i₄).gradingShift (2 * ((1 : ℕ) : ℤ) - 3)).cohomology ε j :=
    f
  have hsub := GradedFactorization.subsingleton_cohomology_of_homotopic_id_zero _
    (homotopic_id_zero_resolutionOne_one i₁ i₂ i₃ i₄ (2 * ((1 : ℕ) : ℤ) - 3)) ε j
  exact f'.toEquiv.subsingleton

/-- Non-example. For `n ≥ 2` the factorization of a wide edge is not the factorization `C(Γ⁰)`
of the oriented resolution of a crossing with the same four edges, whatever the shift of the
grading: the odd cohomology of `C_t` in the degree `n - 1` is a line, while the odd cohomology
of `C(Γ⁰){k}` has dimension `0` or `2` in every degree. -/
theorem not_nonempty_wideEdgeFactorization_iso_resolutionZero_gradingShift (n : ℕ) (hn : 2 ≤ n)
    (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    ¬ Nonempty (wideEdgeFactorization n i₁ i₂ i₃ i₄
      ≅ (resolutionZero n i₁ i₂ i₃ i₄).gradingShift k) := by
  classical
  rintro ⟨e⟩
  obtain ⟨f⟩ := nonempty_cohomology_linearEquiv_of_iso
    ((toHmfAll ι n (crossingPotential n i₁ i₂ i₃ i₄)).mapIso e) 1 (n - 1)
  have f' : (wideEdgeFactorization n i₁ i₂ i₃ i₄).cohomology 1 (n - 1)
      ≃ₗ[ℚ] ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift k).cohomology 1 (n - 1) := f
  have h := f'.finrank_eq
  have hfin : Finite ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift k).Gen :=
    inferInstanceAs (Finite (Fin 2 ⊕ Fin 2))
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hdeg : ∀ g h : Fin 2 ⊕ Fin 2,
      Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) h
        = Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g + 1 →
      Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] h + k
        ≠ Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + k + (n + 1) := by
    rintro (g | g) (h | h) hp <;> revert hp <;> fin_cases g <;> fin_cases h <;> simp <;> omega
  have key := GradedFactorization.finrank_cohomology_of_deg_ne
    ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift k) hdeg 1 (n - 1)
  have hcard := natCard_subtype_sum_fin_two
    (fun g => Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g = 1
      ∧ Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + k = n - 1)
  rw [finrank_cohomology_wideEdgeFactorization n hn, key.trans hcard] at h
  have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp [h10, h01] at h
  omega

end KhovanovRozansky
