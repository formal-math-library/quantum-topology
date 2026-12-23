import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana.Chain

open Complex Matrix

noncomputable section

namespace MajoranaChainSanity

theorem pfaffian_fin_two {R : Type*} [CommRing R] (a : R) : pfaffian !![0, a; -a, 0] = a := by
  simp [pfaffian]

theorem pfaffian_fin_four {R : Type*} [CommRing R] (a b c d e f : R) :
    pfaffian !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] = a * f - b * e + c * d := by
  have h1 : (Fin.succAbove (0 : Fin 3) (0 : Fin 2)) = 1 := rfl
  have h2 : (Fin.succAbove (0 : Fin 3) (1 : Fin 2)) = 2 := rfl
  simp [pfaffian, Fin.sum_univ_succ, h1, h2]
  ring

/-- The empty matrix has Pfaffian `1`. -/
theorem pfaffian_fin_zero {R : Type*} [CommRing R] : pfaffian (0 : Matrix (Fin 0) (Fin 0) R) = 1 :=
  rfl

/-- Odd sizes have Pfaffian `0`: every `3 × 3` matrix. -/
theorem pfaffian_fin_three {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    pfaffian A = 0 := by
  simp [pfaffian]

section Fredholm

variable {ι 𝕜 : Type*} [RCLike 𝕜]

private lemma coeff_zero' (K : Matrix ι ι 𝕜) : K.fredholmCoeff 0 = 1 := by
  rw [fredholmCoeff, tsum_eq_single (default : Fin 0 → ι)
    fun b hb => absurd (Subsingleton.elim b _) hb]
  simp

private lemma coeff_zero_matrix {n : ℕ} (hn : n ≠ 0) : (0 : Matrix ι ι 𝕜).fredholmCoeff n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [fredholmCoeff]

private lemma coeff_fin_two_one (K : Matrix (Fin 2) (Fin 2) 𝕜) :
    K.fredholmCoeff 1 = K 0 0 + K 1 1 := by
  rw [fredholmCoeff, tsum_fintype, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp [Fin.sum_univ_two]

/-- The degree-2 Fredholm term of a `2 × 2` matrix is its determinant. -/
theorem fredholmCoeff_two_fin_two (K : Matrix (Fin 2) (Fin 2) 𝕜) :
    K.fredholmCoeff 2 = K 0 0 * K 1 1 - K 0 1 * K 1 0 := by
  rw [fredholmCoeff, tsum_fintype, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  simp only [det_fin_two, submatrix_apply]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma coeff_fin_two_ge (K : Matrix (Fin 2) (Fin 2) 𝕜) (n : ℕ) (hn : 3 ≤ n) :
    K.fredholmCoeff n = 0 := by
  rw [fredholmCoeff, tsum_fintype]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp; omega)
  exact det_zero_of_row_eq hab (by ext c; simp [h])

private lemma sqrtCoeff_zero' (K : Matrix ι ι 𝕜) : K.fredholmSqrtCoeff 0 = 1 := by
  rw [fredholmSqrtCoeff]

/-- The degree-1 term of `√det(1 + K)` is half the degree-1 Fredholm term (`Tr K / 2`). -/
theorem fredholmSqrtCoeff_one (K : Matrix ι ι 𝕜) :
    K.fredholmSqrtCoeff 1 = K.fredholmCoeff 1 / 2 := by
  rw [fredholmSqrtCoeff]; simp

private lemma sqrtCoeff_eq_zero (K : Matrix ι ι 𝕜)
    (h2 : K.fredholmCoeff 2 = K.fredholmCoeff 1 ^ 2 / 4) (h3 : ∀ n, 3 ≤ n → K.fredholmCoeff n = 0)
    (n : ℕ) (hn : 2 ≤ n) : K.fredholmSqrtCoeff n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [fredholmSqrtCoeff]
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl : m = 1 := by omega
      simp [fredholmSqrtCoeff_one, h2]
      ring
    · have hs : ∑ i : Fin m, K.fredholmSqrtCoeff (i + 1) * K.fredholmSqrtCoeff (m - i) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have := i.isLt
          rcases Nat.lt_or_ge (i : ℕ) 1 with hi | hi
          · rw [ih (m - i) (by omega) (by omega), mul_zero]
          · rw [ih (i + 1) (by omega) (by omega), zero_mul]
      rw [hs, h3 (m + 1) (by omega)]
      simp

private lemma tsum_sqrtCoeff (K : Matrix ι ι 𝕜)
    (h2 : K.fredholmCoeff 2 = K.fredholmCoeff 1 ^ 2 / 4) (h3 : ∀ n, 3 ≤ n → K.fredholmCoeff n = 0) :
    ∑' n, K.fredholmSqrtCoeff n = 1 + K.fredholmCoeff 1 / 2 := by
  rw [tsum_eq_sum (s := Finset.range 2)
    fun n hn => sqrtCoeff_eq_zero K h2 h3 n (by simp at hn; omega)]
  simp [Finset.sum_range_succ, fredholmSqrtCoeff_one, sqrtCoeff_zero']

private lemma sqrtSeries_zero : ∑' n, (0 : Matrix ι ι 𝕜).fredholmSqrtCoeff n = 1 := by
  rw [tsum_sqrtCoeff 0 (by simp [coeff_zero_matrix]) fun n hn => coeff_zero_matrix (by omega)]
  simp [coeff_zero_matrix]

private lemma sqrtSeries_smul_one (t : 𝕜) :
    ∑' n, (t • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).fredholmSqrtCoeff n = 1 + t := by
  rw [tsum_sqrtCoeff _ (by rw [fredholmCoeff_two_fin_two, coeff_fin_two_one]; simp; ring)
    (coeff_fin_two_ge _), coeff_fin_two_one]
  simp

/-- A matrix vanishing off the rows `range e` has the Fredholm terms of its restriction to `e`. -/
private lemma fredholmCoeff_eq_submatrix {κ : Type*} [Fintype κ] (K : Matrix ι ι 𝕜) (e : κ → ι)
    (he : Function.Injective e) (hK : ∀ j k, j ∉ Set.range e → K j k = 0) (n : ℕ) :
    K.fredholmCoeff n = (K.submatrix e e).fredholmCoeff n := by
  classical
  unfold fredholmCoeff
  congr 1
  rw [tsum_eq_sum (s := Finset.univ.image fun j : Fin n → κ => e ∘ j), tsum_fintype]
  · have hinj : ∀ a ∈ (Finset.univ : Finset (Fin n → κ)), ∀ b ∈ (Finset.univ : Finset (Fin n → κ)),
        e ∘ a = e ∘ b → a = b := fun a _ b _ h => funext fun i => he (congrFun h i)
    rw [Finset.sum_image (g := fun j : Fin n → κ => e ∘ j) hinj]
    rfl
  · intro b hb
    obtain ⟨i, hi⟩ : ∃ i, b i ∉ Set.range e := by
      by_contra h
      push Not at h
      exact hb (Finset.mem_image.mpr
        ⟨fun i => (h i).choose, Finset.mem_univ _, funext fun i => (h i).choose_spec⟩)
    exact det_eq_zero_of_row_eq_zero i fun c => by simp [hK _ _ hi]

/-- The Fredholm determinant of `K = 0` is `det 1 = 1`. -/
theorem fredholmDet_zero : (0 : Matrix ι ι 𝕜).fredholmDet = 1 := by
  rw [fredholmDet, tsum_eq_single 0 fun n hn => coeff_zero_matrix hn, coeff_zero']

/-- On `2 × 2` matrices the Fredholm determinant is Mathlib's `det (1 + K)`. -/
theorem fredholmDet_fin_two (K : Matrix (Fin 2) (Fin 2) 𝕜) : K.fredholmDet = (1 + K).det := by
  rw [fredholmDet, tsum_eq_sum (s := Finset.range 3)
    fun n hn => coeff_fin_two_ge K n (by simp at hn; omega)]
  simp [Finset.sum_range_succ, coeff_zero', coeff_fin_two_one, fredholmCoeff_two_fin_two,
    det_fin_two]
  ring

end Fredholm

/-- The standard pairing `J = [[0, 1], [-1, 0]]`. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- `Pf(aJ, B) = Pf(aJ) / Pf B = -ab` when `B⁻¹ = bJ` (so `B = -J/b`). -/
theorem fredholmPfaffian_smul_J (a b : ℝ) : fredholmPfaffian (a • J) (b • J) = -(a * b) := by
  have hK : (of fun j k => ∑' l, (a • J) j l * (b • J) l k - (1 : Matrix (Fin 2) (Fin 2) ℝ) j k) =
      (-(a * b) - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tsum_fintype, Fin.sum_univ_two, J]
  rw [fredholmPfaffian, hK, tsum_sqrtCoeff _
    (by rw [fredholmCoeff_two_fin_two, coeff_fin_two_one]; simp; ring) (coeff_fin_two_ge _),
    coeff_fin_two_one]
  simp

/-- `Pf(-J, J) = Pf(-J) / Pf J = -1`: the Fredholm Pfaffian is a signed square root of
`det(1 + K) = 1`, not the principal one. -/
theorem fredholmPfaffian_neg_J : fredholmPfaffian (-J) (-J) = -1 := by
  have h := fredholmPfaffian_smul_J (-1) (-1)
  simp only [neg_smul, one_smul] at h
  rw [h]; norm_num

theorem siteProjector_Ici_apply :
    siteProjector (Set.Ici (0 : ℤ)) 5 5 = (1 : ℝ) ∧
      siteProjector (Set.Ici (0 : ℤ)) (-1) (-1) = (0 : ℝ) := by
  simp [siteProjector]

theorem siteProjector_mul_self (S : Set (Fin 3)) :
    siteProjector (R := ℝ) S * siteProjector S = siteProjector S := by
  classical
  rw [siteProjector, diagonal_mul_diagonal]
  congr 1; funext i; by_cases h : i ∈ S <;> simp [h]

theorem siteProjector_Icc_empty : siteProjector (Set.Icc (3 : ℤ) 1) = (0 : Matrix ℤ ℤ ℝ) := by
  rw [siteProjector, Set.Icc_eq_empty (by norm_num)]; simp

theorem isQuasidiagonal_one (d : ℕ) :
    IsQuasidiagonal d ((d : ℝ) + 1) (1 : Matrix (Fin d → ℤ) (Fin d → ℤ) ℝ) :=
  ⟨by linarith, 1, 0, fun j => by simp, fun j k h => by simp [one_apply_ne h]⟩

theorem not_isQuasidiagonal_of_le : ¬ IsQuasidiagonal 2 1 (1 : Matrix (Fin 2 → ℤ) (Fin 2 → ℤ) ℝ) :=
  fun h => by have := h.1; norm_num at this

theorem not_isQuasidiagonal_const (α : ℝ) :
    ¬ IsQuasidiagonal 1 α (of fun _ _ => (1 : ℝ) : Matrix (Fin 1 → ℤ) (Fin 1 → ℤ) ℝ) := by
  rintro ⟨hα, c, c', -, h⟩
  push_cast at hα
  obtain ⟨N, hN⟩ := exists_nat_gt (max c' 1)
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hne : (fun _ : Fin 1 => (N : ℤ)) ≠ fun _ => 0 := fun e => by
    have := congrFun e 0
    simp only [Nat.cast_eq_zero] at this
    subst this; norm_num at hN1
  have key := h _ _ hne
  have hd : dist (fun _ : Fin 1 => (N : ℤ)) (fun _ => (0 : ℤ)) = N := by
    rw [dist_pi_const, Int.dist_eq]; simp
  simp only [hd, of_apply, norm_one] at key
  have hp : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by linarith) _
  have h1 : (N : ℝ) ^ (-α) ≤ (N : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  rcases le_or_gt c' 0 with hc | hc
  · nlinarith
  · have : c' * (N : ℝ)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith [le_max_left c' 1]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]

/-- `ℓ²(ℕ)` is infinite-dimensional. -/
theorem not_finiteDimensional_lp : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  intro h
  have := (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2)).orthonormal.linearIndependent.finite
  exact not_finite ℕ

/-- Parseval at `1`: for a Hilbert basis `(e_i)` of `ℂ`, `∑ ‖e_i‖² = 1`. -/
theorem hasSum_norm_sq_hilbertBasis_complex {w : Set ℂ} (b : HilbertBasis w ℂ ℂ) :
    HasSum (fun i => ‖b i‖ ^ 2) 1 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr 1)
  simp only [b.repr_apply_apply, LinearIsometryEquiv.norm_map, ENNReal.toReal_ofNat,
    Real.rpow_two, norm_one, one_pow] at h
  simpa only [inner, RCLike.star_def, one_mul, RCLike.norm_conj] using h

/-- The Hilbert–Schmidt sum of `z • 1` on `ℂ`, on any Hilbert basis, is `‖z‖²`. -/
theorem hasSum_norm_sq_smul_id_complex {w : Set ℂ} (b : HilbertBasis w ℂ ℂ) (z : ℂ) :
    HasSum (fun i => ‖(z • ContinuousLinearMap.id ℂ ℂ) (b i)‖ ^ 2) (‖z‖ ^ 2) := by
  have := (hasSum_norm_sq_hilbertBasis_complex b).mul_left (‖z‖ ^ 2)
  simpa only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Complex.norm_mul, mul_pow, mul_one] using this

/-- The identity matrix (unitary; the readers' example, not printed) on `ℓ²(ℕ)` is
quasidiagonal, although its diagonal entries are not Hilbert–Schmidt. -/
theorem isQuasidiagonalOp_id_lp :
    IsQuasidiagonalOp 1 2 (H := fun _ => lp (fun _ : ℕ => ℂ) 2)
      (fun j k => if j = k then ContinuousLinearMap.id ℂ _ else 0) := by
  refine ⟨by norm_num, 1, 0, fun j => ?_, fun j k hjk => ?_⟩
  · simpa only [↓reduceIte] using ContinuousLinearMap.norm_id_le
  · obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (lp (fun _ : ℕ => ℂ) 2)
    refine ⟨w, b, ?_, ?_⟩
    · simp only [hjk, ↓reduceIte, _root_.zero_apply, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, summable_zero]
    · simp only [hjk, ↓reduceIte, _root_.zero_apply, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero, Real.sqrt_zero, zero_mul,
        le_refl]

/-- On `ℓ²(ℕ)`, the matrix with entries `|j - k|^{-2} • 1` (zero on the diagonal) has off-diagonal
entries of operator norm `|j - k|^{-2}` that are not Hilbert–Schmidt: it is not quasidiagonal. -/
theorem not_isQuasidiagonalOp_rpow_smul_id :
    ¬ Matrix.IsQuasidiagonalOp 1 2 (H := fun _ => lp (fun _ : ℕ => ℂ) 2)
      (fun j k => ((dist j k ^ (-2 : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _) := by
  rintro ⟨-, c, c', -, h⟩
  have hne : (0 : Fin 1 → ℤ) ≠ fun _ => 1 := fun e => by
    simpa only [Pi.zero_apply, zero_ne_one] using congrFun e 0
  obtain ⟨w, b, hs, -⟩ := h _ _ hne
  have hd : dist (0 : Fin 1 → ℤ) (fun _ => 1) = 1 := by
    simp only [dist_pi_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Pi.zero_apply,
      nndist_zero_left, nnnorm_one, Finset.sup_singleton, NNReal.coe_one]
  have hinf : Infinite w := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    have := Fintype.ofFinite w
    exact MajoranaChainSanity.not_finiteDimensional_lp
      (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  have hone : (fun i => ‖(((dist (0 : Fin 1 → ℤ) (fun _ => 1) ^ (-2 : ℝ) : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ => ℂ) 2)) (b i)‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext i
    simp only [hd, Real.rpow_neg_ofNat, Int.reduceNeg, _root_.zpow_neg, zpow_ofNat, one_pow,
      inv_one, ofReal_one, one_smul, ContinuousLinearMap.id_apply, b.orthonormal.1 i]
  rw [hone, summable_const_iff] at hs
  exact one_ne_zero hs

/-- Scalar entries, read as multiples of the identity of `ℂ`: the operator-entry predicate is the
scalar case. -/
theorem isQuasidiagonalOp_smul_id_iff {d : ℕ} {α : ℝ} (A : Matrix (Fin d → ℤ) (Fin d → ℤ) ℂ) :
    IsQuasidiagonalOp d α (H := fun _ => ℂ) (fun j k => A j k • ContinuousLinearMap.id ℂ ℂ) ↔
      IsQuasidiagonal d α A := by
  have hn : ∀ z : ℂ, ‖z • ContinuousLinearMap.id ℂ ℂ‖ = ‖z‖ := fun z => by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
  constructor
  · rintro ⟨hα, c, c', hc, hc'⟩
    refine ⟨hα, c, c', fun j => (hn _).symm.trans_le (hc j), fun j k hjk => ?_⟩
    obtain ⟨w, b, -, hb⟩ := hc' j k hjk
    rwa [(MajoranaChainSanity.hasSum_norm_sq_smul_id_complex b _).tsum_eq,
      Real.sqrt_sq (norm_nonneg _)] at hb
  · rintro ⟨hα, c, c', hc, hc'⟩
    refine ⟨hα, c, c', fun j => (hn _).trans_le (hc j), fun j k hjk => ?_⟩
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ ℂ
    refine ⟨w, b, (MajoranaChainSanity.hasSum_norm_sq_smul_id_complex b _).summable, ?_⟩
    rw [(MajoranaChainSanity.hasSum_norm_sq_smul_id_complex b _).tsum_eq,
      Real.sqrt_sq (norm_nonneg _)]
    exact hc' j k hjk

/-- The all-ones matrix on `ℤ`, as multiples of the identity of `ℂ`, is not quasidiagonal for any
`α`: its off-diagonal Hilbert–Schmidt norms do not decay. -/
theorem not_isQuasidiagonalOp_const (α : ℝ) :
    ¬ IsQuasidiagonalOp 1 α (H := fun _ => ℂ) (fun _ _ => ContinuousLinearMap.id ℂ ℂ) := by
  rintro ⟨hα, c, c', -, hc'⟩
  refine MajoranaChainSanity.not_isQuasidiagonal_const α
    ⟨hα, 1, c', fun j => (by simp only [of_apply, norm_one] : _ = (1 : ℝ)).le, fun j k hjk => ?_⟩
  obtain ⟨w, b, -, hb⟩ := hc' j k hjk
  have h1 := MajoranaChainSanity.hasSum_norm_sq_smul_id_complex b 1
  simp only [one_smul, norm_one, one_pow] at h1
  rw [h1.tsum_eq, Real.sqrt_one] at hb
  simpa only [of_apply, norm_one] using hb

/-- Near miss for `α > d`: the identity matrix on `ℓ²(ℕ)` with `α = 1 = d`. -/
theorem not_isQuasidiagonalOp_of_le :
    ¬ IsQuasidiagonalOp 1 1 (H := fun _ => lp (fun _ : ℕ => ℂ) 2)
      (fun j k => if j = k then ContinuousLinearMap.id ℂ _ else 0) :=
  fun h => by have := h.1; norm_num at this

/-- A bounded linear map of the entries keeps a matrix quasidiagonal (scalar case). -/
theorem isQuasidiagonal_map_continuousLinearMap {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F] (f : E →L[ℂ] F) {d : ℕ}
    {α : ℝ} {A : Matrix (Fin d → ℤ) (Fin d → ℤ) E} (hA : IsQuasidiagonal d α A) :
    IsQuasidiagonal d α (A.map f) := by
  obtain ⟨hα, c, c', hc, hc'⟩ := hA
  refine ⟨hα, ‖f‖ * c, ‖f‖ * c', fun j => ?_, fun j k hjk => ?_⟩
  · exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc j) (norm_nonneg f))
  · rw [mul_assoc]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc' j k hjk) (norm_nonneg f))

/-- For finite-dimensional entries the scalar case does not depend on the norm chosen: a linear
equivalence of normed spaces of finite dimension (for instance the identity of `Matrix m m ℂ`
between two of its norms, one of them on a type synonym) keeps and reflects it. The entries carry
norms, not seminorms. -/
theorem isQuasidiagonal_map_linearEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗ[ℂ] F) {d : ℕ} {α : ℝ} {A : Matrix (Fin d → ℤ) (Fin d → ℤ) E} :
    IsQuasidiagonal d α (A.map e) ↔ IsQuasidiagonal d α A := by
  refine ⟨fun h => ?_, fun h => MajoranaChainSanity.isQuasidiagonal_map_continuousLinearMap
    (LinearEquiv.toContinuousLinearEquiv e : E →L[ℂ] F) h⟩
  have h' := MajoranaChainSanity.isQuasidiagonal_map_continuousLinearMap
    (LinearEquiv.toContinuousLinearEquiv e.symm : F →L[ℂ] E) h
  convert h' using 1
  ext j k
  simp only [ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv', map_apply,
    LinearEquiv.symm_apply_apply]

theorem pairingMatrix_J : pairingMatrix J = J := by
  unfold pairingMatrix
  set u : Matrix (Fin 2) (Fin 2) ℂ := I • J.map ((↑) : ℝ → ℂ) with hu
  have hsa : IsSelfAdjoint u := by
    rw [IsSelfAdjoint, star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, J]
  have hsq : u ^ 2 = 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [u, J, mul_apply, Fin.sum_univ_two]
  have h0 : cfc (fun x : ℝ => x ^ 2) u = cfc (1 : ℝ → ℝ) u := by
    rw [cfc_pow_id u 2 hsa, cfc_one ℝ u hsa, hsq]
  have hspec : (spectrum ℝ u).EqOn Real.sign id := by
    intro x hx
    have hx2 : x ^ 2 = 1 := by simpa using (cfc_eq_cfc_iff_eqOn (ha := hsa)).mp h0 hx
    have : (x - 1) * (x + 1) = 0 := by linear_combination hx2
    rcases mul_eq_zero.mp this with h | h
    · obtain rfl : x = 1 := by linarith
      simp
    · obtain rfl : x = -1 := by linarith
      simp [Real.sign_of_neg]
  rw [cfc_congr hspec, cfc_id ℝ u hsa]
  ext i j; fin_cases i <;> fin_cases j <;> simp [u, J]

/-- The degenerate `A = 0`: `sgn 0 = 0`, so the pairing matrix is `0` (not a pairing). -/
theorem pairingMatrix_zero : pairingMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  unfold pairingMatrix
  have h0 : I • (0 : Matrix (Fin 2) (Fin 2) ℝ).map ((↑) : ℝ → ℂ) = 0 := by ext i j; simp
  have hspec : (spectrum ℝ (0 : Matrix (Fin 2) (Fin 2) ℂ)).EqOn Real.sign 0 := by
    intro x hx
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at hx
    subst hx; simp
  rw [h0, cfc_congr hspec, cfc_zero]
  ext i j; simp

theorem spectralProjector_J : spectralProjector J = !![1 / 2, -I / 2; I / 2, 1 / 2] := by
  rw [spectralProjector, pairingMatrix_J]
  ext i j; fin_cases i <;> fin_cases j <;> simp [J] <;> ring

/-- The Pauli matrix `σˣ`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The Pauli matrix `σᶻ`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem majoranaMode_mul_self (x : Fin 2 → ℝ) :
    majoranaMode ![pauliX, pauliZ] x * majoranaMode ![pauliX, pauliZ] x =
      (x 0 ^ 2 + x 1 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [majoranaMode, Fin.sum_univ_two, mul_apply, pauliX, pauliZ] <;> ring

theorem majoranaMode_star {ι A : Type*} [Fintype ι] [Ring A] [StarRing A] [Module ℝ A]
    [StarModule ℝ A] {c : ι → A} (hc : IsMajoranaFamily c) (x : ι → ℝ) :
    star (majoranaMode c x) = majoranaMode c x := by
  simp [majoranaMode, star_sum, star_smul, hc.star_eq]

theorem hasUnpairedMajoranaMode_unit : HasUnpairedMajoranaMode (0 : Matrix Unit Unit ℝ) := by
  rintro ⟨B, hskew, hsq, -⟩
  have h0 : B () () = 0 := by
    have := congrFun₂ hskew () ()
    simp [transpose_apply] at this
    linarith
  have := hsq () ()
  simp [tsum_fintype, h0] at this

theorem not_hasUnpairedMajoranaMode_J : ¬ HasUnpairedMajoranaMode J := by
  refine not_not_intro ⟨J, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [J, tsum_fintype, Fin.sum_univ_two]
  · simp

private lemma V_mem {Λ : Type*} [DecidableEq Λ] {S : Set Λ} {j : Λ} (h : j ∈ S) :
    (1 - 2 • siteProjector S : Matrix Λ Λ ℝ) j j = -1 := by
  norm_num [siteProjector, h]

private lemma V_not_mem {Λ : Type*} [DecidableEq Λ] {S : Set Λ} {j : Λ} (h : j ∉ S) :
    (1 - 2 • siteProjector S : Matrix Λ Λ ℝ) j j = 1 := by
  simp [siteProjector, h]

/-- `M_S(B)` is the Fredholm square-root series of any `K` with `K = -(V B V - B) B` entrywise. -/
private lemma majoranaNumber_of_K {Λ : Type*} [DecidableEq Λ] (S : Set Λ) (B K : Matrix Λ Λ ℝ)
    (hK : ∀ j k, ∑' l, ((1 - 2 • siteProjector S : Matrix Λ Λ ℝ) j j * B j l *
      (1 - 2 • siteProjector S : Matrix Λ Λ ℝ) l l - B j l) * -B l k = K j k) :
    majoranaNumber S B = ∑' n, K.fredholmSqrtCoeff n := by
  simp only [majoranaNumber]
  congr 1; funext n; congr 1
  ext j k; rw [of_apply]; exact hK j k

private lemma majoranaNumber_fin_two (S : Set (Fin 2)) (c ε₀ ε₁ : ℝ)
    (h0 : (1 - 2 • siteProjector S : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = ε₀)
    (h1 : (1 - 2 • siteProjector S : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = ε₁) :
    majoranaNumber S (c • J) = 1 + (ε₀ * ε₁ - 1) * c ^ 2 := by
  rw [majoranaNumber_of_K S _ (((ε₀ * ε₁ - 1) * c ^ 2) • 1), sqrtSeries_smul_one]
  simp only [Fin.forall_fin_two, tsum_fintype, Fin.sum_univ_two, h0, h1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [J] <;> ring

/-- Figure 14(b) in its smallest instance: the cut between the two sites of `J` breaks the pair. -/
theorem majoranaNumber_cut_J : majoranaNumber (Set.Ici (1 : Fin 2)) J = -1 := by
  rw [← one_smul ℝ J, majoranaNumber_fin_two (Set.Ici 1) 1 1 (-1) (V_not_mem (by simp))
    (V_mem (by simp))]
  norm_num

/-- Figure 14(a)/(c) in its smallest instance: a cut outside the pair gives `+1`. -/
theorem majoranaNumber_nocut_J : majoranaNumber (Set.Ici (0 : Fin 2)) J = 1 := by
  rw [← one_smul ℝ J, majoranaNumber_fin_two (Set.Ici 0) 1 (-1) (-1) (V_mem (by simp))
    (V_mem (by simp))]
  norm_num

/-- The dimer pairing `c_{2m} ↔ c_{2m+1}` of the infinite Majorana chain. -/
def dimer : Matrix ℤ ℤ ℝ := fun j k =>
  if j % 2 = 0 ∧ k = j + 1 then 1 else if j % 2 = 1 ∧ k = j - 1 then -1 else 0

/-- The cut `η = 0` of the infinite dimer chain breaks no pair, so `M_0 = +1`. -/
private lemma V_Ici (j : ℤ) : (1 - 2 • siteProjector (Set.Ici (0 : ℤ)) : Matrix ℤ ℤ ℝ) j j =
    if 0 ≤ j then -1 else 1 := by
  split_ifs with h
  · exact V_mem (Set.mem_Ici.mpr h)
  · exact V_not_mem (mt Set.mem_Ici.mp h)

theorem majoranaNumber_dimer : majoranaNumber (Set.Ici (0 : ℤ)) dimer = 1 := by
  rw [majoranaNumber_of_K _ _ 0, sqrtSeries_zero]
  intro j k
  rw [Matrix.zero_apply]
  refine (tsum_congr fun l => ?_).trans tsum_zero
  have h : (1 - 2 • siteProjector (Set.Ici (0 : ℤ)) : Matrix ℤ ℤ ℝ) j j * dimer j l *
      (1 - 2 • siteProjector (Set.Ici (0 : ℤ)) : Matrix ℤ ℤ ℝ) l l - dimer j l = 0 := by
    simp only [V_Ici, dimer]
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [h, zero_mul]

/-- The shifted dimer pairing `c_{2m-1} ↔ c_{2m}` of the infinite Majorana chain. -/
def dimer' : Matrix ℤ ℤ ℝ := fun j k =>
  if j % 2 = 1 ∧ k = j + 1 then 1 else if j % 2 = 0 ∧ k = j - 1 then -1 else 0

/-- Figure 14(b) on the infinite chain: the cut `η = 0` breaks the pair `(-1, 0)` of the shifted
dimer, so `M_0 = -1`; here `K = -2` on the block `{-1, 0}` and `0` elsewhere. -/
theorem majoranaNumber_dimer' : majoranaNumber (Set.Ici (0 : ℤ)) dimer' = -1 := by
  set K : Matrix ℤ ℤ ℝ := of fun j k => if j = k ∧ (j = -1 ∨ j = 0) then -2 else 0 with hKdef
  rw [majoranaNumber_of_K _ _ K]
  · have e_inj : Function.Injective (![-1, 0] : Fin 2 → ℤ) := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all
    have hsupp : ∀ j k, j ∉ Set.range (![-1, 0] : Fin 2 → ℤ) → K j k = 0 := by
      intro j k hj
      have h1 : j ≠ -1 := fun h => hj ⟨0, by simp [h]⟩
      have h0 : j ≠ 0 := fun h => hj ⟨1, by simp [h]⟩
      simp [hKdef, h1, h0]
    have hsub : K.submatrix ![-1, 0] ![-1, 0] = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [hKdef]
    have hc := fredholmCoeff_eq_submatrix K _ e_inj hsupp
    rw [tsum_sqrtCoeff K
      (by rw [hc, hc, hsub, fredholmCoeff_two_fin_two, coeff_fin_two_one]; simp; ring)
      fun n hn => by rw [hc, coeff_fin_two_ge _ n hn], hc, hsub, coeff_fin_two_one]
    simp; norm_num
  · intro j k
    simp only [V_Ici, hKdef, of_apply]
    rcases Int.emod_two_eq_zero_or_one j with hj | hj
    · rw [tsum_eq_single (j - 1)]
      · simp only [dimer', and_true]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · intro l hl
        simp only [dimer']
        split_ifs <;> first | (exfalso; omega) | simp
    · rw [tsum_eq_single (j + 1)]
      · simp only [dimer', and_true]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · intro l hl
        simp only [dimer']
        split_ifs <;> first | (exfalso; omega) | simp

theorem relativeMajoranaNumber_J_neg_J :
    relativeMajoranaNumber (Set.Ici (1 : Fin 2)) J (-J) = 1 := by
  have h2 : majoranaNumber (Set.Ici (1 : Fin 2)) (-J) = -1 := by
    rw [← neg_one_smul ℝ J, majoranaNumber_fin_two (Set.Ici 1) (-1) 1 (-1)
      (V_not_mem (by simp)) (V_mem (by simp))]
    norm_num
  rw [relativeMajoranaNumber, majoranaNumber_cut_J, h2]; norm_num

theorem relativeMajoranaNumber_J_self : relativeMajoranaNumber (Set.Ici (0 : Fin 2)) J J = 1 := by
  rw [relativeMajoranaNumber, majoranaNumber_nocut_J]; norm_num

/-- The two dimerisations of the infinite chain are inequivalent: `M(dimer, dimer') = -1`. -/
theorem relativeMajoranaNumber_dimer_dimer' :
    relativeMajoranaNumber (Set.Ici (0 : ℤ)) dimer dimer' = -1 := by
  rw [relativeMajoranaNumber, majoranaNumber_dimer, majoranaNumber_dimer']; norm_num

/-- A loop around one of the two paired sites: `(-1)^1 M = +1`, no unpaired mode. -/
theorem absoluteMajoranaNumber_J_singleton : absoluteMajoranaNumber {1} J = 1 := by
  have hS : ((({1} : Finset (Fin 2)) : Set (Fin 2))) = Set.Ici 1 := by
    ext x; fin_cases x <;> simp
  rw [absoluteMajoranaNumber, hS, majoranaNumber_cut_J]; norm_num

/-- A loop around no site gives the same absolute Majorana number. -/
theorem absoluteMajoranaNumber_J_empty : absoluteMajoranaNumber ∅ J = 1 := by
  rw [absoluteMajoranaNumber, Finset.coe_empty, ← one_smul ℝ J,
    majoranaNumber_fin_two ∅ 1 1 1 (V_not_mem (by simp)) (V_not_mem (by simp))]
  norm_num

/-- The domain wall between the two dimerisations: `dimer'` on the sites `j > 0`, `dimer` on the
sites `j < 0`, and the site `0` unpaired (its row and column vanish, so `B² ≠ -1` at `0`). -/
def domainWall : Matrix ℤ ℤ ℝ := fun j k =>
  if 0 < j then dimer' j k else if j < 0 then dimer j k else 0

/-- A loop around the unpaired site `0` of the domain wall: `M = (-1)^1 · M_{0}(B) = -1`. The cut
around `{0}` meets no pair, so `K = -(V B V - B) B = 0` although `B² ≠ -1`. -/
theorem absoluteMajoranaNumber_domainWall : absoluteMajoranaNumber {0} domainWall = -1 := by
  have hV : ∀ j : ℤ, (1 - 2 • siteProjector ((({0} : Finset ℤ)) : Set ℤ) : Matrix ℤ ℤ ℝ) j j =
      if j = 0 then -1 else 1 := by
    intro j
    split_ifs with h
    · exact V_mem (by simp [h])
    · exact V_not_mem (by simp [h])
  rw [absoluteMajoranaNumber, majoranaNumber_of_K _ _ 0, sqrtSeries_zero]
  · norm_num
  intro j k
  rw [Matrix.zero_apply]
  refine (tsum_congr fun l => ?_).trans tsum_zero
  have h : (1 - 2 • siteProjector ((({0} : Finset ℤ)) : Set ℤ) : Matrix ℤ ℤ ℝ) j j *
      domainWall j l * (1 - 2 • siteProjector ((({0} : Finset ℤ)) : Set ℤ) : Matrix ℤ ℤ ℝ) l l -
      domainWall j l = 0 := by
    simp only [hV, domainWall, dimer, dimer']
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [h, zero_mul]

/-- The dimer pairing of the infinite chain with the pair `(0, 1)` removed: the sites `0` and `1`
are free (their rows and columns vanish); every other site is paired as in `dimer`. -/
def twoFree : Matrix ℤ ℤ ℝ := fun j k => if j = 0 ∨ j = 1 then 0 else dimer j k

/-- Outside the regime (`HasUnpairedMajoranaMode`): the matrix `twoFree`, with its two free sites
`0` and `1`, has NO unpaired Majorana mode in the sense of the predicate. Pairing the two free
sites with each other gives `dimer`, which is skew-symmetric with square `-1` and differs from
`twoFree` in two entries. The predicate counts free sites over the whole matrix; it does not see
a free site at one place. -/
theorem not_hasUnpairedMajoranaMode_twoFree : ¬ HasUnpairedMajoranaMode twoFree := by
  refine not_not_intro ⟨dimer, ?_, ?_, ?_⟩
  · ext j k
    show dimer k j = -dimer j k
    simp only [dimer]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · intro j k
    rcases Int.emod_two_eq_zero_or_one j with hj | hj
    · rw [tsum_eq_single (j + 1)]
      · simp only [dimer, one_apply, and_true]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · intro l hl
        simp only [dimer]
        split_ifs <;> first | (exfalso; omega) | simp
    · rw [tsum_eq_single (j - 1)]
      · simp only [dimer, one_apply, and_true]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · intro l hl
        simp only [dimer]
        split_ifs <;> first | (exfalso; omega) | simp
  · have hz : ∀ p ∉ ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)),
        dimer p.1 p.2 - twoFree p.1 p.2 = 0 := by
      rintro ⟨j, k⟩ hp
      have h01 : ¬ (j = 0 ∧ k = 1) := by rintro ⟨rfl, rfl⟩; exact hp (by simp)
      have h10 : ¬ (j = 1 ∧ k = 0) := by rintro ⟨rfl, rfl⟩; exact hp (by simp)
      simp only [twoFree, dimer]
      split_ifs <;> first | (exfalso; omega) | norm_num
    exact summable_of_ne_finset_zero hz

theorem twoCurrent_antisymm {Λ : Type*} (P : Matrix Λ Λ ℂ) (j k l : Λ) :
    P.twoCurrent k j l = -P.twoCurrent j k l := by
  simp only [twoCurrent]; ring

theorem twoCurrent_conj {Λ : Type*} (P : Matrix Λ Λ ℂ) (hP : Pᴴ = P) (j k l : Λ) :
    starRingEnd ℂ (P.twoCurrent j k l) = P.twoCurrent j k l := by
  have e : ∀ a b, starRingEnd ℂ (P a b) = P b a := fun a b => by
    rw [← congrFun₂ hP b a, conjTranspose_apply, starRingEnd_apply]
  simp only [twoCurrent, map_mul, map_sub, e, map_ofNat, conj_ofReal, conj_I]
  ring

/-- A cyclic matrix on three sites. -/
def Pcyc : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; I, 0, 0]

theorem twoCurrent_Pcyc : Pcyc.twoCurrent 0 1 2 = -(12 * Real.pi : ℂ) := by
  simp [twoCurrent, Pcyc]
  linear_combination (12 * (Real.pi : ℂ)) * I_sq

theorem realSpaceChernNumber_one : realSpaceChernNumber 1 = 0 := by
  unfold realSpaceChernNumber twoCurrentFlux
  refine (tsum_congr fun x => ?_).trans tsum_zero
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩ := x
  simp only [Set.mem_ofPred_eq] at hj hk hl
  have hjk : j ≠ k := by rintro rfl; omega
  have hjl : j ≠ l := by rintro rfl; omega
  simp [twoCurrent, one_apply_ne hjk, one_apply_ne hjl]

/-- The site `(0, 0)` of sector `A`. -/
def ptA : Fin 2 → ℤ := ![0, 0]

/-- The site `(-1, 0)` of sector `B`. -/
def ptB : Fin 2 → ℤ := ![-1, 0]

/-- The site `(0, -1)` of sector `C`. -/
def ptC : Fin 2 → ℤ := ![0, -1]

/-- The matrix with entries `P_{ab} = P_{bc} = 1`, `P_{ca} = i` on three sites, one per sector. -/
def Ptri : Matrix (Fin 2 → ℤ) (Fin 2 → ℤ) ℂ := fun j k =>
  (if j = ptA ∧ k = ptB then 1 else 0) + (if j = ptB ∧ k = ptC then 1 else 0) +
    (if j = ptC ∧ k = ptA then I else 0)

theorem realSpaceChernNumber_Ptri : realSpaceChernNumber Ptri = -(12 * Real.pi : ℂ) := by
  have hAB : ptA ≠ ptB := fun h => by simpa [ptA, ptB] using congrFun h 0
  have hAC : ptA ≠ ptC := fun h => by simpa [ptA, ptC] using congrFun h 1
  have hBC : ptB ≠ ptC := fun h => by simpa [ptB, ptC] using congrFun h 0
  unfold realSpaceChernNumber twoCurrentFlux
  refine (tsum_eq_single ⟨⟨ptA, ?mA⟩, ⟨ptB, ?mB⟩, ⟨ptC, ?mC⟩⟩ ?hf).trans ?hv
  case mA => simp [ptA]
  case mB => simp [ptB]
  case mC => simp [ptC]
  case hv =>
    simp [twoCurrent, Ptri, hAB, hAC, hBC, hAB.symm, hAC.symm, hBC.symm]
    linear_combination (12 * (Real.pi : ℂ)) * I_sq
  case hf =>
    rintro ⟨⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩ hne
    simp only [Set.mem_ofPred_eq] at hj hk hl
    have hjB : j ≠ ptB := by rintro rfl; simp [ptB] at hj
    have hjC : j ≠ ptC := by rintro rfl; simp [ptC] at hj
    have hkA : k ≠ ptA := by rintro rfl; simp [ptA] at hk
    have hkC : k ≠ ptC := by rintro rfl; simp [ptC] at hk
    have hlA : l ≠ ptA := by rintro rfl; simp [ptA] at hl
    have hlB : l ≠ ptB := by rintro rfl; simp [ptB] at hl
    simp only [twoCurrent, Ptri, hjB, hjC, hkA, hkC, hlA, hlB, false_and, and_false, if_false,
      add_zero, zero_add, mul_zero, sub_zero]
    split_ifs <;> simp_all

/-- `i • 1` (the complexification of the real identity matrix of size two, multiplied by `i`)
is not self-adjoint: its `(0, 0)` entry is `i`, while that of its adjoint is `-i`. An object of
this test file. -/
theorem not_isSelfAdjoint_I_smul_one :
    ¬ IsSelfAdjoint
      (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℝ).map ((↑) : ℝ → ℂ)) := by
  intro h
  have h1 : star (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℝ).map ((↑) : ℝ → ℂ)) 0 0 =
      (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℝ).map ((↑) : ℝ → ℂ)) 0 0 :=
    congrFun (congrFun h 0) 0
  rw [Matrix.star_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq,
    Complex.ofReal_one, smul_eq_mul, mul_one] at h1
  have h2 : (star Complex.I).im = Complex.I.im := congrArg Complex.im h1
  rw [Complex.star_def, Complex.conj_im, Complex.I_im] at h2
  norm_num at h2

/-- The pairing matrix of the identity matrix of size two is zero: `cfc` takes its junk value `0`
at `i • 1`, which is not self-adjoint. -/
theorem pairingMatrix_one :
    Matrix.pairingMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  unfold Matrix.pairingMatrix
  rw [cfc_apply_of_not_predicate _ not_isSelfAdjoint_I_smul_one, smul_zero]
  exact Matrix.map_zero Complex.re Complex.zero_re

/-- At the identity matrix of size two, which is not skew-symmetric, the pairing matrix is `0`
and the spectral projector is `½ · 1`. The statement certifies a declared conventional value: the
identity is outside the source's matrices (real skew-symmetric, nondegenerate), and the two
values are the ones the docstrings of `pairingMatrix` and `spectralProjector` remark for a
matrix that is not skew-symmetric. It is proved at this one matrix only: the remark for every
matrix that is not skew-symmetric, and the remark on skew-symmetric degenerate matrices, are not
proved here. -/
theorem pairingMatrix_one_and_spectralProjector_one :
    Matrix.pairingMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      Matrix.spectralProjector (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨pairingMatrix_one, ?_⟩
  unfold Matrix.spectralProjector
  rw [pairingMatrix_one, Matrix.map_zero _ Complex.ofReal_zero, smul_zero, sub_zero]

theorem isQuasidiagonal_matrix_frobenius_iff_sup {m : Type*} [Fintype m] {d : ℕ} {α : ℝ}
    (A : Matrix (Fin d → ℤ) (Fin d → ℤ) (Matrix m m ℂ)) :
    @IsQuasidiagonal (Matrix m m ℂ) Matrix.frobeniusSeminormedAddCommGroup d α A ↔
      @IsQuasidiagonal (Matrix m m ℂ) Matrix.seminormedAddCommGroup d α A := by
  have hfin : FiniteDimensional ℂ (Matrix m m ℂ) := inferInstance
  exact (@MajoranaChainSanity.isQuasidiagonal_map_linearEquiv (Matrix m m ℂ) (Matrix m m ℂ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace hfin
    Matrix.normedAddCommGroup Matrix.normedSpace hfin (LinearEquiv.refl ℂ (Matrix m m ℂ))
    d α A).symm

end MajoranaChainSanity

end
