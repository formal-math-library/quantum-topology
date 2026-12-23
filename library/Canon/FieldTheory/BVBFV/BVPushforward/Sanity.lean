import Canon.FieldTheory.BVBFV.BVPushforward
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.Expansion
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.FigureEight
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.GaugeFixing
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.Integrands
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.LineIntegral
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.Product
import Canon.FieldTheory.BVBFV.GaussianPushforward.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Asymptotics
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.MasterPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.PolynomialWick
import Canon.Lemmas.FieldTheory.BVBFV.PhaseGluing
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Supplements.BVBFV.BerezinIntegral
import Canon.Lemmas.Supplements.BVBFV.LagrangianChange
import Canon.Published3.Algebra.FormalGaussianIntegral
import Canon.Published3.LinearAlgebra.Pfaffian.Sanity
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Exp
import Canon.Lemmas.FieldTheory.BVBFV.ConjugatePair

namespace BVBFV.BVPushforwardSanity

noncomputable section

open Module Filter
open scoped Topology

/-! ### The Gaussian integral -/

/-- **The stationary phase formula**, exact for quadratic exponents. -/
theorem gaussianIntegral_eq {m : ℕ} (deg : Fin m → ℤ) {q : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ}
    (hs : (q.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r => r.1)).IsSymm)
    (hd : (q.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r => r.1)).det ≠ 0) (hħ : 0 < ħ) :
    gaussianIntegral deg q ħ =
      ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card {r // Even (deg r)} : ℂ) / 2) *
      Complex.exp (Complex.I * Real.pi / 4 *
        ((q.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r => r.1)).signature : ℂ)) *
      ((Real.sqrt |(q.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r => r.1)).det|)⁻¹ : ℝ) *
      ((Complex.I / ħ) ^ (Fintype.card {r // Odd (deg r)} / 2) *
        (Real.sqrt |(q.submatrix (fun r : {r // Odd (deg r)} => r.1)
          (fun r => r.1)).det| : ℝ)) := by
  rw [gaussianIntegral, (tendsto_integral_exp_quadratic hs hd hħ).limUnder_eq]

/-- The signature of the hyperbolic plane is zero. -/
theorem signature_hyperbolic : Matrix.signature !![(0 : ℝ), 1; 1, 0] = 0 := by
  have h : Matrix.charpoly !![(0 : ℝ), 1; 1, 0] =
      (Multiset.map (fun x => Polynomial.X - Polynomial.C x) {1, -1}).prod := by
    rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
    ring
  rw [Matrix.signature, Matrix.posInertia, Matrix.negInertia, h,
    Polynomial.roots_multiset_prod_X_sub_C]
  simp [Multiset.filter_singleton]

/-- One even coordinate. -/
theorem gaussianIntegral_one {a ħ : ℝ} (ha : a ≠ 0) (hħ : 0 < ħ) :
    gaussianIntegral ![0] !![a] ħ = ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
      Complex.exp (Complex.I * Real.pi / 4 * ((SignType.sign a : SignType) : ℤ)) *
      ((Real.sqrt |a|)⁻¹ : ℝ) := by
  have h0 : ∀ r : Fin 1, Even ((![0] : Fin 1 → ℤ) r) := fun r => by fin_cases r; simp
  let : Unique {r : Fin 1 // Even ((![0] : Fin 1 → ℤ) r)} :=
    { default := ⟨0, h0 0⟩, uniq := fun r => Subtype.ext (Subsingleton.elim _ _) }
  have : IsEmpty {r : Fin 1 // Odd ((![0] : Fin 1 → ℤ) r)} :=
    ⟨fun r => Int.not_odd_iff_even.2 (h0 r.1) r.2⟩
  have hd : (!![a]).submatrix (fun r : {r : Fin 1 // Even ((![0] : Fin 1 → ℤ) r)} => r.1)
      (fun r => r.1) = Matrix.diagonal fun _ => a := by
    ext i j
    rw [Subsingleton.elim i j]
    fin_cases j
    simp
  rw [gaussianIntegral_eq _ (by rw [hd]; exact Matrix.isSymm_diagonal _) (by rw [hd]; simpa) hħ, hd,
    Matrix.signature_diagonal]
  simp

/-- A negative coefficient turns the phase round. -/
theorem gaussianIntegral_neg :
    gaussianIntegral ![0] !![-4] 1 =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.exp (-(Complex.I * Real.pi / 4)) / 2 := by
  rw [gaussianIntegral_one (by norm_num) one_pos, sign_neg (show (-4 : ℝ) < 0 by norm_num),
    show |(-4 : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [div_eq_mul_inv]

/-- For `x₀ x₁` on the plane the phase is one. -/
theorem gaussianIntegral_plane {ħ : ℝ} (hħ : 0 < ħ) :
    gaussianIntegral ![0, 0] !![0, 1; 1, 0] ħ = (2 * Real.pi * ħ : ℝ) := by
  have h0 : ∀ r : Fin 2, Even ((![0, 0] : Fin 2 → ℤ) r) := fun r => by fin_cases r <;> simp
  have : IsEmpty {r : Fin 2 // Odd ((![0, 0] : Fin 2 → ℤ) r)} :=
    ⟨fun r => Int.not_odd_iff_even.2 (h0 r.1) r.2⟩
  set σ : {r : Fin 2 // Even ((![0, 0] : Fin 2 → ℤ) r)} ≃ Fin 2 := Equiv.subtypeUnivEquiv h0 with hσ
  have hv : (fun r : {r : Fin 2 // Even ((![0, 0] : Fin 2 → ℤ) r)} => r.1) = σ := rfl
  rw [gaussianIntegral_eq _ ?_ ?_ hħ, hv, Matrix.signature_submatrix_equiv, signature_hyperbolic,
    Matrix.det_submatrix_equiv_self, Fintype.card_congr σ]
  · simp [Matrix.det_fin_two]
  · rw [hv]
    exact Matrix.IsSymm.submatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl) _
  · rw [hv, Matrix.det_submatrix_equiv_self]
    simp [Matrix.det_fin_two]

/-- **The Berezin integral**: over `2 N` odd coordinates the value is `(i/ħ) ^ N` times the absolute
value of the Pfaffian. -/
theorem gaussianIntegral_odd {N : ℕ} {deg : Fin (2 * N) → ℤ} (hdeg : ∀ r, Odd (deg r))
    {q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hq : q.transpose = -q) {ħ : ℝ} (hħ : 0 < ħ) :
    gaussianIntegral deg q ħ = (Complex.I / ħ) ^ N * (|Published3.pfaffian q| : ℝ) := by
  have : IsEmpty {r // Even (deg r)} := ⟨fun r => Int.not_even_iff_odd.2 (hdeg r.1) r.2⟩
  set σ : {r // Odd (deg r)} ≃ Fin (2 * N) := Equiv.subtypeUnivEquiv hdeg
  rw [gaussianIntegral_eq _ (Subsingleton.elim _ _) (by simp) hħ,
    show (fun r : {r // Odd (deg r)} => r.1) = σ from rfl, Matrix.det_submatrix_equiv_self,
    Fintype.card_congr σ, ← Published3.Pfaffian.Sanity.sq hq]
  simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Real.sqrt_sq_eq_abs]

/-- **The Gaussian integral as a function of `ħ`** is its value at one times the root of `ħ` to the
number of even coordinates minus that of odd ones. -/
theorem gaussianIntegral_eq_mul_zpow {m : ℕ} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
    {ħ : ℝ} (hħ : 0 < ħ) (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) (hdet : q.det ≠ 0) :
    gaussianIntegral deg q ħ =
      gaussianIntegral deg q 1 * (√ħ : ℂ) ^ ∑ r, ((deg r).negOnePow : ℤ) := by
  rw [gaussianIntegral_eq_of_det_ne_zero hħ hpar hsymm hdet,
    gaussianIntegral_eq_of_det_ne_zero one_pos hpar hsymm hdet,
    gaussianNormalisation_eq_mul_zpow hħ (even_card_odd_of_det_ne_zero hpar hsymm hdet)]

/-! ### The source's exponent -/

section Crossed

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix with two zero diagonal blocks, up to sign. -/
theorem abs_det_crossed (B C : Matrix ι ι ℝ) : |(fromBlocks 0 B C 0).det| = |B.det| * |C.det| := by
  have h1 : fromBlocks 0 B C 0 * fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0 = fromBlocks B 0 0 C := by
    simp [fromBlocks_multiply]
  have h2 : (fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0).det *
      (fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0).det = 1 := by
    rw [← det_mul, fromBlocks_multiply]
    simp
  have h3 := congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ => |M.det|) h1
  simp only [det_mul, det_fromBlocks_zero₂₁, abs_mul] at h3
  have h4 : |(fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0).det| = 1 := by
    have := congrArg abs h2
    rw [abs_mul, abs_one] at this
    nlinarith [abs_nonneg (fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0).det]
  rw [h4, mul_one] at h3
  exact h3

/-- A symmetric matrix with two zero diagonal blocks has signature zero. -/
theorem signature_crossed (B : Matrix ι ι ℝ) : (fromBlocks 0 B Bᵀ 0).signature = 0 := by
  have hs : (fromBlocks 0 B Bᵀ 0).IsSymm := by
    simp [Matrix.IsSymm, fromBlocks_transpose]
  have h := (isHermitian_iff_isSymm.2 hs).signature_congr
    (fromBlocks (1 : Matrix ι ι ℝ) 0 0 (-1)) (by
    rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_neg, det_one, mul_one, isUnit_iff_ne_zero]
    exact pow_ne_zero _ (by norm_num))
  have h2 : (fromBlocks (1 : Matrix ι ι ℝ) 0 0 (-1))ᵀ * fromBlocks 0 B Bᵀ 0 *
      fromBlocks (1 : Matrix ι ι ℝ) 0 0 (-1) = -fromBlocks 0 B Bᵀ 0 := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]
  rw [h2, Matrix.signature_neg] at h
  omega

variable {n : ℕ} (deg : Fin n → ℤ) (Λ : Matrix (Fin n) (Fin n) ℝ)

/-- The degrees of the coordinates `x₁, …, xₙ, y₁, …, yₙ`, with `yᵢ` opposite to `xᵢ`. -/
def crossedDegree : Fin (n + n) → ℤ := Sum.elim deg (fun i => -deg i) ∘ finSumFinEquiv.symm

/-- The graded symmetric matrix of the exponent `∑ Λ i j xᵢ yⱼ`. -/
def crossedMatrix : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  (fromBlocks 0 Λ (of fun j i => koszulSign ℝ (deg i) (deg j) * Λ i j) 0).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- The coordinates of one parity: those among the `x` and those among the `y`. -/
def crossedParity (p : ℤ → Prop) (hp : ∀ d, p (-d) ↔ p d) :
    {i // p (deg i)} ⊕ {i // p (deg i)} ≃ {r // p (crossedDegree deg r)} :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun i => (hp (deg i)).symm)).trans
    (Equiv.subtypeSum (p := fun s => p (Sum.elim deg (fun i => -deg i) s))).symm).trans
    (finSumFinEquiv.subtypeEquiv fun s => by simp [crossedDegree])

/-- The position of a coordinate of one parity. -/
theorem crossedParity_val (p : ℤ → Prop) (hp : ∀ d, p (-d) ↔ p d)
    (s : {i // p (deg i)} ⊕ {i // p (deg i)}) :
    finSumFinEquiv.symm (crossedParity deg p hp s).1 = s.map (fun i => i.1) fun i => i.1 := by
  rcases s with i | i <;> exact finSumFinEquiv.symm_apply_apply _

/-- The block of one parity is again crossed. -/
theorem crossedMatrix_submatrix (p : ℤ → Prop) (hp : ∀ d, p (-d) ↔ p d) {c : ℝ}
    (hc : ∀ i j, p i → p j → koszulSign ℝ i j = c) :
    ((crossedMatrix deg Λ).submatrix (fun r : {r // p (crossedDegree deg r)} => r.1)
        (fun r => r.1)).submatrix (crossedParity deg p hp) (crossedParity deg p hp) =
      fromBlocks 0 (Λ.submatrix (fun i : {i // p (deg i)} => i.1) fun i => i.1)
        (c • (Λ.submatrix (fun i : {i // p (deg i)} => i.1) fun i => i.1)ᵀ) 0 := by
  ext (i | i) (j | j) <;> simp only [crossedMatrix, submatrix_apply, crossedParity_val] <;>
    simp [hc _ _ j.2 i.2]

/-- **The source's value for `∑ Λ i j xᵢ yⱼ`**: `Ξ` over the Berezinian of `Λ`, with
`Ξ = (2πħ) ^ (½ dim even) (i/ħ) ^ (½ dim odd)`. -/
theorem gaussianIntegral_crossed {ħ : ℝ} (hħ : 0 < ħ)
    (hΛ : (Λ.submatrix (fun i : {i // Even (deg i)} => i.1) fun i => i.1).det ≠ 0) :
    gaussianIntegral (crossedDegree deg) (crossedMatrix deg Λ) ħ =
      ((2 * Real.pi * ħ : ℝ) : ℂ) ^ Fintype.card {i // Even (deg i)} *
        (Complex.I / ħ) ^ Fintype.card {i // Odd (deg i)} *
        (|(Λ.submatrix (fun i : {i // Odd (deg i)} => i.1) fun i => i.1).det| /
          |(Λ.submatrix (fun i : {i // Even (deg i)} => i.1) fun i => i.1).det| : ℝ) := by
  have he := crossedMatrix_submatrix deg Λ Even (fun d => even_neg) (c := 1) fun i j hi _ => by
    rw [koszulSign, Int.negOnePow_even _ (hi.mul_right _)]
    simp
  have ho := crossedMatrix_submatrix deg Λ Odd (fun d => odd_neg) (c := -1) fun i j hi hj => by
    rw [koszulSign, Int.negOnePow_odd _ (hi.mul hj)]
    simp
  rw [one_smul] at he
  set A := (crossedMatrix deg Λ).submatrix (fun r : {r // Even (crossedDegree deg r)} => r.1)
    (fun r : {r // Even (crossedDegree deg r)} => r.1) with hA
  have hse := Matrix.signature_submatrix_equiv (crossedParity deg Even fun d => even_neg) A
  rw [he, signature_crossed] at hse
  have hde := det_submatrix_equiv_self (crossedParity deg Even fun d => even_neg) A
  rw [he] at hde
  have hdo := det_submatrix_equiv_self (crossedParity deg Odd fun d => odd_neg)
    ((crossedMatrix deg Λ).submatrix
    (fun r : {r // Odd (crossedDegree deg r)} => r.1) (fun r => r.1))
  rw [ho] at hdo
  have hsymm : A.IsSymm := by
    have h : (A.submatrix (crossedParity deg Even fun d => even_neg)
        (crossedParity deg Even fun d => even_neg)).IsSymm := by
      rw [he]
      simp [Matrix.IsSymm, fromBlocks_transpose]
    have h2 := h.submatrix (crossedParity deg Even fun d => even_neg).symm
    rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h2
  have habs : |A.det| = |(Λ.submatrix (fun i : {i // Even (deg i)} => i.1) fun i => i.1).det| *
      |(Λ.submatrix (fun i : {i // Even (deg i)} => i.1) fun i => i.1).det| := by
    rw [← hde, abs_det_crossed, det_transpose]
  have hA0 : A.det ≠ 0 := abs_pos.1 (by rw [habs]; exact mul_pos (abs_pos.2 hΛ) (abs_pos.2 hΛ))
  rw [gaussianIntegral_eq _ hsymm hA0 hħ, ← hA, ← hse, habs, ← hdo, abs_det_crossed,
    det_smul, det_transpose, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Real.sqrt_mul_self (abs_nonneg _), Real.sqrt_mul_self (abs_nonneg _),
    ← Fintype.card_congr (crossedParity deg Even fun d => even_neg),
    ← Fintype.card_congr (crossedParity deg Odd fun d => odd_neg), Fintype.card_sum,
    Fintype.card_sum]
  have h2 : ((Fintype.card {i // Even (deg i)} + Fintype.card {i // Even (deg i)} : ℕ) : ℂ) / 2 =
      (Fintype.card {i // Even (deg i)} : ℕ) := by
    push_cast
    ring
  rw [h2, Complex.cpow_natCast, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero, mul_one, div_eq_mul_inv]
  push_cast
  ring

/-- **The source's equation `Ξ = ξ_M / (ξ_M₁ ξ_M₂)`** for the seam of two pieces with Betti numbers
`k₁` and `k₂`, glued to a manifold with Betti numbers `k`.  The coordinates `xᵢ` belong to the `r j`
classes of degree `j` that the seam pairs, and are even where `j` is odd. -/
theorem gaussianIntegral_seam {d : ℕ} {ħ : ℝ} (hħ : 0 < ħ) {ξ : (ℕ → ℕ) → ℂ} (hξ : ∀ β, ξ β =
      ((2 * Real.pi * ħ : ℝ) : ℂ) ^ (∑ j ∈ Finset.range (d + 1),
        (-(1 / 4) + 1 / 2 * (j : ℂ) * (-1) ^ (j + 1)) * (β j : ℂ)) *
      (-Complex.I * ħ) ^ (∑ j ∈ Finset.range (d + 1),
        (1 / 4 + 1 / 2 * (j : ℂ) * (-1) ^ (j + 1)) * (β j : ℂ))) {k₁ k₂ k r : ℕ → ℕ}
    (hk : ∀ j ≤ d, k₁ j + k₂ j = k j + r j + if j = 0 then 0 else r (j - 1)) (hr : r d = 0)
    (he : Fintype.card {i // Even (deg i)} = ∑ j ∈ (Finset.range d).filter Odd, r j)
    (ho : Fintype.card {i // Odd (deg i)} = ∑ j ∈ (Finset.range d).filter Even, r j) :
    gaussianIntegral (crossedDegree deg) (crossedMatrix deg 1) ħ = ξ k / (ξ k₁ * ξ k₂) := by
  have hξ (β) : ξ β = phase d ħ β := hξ β
  rw [hξ, hξ, hξ]
  have hp : ∀ β, phase d ħ β ≠ 0 := fun β => by
    simp [phase, Complex.cpow_eq_zero_iff, Real.pi_ne_zero, hħ.ne']
  have h1 : ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (fun i : {i // Even (deg i)} => i.1)
      fun i => i.1).det = 1 := by rw [submatrix_one _ Subtype.val_injective, det_one]
  rw [eq_div_iff (mul_ne_zero (hp _) (hp _)), ← phase_mul_phase hk hr hħ,
    gaussianIntegral_crossed deg 1 hħ (by rw [h1]; exact one_ne_zero), he, ho, h1,
    submatrix_one _ Subtype.val_injective, det_one]
  simp
  ring

end Crossed

/-! ### Wick's rule -/

section Polynomials

open Published3.Links

variable {F : Type*} [Field F] [Algebra ℂ F] {m : ℕ}

/-- **Formal Gaussian integration of polynomials**: in even coordinates the expectation value of a
polynomial is its formal Gaussian integral for the covariance `iħ q⁻¹`. -/
theorem expectationValue_taylor {S : Type*} [CommRing S] [Algebra S F] (deg : Fin m → ℤ)
    (q : GL (Fin m) S) (p : MvPolynomial (Fin m) F) :
    ∃ f : Polynomial F, (f : PowerSeries F) =
        expectationValue deg q noParameters (taylor deg p) [] ∧
      ∀ ħ : F, f.eval ħ = Published3.formalGaussianIntegral
        ((algebraMap ℂ F Complex.I * ħ) •
          (q⁻¹ : Matrix (Fin m) (Fin m) S).map (algebraMap S F)) p := by
  have := charZero F
  set P : Matrix (Fin m) (Fin m) F := (q⁻¹ : Matrix (Fin m) (Fin m) S).map (algebraMap S F) with hP
  refine ⟨∑ k ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial k
    (((Complex.I / 2) ^ k / (k.factorial : ℂ)) • MvPolynomial.constantCoeff
      ((FormalGaussian.contraction P ^ k) p)), ?_, fun ħ => ?_⟩
  · ext k
    rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, expectationValue, PowerSeries.coeff_mk,
      List.map_nil, iterate_wickContraction_taylor]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, List.map_nil,
      List.prod_nil, one_mul, List.foldr_nil]
    split_ifs with hk
    · rfl
    · rw [← hP, FormalGaussian.contraction_pow_apply_eq_zero P (by omega), map_zero, smul_zero]
  · refine Eq.trans ?_ (FormalGaussian.gaussianAverage_eq_sum _ p.totalDegree.lt_succ_self).symm
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_monomial, contraction_smul_pow, LinearMap.smul_apply,
      MvPolynomial.constantCoeff_smul, Algebra.smul_def]
    simp only [map_div₀, map_pow, map_natCast, map_ofNat, div_pow, mul_pow, smul_eq_mul]
    field_simp

end Polynomials

/-- A monomial in one coordinate with Taylor coefficient one: the product of the entries on
lists of length `k`. -/
def power (k : ℕ) (l : List (noParameters.prod (lineSpace ![0])).Point) : ℂ :=
  if l.length = k then (l.map fun x => ((line x).2 : ℂ)).prod else 0

/-- The quadratic form `a t²` on a line. -/
def single {a : ℝ} (ha : a ≠ 0) : GL (Fin 1) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a] (by simpa)

/-- A contraction of an iterated one, written out. -/
theorem iterate_wickContraction_power (a : ℝ) (n k : ℕ)
    (l : List (noParameters.prod (lineSpace ![0])).Point) :
    (wickContraction ![0] !![a] noParameters)^[k] (power n) l =
      (a⁻¹ : ℂ) ^ k * power n (List.replicate (2 * k) ⟨Sum.inr (0 : Fin 1), (1 : ℝ)⟩ ++ l) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [wickContraction, Fintype.sum_unique, ih, Matrix.inv_subsingleton]
    rw [pow_succ', show 2 * (k + 1) = 2 * k + 2 by ring, List.replicate_add, List.append_assoc]
    simp [mul_assoc]

/-- **The moments of a Gaussian**: the expectation value of `t ^ (2 n) / (2 n)!` is
`(iħ / 2a) ^ n / n!`. -/
theorem expectationValue_power {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    expectationValue ![0] (single ha) noParameters (power (2 * n)) [] =
      PowerSeries.monomial n ((Complex.I / (2 * a)) ^ n / (n.factorial : ℂ)) := by
  ext k
  rw [expectationValue, PowerSeries.coeff_mk, List.map_nil, PowerSeries.coeff_monomial,
    show ((single ha : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = !![a] from rfl,
    iterate_wickContraction_power, List.append_nil, power, List.length_replicate]
  by_cases h : k = n
  · subst h
    rw [if_pos rfl, if_pos rfl]
    simp [line, div_pow, mul_pow]
    ring
  · rw [if_neg (by omega), if_neg h, mul_zero, smul_zero]

/-- **An endless series**: the expectation value of `e ^ t`, all of whose Taylor coefficients are
one, is `exp (iħ / 2a)`. -/
theorem expectationValue_exp {a : ℝ} (ha : a ≠ 0) :
    expectationValue ![0] (single ha) noParameters (fun _ => (1 : ℂ)) [] =
      PowerSeries.rescale (Complex.I / (2 * a)) (PowerSeries.exp ℂ) := by
  have h : ∀ k l, (wickContraction ![0] !![a] noParameters)^[k] (fun _ => (1 : ℂ)) l =
      (a⁻¹ : ℂ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro l
      rw [Function.iterate_succ_apply']
      simp [wickContraction, ih, Matrix.inv_subsingleton, pow_succ']
  ext k
  rw [expectationValue, PowerSeries.coeff_mk, List.map_nil,
    show ((single ha : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = !![a] from rfl, h,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_pow, mul_pow]
  ring

/-- The product of the two odd coordinates. -/
def oddProduct : List (noParameters.prod (lineSpace ![1, -1])).Point → ℂ
  | [x, y] => (((line x).2 * (line y).2 : ℝ) : ℂ) *
        if (line x).1 = 0 ∧ (line y).1 = 1 then 1
        else if (line x).1 = 1 ∧ (line y).1 = 0 then -1 else 0
  | _ => 0

/-- The form `a θ₀ θ₁` of two odd coordinates. -/
def oddForm {a : ℝ} (ha : a ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, a; -a, 0] (by simpa [Matrix.det_fin_two])

/-- The two-point value of odd coordinates: the Berezin average of `θ₀ θ₁` is `-iħ / a`. -/
theorem expectationValue_odd {a : ℝ} (ha : a ≠ 0) :
    expectationValue ![1, -1] (oddForm ha) noParameters oddProduct [] =
      PowerSeries.monomial 1 (-(Complex.I / a)) := by
  have hlong : ∀ (j : ℕ) (l : List (noParameters.prod (lineSpace ![1, -1])).Point),
      2 < l.length →
      (wickContraction ![1, -1] !![0, a; -a, 0] noParameters)^[j] oddProduct l = 0 := by
    intro j
    induction j with
    | zero =>
      rintro (_ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩) h
      all_goals simp at h
      simp [oddProduct]
    | succ j ih =>
      intro l h
      rw [Function.iterate_succ_apply']
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
      rw [ih _ (by simp; omega), smul_zero]
  ext k
  rw [expectationValue, PowerSeries.coeff_mk, List.map_nil, PowerSeries.coeff_monomial,
    show ((oddForm ha : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, a; -a, 0] from rfl]
  obtain _ | _ | k := k
  · simp [oddProduct]
  · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    simp [wickContraction, oddProduct, line, Matrix.inv_def, Matrix.det_fin_two,
      Matrix.adjugate_fin_two, Ring.inverse_eq_inv', Fin.sum_univ_two]
    field_simp
    ring
  · rw [if_neg (by omega), Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ =>
      smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun t' _ => ?_))
    rw [hlong _ _ (by simp), smul_zero]

/-- A function of the parameters alone is its own expectation value. -/
theorem expectationValue_parameters {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
    [Algebra ℂ R] {m : ℕ} (deg : Fin m → ℤ) (q : GL (Fin m) S) (W : GradedSpace.{0})
    (F : List W.Point → R)
    (g : List (W.prod (lineSpace deg)).Point → R)
    (hg : ∀ (x : (lineSpace deg).Point) l, g (⟨Sum.inr x.1, x.2⟩ :: l) = 0)
    (hF : ∀ l, g (l.map fun x => ⟨Sum.inl x.1, x.2⟩) = F l) (l : List W.Point) :
    expectationValue deg q W g l = PowerSeries.C (F l) := by
  have hz : wickContraction deg (q : Matrix (Fin m) (Fin m) S) W g = 0 := funext fun l =>
    Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ =>
      (congrArg _ (hg ⟨r, (1 : ℝ)⟩ _)).trans (smul_zero _)
  have hzero : ∀ i, (wickContraction deg (q : Matrix (Fin m) (Fin m) S) W)^[i]
      (0 : List (W.prod (lineSpace deg)).Point → R) = 0 :=
    fun i => Function.iterate_fixed (funext fun l => by simp [wickContraction]) i
  ext k
  rw [expectationValue, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  obtain _ | k := k
  · simp [hF]
  · rw [Function.iterate_succ_apply, hz, hzero, Pi.zero_apply, smul_zero, if_neg k.succ_ne_zero]

/-- Expectation values commute with a change of coefficients. -/
theorem map_expectationValue {R R' : Type*} [CommRing R] [Algebra ℂ R] [CommRing R']
    [Algebra ℂ R'] (φ : R →ₐ[ℂ] R') {m : ℕ} (deg : Fin m → ℤ) (q : GL (Fin m) ℝ)
    (W : GradedSpace.{0}) (g : List (W.prod (lineSpace deg)).Point → R) (l : List W.Point) :
    PowerSeries.map φ.toRingHom (expectationValue deg q W g l) =
      expectationValue deg q W (φ ∘ g) l := by
  have h : ∀ k l, φ ((wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] g l) =
      (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] (φ ∘ g) l := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro l
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [wickContraction, map_sum, AlgHom.map_smul_of_tower, ih]
  ext k
  rw [PowerSeries.coeff_map, expectationValue, expectationValue, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, ← h]
  exact map_smul φ _ _

/-! ### The fibre integral over a line -/

open OddSymplecticSanity (pair form standard)
open GaussianPushforwardSanity (zeroLine)
open Supplements.BVPushforwardSanity (IsGaugeFixing)
open Supplements.QuadraticFibre (Zero zeroMap parameter exponent weight effective IsWeight
  isBVPushforward_iff_eq)

section Line

variable {K : Type*} [Field K] [Algebra ℂ K] {B : GradedSpace.{0}}

/-- **The fibre integral of `exp (i a x² / 2ħ) ψ(x)`** over the line of `x` is the sum of the
Gaussian moments of `ψ`, in every field of functions of `ħ`. -/
theorem isBVPushforward_lineDensity_iff [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [T2Space K] {a : ℝ} (ha : a ≠ 0) {s : K}
    (hs : s ≠ 0) (ψ : PowerSeries K)
    {Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod B).Point → K} :
    IsBVPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) s
        (lineDensity (weightSeries (algebraMap ℂ K (a * Complex.I) * (s ^ 2)⁻¹) * ψ)) Ψ₀ ↔
      ∀ u l, HasSum (fun k => if l = [] then moment a s ψ k else 0) (Ψ₀ u l) := by
  constructor
  · intro h u
    exact (integral_iff ha hs ψ one_ne_zero (fun _ => rfl)
      (Supplements.QuadraticFibre.berezinian_standard.trans (one_pow 2).symm) (Ψ₀ u)).1
      (h.2.2.2.2.2.2.2.2 u 1 _ _ _ (isFibreFrame_unit u))
  · intro h
    refine ⟨hs, OddSymplecticSanity.isOddSymplectic_pair,
      Supplements.QuadraticFibre.isOddSymplectic_zero,
      Supplements.QuadraticFibre.isLagrangianIn_orthogonal_zeroMap,
      Supplements.QuadraticFibre.isEvenForm_weight a, isHalfDensity_lineDensity _,
      lineDensity_mem _, fun u => ⟨1, _, _, _, isFibreFrame_unit u⟩, fun u m e f v hf => ?_⟩
    obtain ⟨rfl, c, hc, he, hv⟩ := eq_of_isFibreFrame hf
    exact (integral_iff ha hs ψ hc he hv (Ψ₀ u)).2 (h u)

/-- The half-density `√(dx dξ) exp (i/ħ (x² / 2 + x³ / 6))`, for `ħ = s²`. -/
def cubicDensity (s : K) (v : GradedBasis pair) :
    List ((GradedSpace.ofDegrees pair).prod B).Point → K :=
  (|berezinian standard v| ^ (1 / 2 : ℝ)) • exponential (ofCoordinate height
    (PowerSeries.C (algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) *
      (PowerSeries.C 2⁻¹ * PowerSeries.X ^ 2 + PowerSeries.C 6⁻¹ * PowerSeries.X ^ 3)))
    (by simp [ofCoordinate])

/-- The exponential as a product of the weight and the cubic exponential. -/
theorem cubicDensity_eq (s : K) : cubicDensity (B := B) s = lineDensity
    (weightSeries (algebraMap ℂ K ((1 : ℝ) * Complex.I) * (s ^ 2)⁻¹) *
      cubicSeries (algebraMap ℂ K ((1 : ℝ) * Complex.I) * (s ^ 2)⁻¹)) := by
  have := charZero K
  funext v
  rw [cubicDensity, lineDensity, exponential_eq_exp, Complex.ofReal_one, one_mul]
  set κ : K := algebraMap ℂ K Complex.I * (s ^ 2)⁻¹
  refine congrArg _ (exp_ofCoordinate (degree_of_height_ne (B := B)) ?_ ?_)
  · simp [weightSeries, cubicSeries]
  · have hD : ∀ (a : K) (φ : PowerSeries K), PowerSeries.derivative K (PowerSeries.C a * φ) =
        PowerSeries.C a * PowerSeries.derivative K φ := fun a φ => by
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    have h2 : PowerSeries.C (2⁻¹ : K) * 2 = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    have h6 : PowerSeries.C (6⁻¹ : K) * 3 = PowerSeries.C 2⁻¹ := by
      rw [← map_ofNat PowerSeries.C 3, ← map_mul]
      norm_num
    have hκ : PowerSeries.C (κ / 2) = PowerSeries.C κ * PowerSeries.C 2⁻¹ := by
      rw [← map_mul, div_eq_mul_inv]
    rw [Derivation.leibniz, derivative_weightSeries, derivative_cubicSeries, hD, map_add, hD, hD,
      PowerSeries.derivative_pow, PowerSeries.derivative_pow, PowerSeries.derivative_X, hκ,
      smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination (-PowerSeries.C κ * PowerSeries.X * weightSeries κ * cubicSeries κ) * h2 -
      (PowerSeries.C κ * PowerSeries.X ^ 2 * weightSeries κ * cubicSeries κ) * h6

/-- The stationary phase series of the cubic exponent, in `√ħ`. -/
def cubicIntegral : PowerSeries ℂ :=
  PowerSeries.mk fun i => if Odd i then gaussianIntegral ![0] !![1] 1 * (Complex.I ^ (i / 2) *
    ((6 * (i / 2)).factorial / (288 ^ (i / 2) * (3 * (i / 2)).factorial * (2 * (i / 2)).factorial)))
    else 0

/-- **An interacting exponent**: with `ħ` formal, the fibre integral of
`exp (i/ħ (x² / 2 + x³ / 6))` is the Gaussian integral times the sum over `n` of
`(iħ)ⁿ (6n)! / (288ⁿ (3n)! (2n)!)`. -/
theorem isBVPushforward_cubic_iff
    {Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod B).Point → LaurentSeries ℂ} :
    IsBVPushforward form zeroMap zeroLine (fun g h x y => weight 1 g h x y)
        (HahnSeries.single 1 1) (cubicDensity (HahnSeries.single 1 1)) Ψ₀ ↔
      ∀ u l, Ψ₀ u l = if l = [] then (cubicIntegral : LaurentSeries ℂ) else 0 := by
  have hs : (HahnSeries.single 1 1 : LaurentSeries ℂ) ≠ 0 := by simp
  rw [cubicDensity_eq, isBVPushforward_lineDensity_iff one_ne_zero hs]
  have h : HasSum (moment 1 (HahnSeries.single 1 1 : LaurentSeries ℂ) (cubicSeries (algebraMap ℂ
      (LaurentSeries ℂ) ((1 : ℝ) * Complex.I) * (HahnSeries.single 1 1 ^ 2)⁻¹)))
      (cubicIntegral : LaurentSeries ℂ) := by
    refine (Function.Injective.hasSum_iff (g := fun n : ℕ => 3 * n)
      (fun m n h => by simpa using h) fun k hk => ?_).1 ?_
    · exact moment_cubicSeries_of_not_dvd _ _ _ fun ⟨j, hj⟩ => hk ⟨j, hj.symm⟩
    · convert (Function.Injective.hasSum_iff (g := fun n : ℕ => 2 * n + 1)
        (fun m n h => by simpa using h) fun i hi => ?_).2 (hasSum_monomials cubicIntegral) using 1
      · funext n
        rw [Function.comp_apply, moment_cubicSeries hs, Function.comp_apply, cubicIntegral,
          PowerSeries.coeff_mk, if_pos ⟨n, rfl⟩, show (2 * n + 1) / 2 = n by omega,
          HahnSeries.single_pow, one_pow, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
          HahnSeries.single_mul_single, mul_one, zero_add, nsmul_one]
      · rw [cubicIntegral, PowerSeries.coeff_mk, if_neg fun ⟨n, hn⟩ => hi ⟨n, hn.symm⟩, map_zero]
  refine forall₂_congr fun u l => ?_
  split_ifs with hl
  · exact ⟨fun h' => h'.unique h, fun h' => h'.symm ▸ h⟩
  · exact ⟨fun h' => h'.unique hasSum_zero, fun h' => h'.symm ▸ hasSum_zero⟩

/-- Its first terms: the correction of first order is `5 iħ / 24`. -/
theorem coeff_cubicIntegral : PowerSeries.coeff 1 cubicIntegral = gaussianIntegral ![0] !![1] 1 ∧
    PowerSeries.coeff 3 cubicIntegral =
      gaussianIntegral ![0] !![1] 1 * (5 * Complex.I / 24) := by
  constructor
  · rw [cubicIntegral, PowerSeries.coeff_mk, if_pos (by decide)]
    norm_num
  · rw [cubicIntegral, PowerSeries.coeff_mk, if_pos (by decide)]
    congr 1
    norm_num [Nat.factorial]
    ring

/-- **With `ħ` formal the quadratic form is that of the exponent**: for another one the series of
moments does not converge, and there is no fibre integral. -/
theorem not_isBVPushforward_of_ne {a a' : ℝ} (hne : a ≠ a') (ha' : a' ≠ 0) {B : GradedSpace.{0}}
    (Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod B).Point → LaurentSeries ℂ) :
    ¬ IsBVPushforward form zeroMap zeroLine (fun g h x y => weight a' g h x y)
      (HahnSeries.single 1 1) (lineDensity (weightSeries
        (algebraMap ℂ (LaurentSeries ℂ) (a * Complex.I) * (HahnSeries.single 1 1 ^ 2)⁻¹))) Ψ₀ := by
  have hs : (HahnSeries.single 1 1 : LaurentSeries ℂ) ≠ 0 := by simp
  rw [weightSeries_split a a', isBVPushforward_lineDensity_iff ha' hs]
  intro h
  obtain ⟨k, hk⟩ := (eventually_coeff_eq_zero (h (fun _ => finBasis ℝ _) []).summable 1).exists
  rw [if_pos rfl, moment_weightSeries hs, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single_same] at hk
  refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.2 (mul_ne_zero
    (Nat.cast_ne_zero.2 k.centralBinom_ne_zero) (pow_ne_zero _ (div_ne_zero (neg_ne_zero.2
      (div_ne_zero (sub_ne_zero.2 hne) ha')) four_ne_zero)))) hk
  rw [gaussianIntegral_one ha' one_pos]
  have h1 : ((2 * Real.pi * 1 : ℝ) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl h1)) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 (abs_pos.2 ha'))))

/-- **For a number `ħ` the value does not depend on the quadratic form** with which it is computed,
as long as the series of moments converges. -/
theorem isBVPushforward_gaussian_iff {a a' : ℝ} (h : |a - a'| < |a'|) {s : ℂ} (hs : s ≠ 0)
    {B : GradedSpace.{0}}
    {Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod B).Point → ℂ} :
    IsBVPushforward form zeroMap zeroLine (fun g h x y => weight a' g h x y) s
        (lineDensity (weightSeries (algebraMap ℂ ℂ (a * Complex.I) * (s ^ 2)⁻¹))) Ψ₀ ↔
      ∀ u l, Ψ₀ u l = if l = [] then gaussianIntegral ![0] !![a] 1 * s else 0 := by
  have ha' : a' ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt h)
  have h1 : |(a - a') / a'| < 1 := by rwa [abs_div, div_lt_one (abs_pos.2 ha')]
  have h2 : 1 + (a - a') / a' = a / a' := by
    field_simp
    ring
  have h3 : 0 < a / a' := by linarith [neg_lt_of_abs_lt h1]
  have h4 : gaussianIntegral ![0] !![a] 1 =
      gaussianIntegral ![0] !![a'] 1 * ((√(a / a'))⁻¹ : ℝ) := by
    have := gaussianIntegral_scale ha' (Real.sqrt_pos.2 h3).ne'
    rw [Real.sq_sqrt h3.le, mul_div_cancel₀ _ ha', abs_of_nonneg (Real.sqrt_nonneg _)] at this
    rw [this, mul_comm]
  have h5 : HasSum (moment a' s (weightSeries
      (algebraMap ℂ ℂ ((a - a' : ℝ) * Complex.I) * (s ^ 2)⁻¹)))
      (gaussianIntegral ![0] !![a] 1 * s) := by
    have h6 := hasSum_centralBinom h1
    rw [h2] at h6
    rw [h4]
    exact (((Complex.hasSum_ofReal.2 h6).mul_left _).mul_right s).congr_fun
      fun k => moment_weightSeries hs _ k
  rw [weightSeries_split a a', isBVPushforward_lineDensity_iff ha' hs]
  refine forall₂_congr fun u l => ?_
  split_ifs with hl
  · exact ⟨fun h' => h'.unique h5, fun h' => h'.symm ▸ h5⟩
  · exact ⟨fun h' => h'.unique hasSum_zero, fun h' => h'.symm ▸ hasSum_zero⟩

end Line

/-! ### What has no fibre integral -/

section Negative

variable {K : Type*} [Field K] [Algebra ℂ K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
  [T2Space K] {B : GradedSpace.{0}}
  {Ψ : GradedBasis pair → List ((GradedSpace.ofDegrees pair).prod B).Point → K}
  {Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod B).Point → K}

/-- The integrand has to be a half-density: a function which is the same at every basis has no fibre
integral, unless its constant term vanishes. -/
theorem not_isBVPushforward_constant (a : ℝ) (s : K) {φ : PowerSeries K}
    (hφ : PowerSeries.constantCoeff φ ≠ 0) :
    ¬ IsBVPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) s
      (fun _ => ofCoordinate height φ) Ψ₀ := fun h =>
  OddSymplecticSanity.not_isHalfDensity_one fun v w => by
    have h1 := congrFun (h.2.2.2.2.2.1 v w) []
    simp only [Pi.smul_apply, ofCoordinate, List.map_nil, List.prod_nil, List.length_nil,
      Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      Algebra.smul_def, map_one] at h1
    have h2 := mul_right_cancel₀ hφ ((one_mul _).trans h1)
    rw [smul_eq_mul, mul_one]
    exact (algebraMap ℝ K).injective ((map_one _).trans h2)

/-- The quadratic form has to be even: with the odd pairing added there is no fibre integral. -/
theorem not_isBVPushforward_odd (a : ℝ) (s : K) :
    ¬ IsBVPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y + form g h x y) s
      Ψ Ψ₀ := fun h => by
  obtain ⟨q, hq, hq'⟩ := h.2.2.2.2.1
  have h1 := (hq' 0 (-1) (fun _ => 1) fun _ => 1).2 (by rw [← hq]; simp [weight, form])
  exact absurd h1 (by decide)

/-- A degenerate exponent has no fibre integral. -/
theorem not_isBVPushforward_degenerate (s : K) :
    ¬ IsBVPushforward form zeroMap zeroLine (fun _ _ _ _ => 0) s Ψ Ψ₀ := fun h => by
  obtain ⟨q, hq, -⟩ := h.2.2.2.2.2.2.2.2 _ 1 _ _ _ (isFibreFrame_unit fun _ => finBasis ℝ _)
  exact q.det_ne_zero ((Matrix.det_fin_one _).trans (hq 0 0))

/-- For `ħ = 0` nothing is integrated. -/
theorem not_isBVPushforward_zero {Q : ∀ g h, pair g → pair h → ℝ} :
    ¬ IsBVPushforward form zeroMap zeroLine Q 0 Ψ Ψ₀ := fun h => h.1 rfl

end Negative

open Classical in
/-- **The integrand has to be a formal function across the Lagrangian, too**: this one is zero on
the line of degree zero, but not linear in the vectors of degree minus one. -/
theorem not_isBVPushforward_across {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)]
    [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}} {Φ : ∀ g, V₀ g →ₗ[ℝ] ConjugatePair.pair 0 g}
    {L : ∀ g, Submodule ℝ (ConjugatePair.pair 0 g)}
    {Q : ∀ g h, ConjugatePair.pair 0 g → ConjugatePair.pair 0 h → ℝ} {s : ℂ}
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ} :
    ¬ IsBVPushforward (ConjugatePair.form 0) Φ L Q s (fun e => ConjugatePair.weight 0 e •
      fun l => if ∃ (x : ConjugatePair.pair 0 (-1)) (k : _), l = leftPoint B x :: k then (1 : ℂ)
        else 0) Ψ₀ := fun h => by
  have h1 := ((h.2.2.2.2.2.2.1 (ConjugatePair.standard 0)).2.1 [] [] (Sum.inl ⟨-1⟩) 0
    (0 : ConjugatePair.pair 0 (-1))).trans (zero_smul ℝ _)
  refine one_ne_zero (Eq.trans (Eq.symm ?_) h1)
  show ConjugatePair.weight 0 (ConjugatePair.standard 0) • (ite _ (1 : ℂ) 0) = 1
  rw [ConjugatePair.weight_standard, one_smul]
  exact if_pos ⟨(0 : ℝ) • (0 : ConjugatePair.pair 0 (-1)), [], rfl⟩

/-- The space on which the fibre integral lives is a subspace. -/
theorem injective_of_isBVPushforward {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
    {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
    {Q : ∀ g h, V g → V h → ℝ} {s : ℂ}
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}
    (h : IsBVPushforward b Φ L Q s Ψ Ψ₀) (g : ℤ) : Function.Injective (Φ g) :=
  (injective_iff_map_eq_zero _).2 fun x hx => h.2.2.1.2.2.2.2 g x fun k w => by simp [hx]

/-! ### Existence and uniqueness -/

section Number

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}

/-- **Frames exist**: every basis of `V₀` and some basis of `L` are part of a basis of `V` with dual
vectors orthogonal to `V₀`. -/
theorem exists_isFibreFrame (hL : IsGaugeFixing b b₀ Φ L) (u : GradedBasis V₀) :
    ∃ (m : ℕ) (e f : Fin m → Σ g, V g) (v : GradedBasis V), IsFibreFrame b Φ L u e f v := by
  simpa only [isFibreFrame_iff_isAdapted] using
    hL.total.exists_adapted_basis hL.base hL.form hL.lagrangian u

/-- **There is at most one fibre integral**, in every field of functions of `ħ`. -/
theorem eq_of_isBVPushforward {K : Type*} [Field K] [Algebra ℂ K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T2Space K] {Q : ∀ g h, V g → V h → ℝ} {s : K}
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K}
    {Ψ₀ Ψ₁ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → K}
    (h : IsBVPushforward b Φ L Q s Ψ Ψ₀) (h' : IsBVPushforward b Φ L Q s Ψ Ψ₁) : Ψ₀ = Ψ₁ :=
  h.unique h'

/-- **The fibre integral of a half-density `T exp S`** over a Lagrangian on which `S` is
nondegenerate exists, is unique and is a half-density. -/
theorem existsUnique_isBVPushforward (hL : IsGaugeFixing b b₀ Φ L) (hħ : 0 < ħ)
    {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hS : IsWeight L Q ħ S) (h0 : S [] = 0)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    ∃ Ψ₀, IsHalfDensity Ψ₀ ∧ ∀ Ψ, IsBVPushforward b Φ L (fun g h x y => Q g h x y) (√ħ : ℂ)
      (fun v => T v • exponential S h0) Ψ ↔ Ψ = Ψ₀ := by
  obtain ⟨Ψ₀, hΨ₀, h⟩ := Supplements.QuadraticFibre.existsUnique_isFixedFrameIntegral hL.total
    hL.base hL.form hL.lagrangian hħ.ne' hS hT
  simp only [exponential_eq_exp]
  exact ⟨Ψ₀, hΨ₀, fun Ψ => isBVPushforward_iff_eq hħ ((h Ψ₀).2 rfl)⟩

/-- **The fibre integral is a chain map**: for a polynomial `P` the integral of the Laplacian of
`T exp S P` is the Laplacian of the integral of `T exp S P`. -/
theorem exists_isBVPushforward_laplacian (hL : IsGaugeFixing b b₀ Φ L) (hħ : 0 < ħ)
    {S P : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hS : IsWeight L Q ħ S)
    (h0 : S [] = 0) (hP : P ∈ formalFunctions _ ℂ) {n : ℕ} (hn : ∀ l, n < l.length → P l = 0)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    ∃ Ψ₀, ∀ Ψ,
      (IsBVPushforward b Φ L (fun g h x y => Q g h x y) (√ħ : ℂ)
        (fun v => T v • mul (exponential S h0) P) Ψ ↔ Ψ = Ψ₀) ∧
      (IsBVPushforward b Φ L (fun g h x y => Q g h x y) (√ħ : ℂ)
        (fun v => laplacian b (T v • mul (exponential S h0) P)) Ψ ↔
          Ψ = fun u => laplacian b₀ (Ψ₀ u)) := by
  obtain ⟨Ψ₀, h⟩ := Supplements.QuadraticFibre.exists_isFixedFrameIntegral_laplacian hL.total
    hL.base hL.form hL.lagrangian hħ.ne' hS hP hn hT
  simp only [exponential_eq_exp]
  exact ⟨Ψ₀, fun Ψ => ⟨isBVPushforward_iff_eq hħ ((h Ψ₀).1.2 rfl),
    isBVPushforward_iff_eq hħ ((h _).2.2 rfl)⟩⟩

end Number

/-- The exponent has no constant term. -/
theorem exponent_nil (a c ħ : ℝ) : exponent a c ħ [] = 0 := rfl

/-- Nor has the effective one. -/
theorem effective_nil (a c ħ : ℝ) : effective a c ħ [] = 0 := rfl

/-- The half-density `√(dx dξ) exp (i/ħ (a x² / 2 + c x y))`. -/
def density (a c ħ : ℝ) (v : GradedBasis pair) :
    List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ :=
  ((|berezinian standard v| ^ (1 / 2 : ℝ) : ℝ) : ℂ) • exponential _ (exponent_nil a c ħ)

/-- The same in other words. -/
theorem density_eq (a c ħ : ℝ) : density a c ħ = Supplements.QuadraticFibre.density a c ħ :=
  funext fun _ => congrArg _ (exponential_eq_exp _)

/-- The Gaussian integral times the exponential of the effective exponent. -/
def integrated (a c ħ : ℝ) (_ : GradedBasis Zero) :
    List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ :=
  gaussianIntegral ![0] !![a] ħ • exponential _ (effective_nil a c ħ)

/-- The value of the Gaussian integral in this example. -/
theorem integrated_eq {a c ħ : ℝ} (ha : a ≠ 0) (hħ : 0 < ħ) :
    integrated a c ħ = Supplements.QuadraticFibre.integrated a c ħ := by
  funext u
  rw [integrated, Supplements.QuadraticFibre.integrated, gaussianIntegral_one ha hħ,
    GaussianPushforwardSanity.gaussianNormalisation_one]
  exact congrArg _ (exponential_eq_exp _)

/-- **Completing the square is the fibre integral**: that of `exp (i/ħ (a x² / 2 + c x y))` over the
line of `x` is the Gaussian integral times `exp (-i c² y² / 2aħ)`. -/
theorem isBVPushforward_density_iff {a c ħ : ℝ} (ha : a ≠ 0) (hħ : 0 < ħ)
    {Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ} :
    IsBVPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) (√ħ : ℂ)
      (density a c ħ) Ψ₀ ↔ Ψ₀ = integrated a c ħ := by
  rw [density_eq, integrated_eq ha hħ]
  exact isBVPushforward_iff_eq hħ
    (Supplements.QuadraticFibre.isFixedFrameIntegral_density ha hħ.ne')

/-- **The fibre integral over nothing is the identity.** -/
theorem isBVPushforward_id {Q : ∀ g h, pair g → pair h → ℝ} (hQ : IsEvenForm Q) {ħ : ℝ} (hħ : 0 < ħ)
    {Ψ : GradedBasis pair → List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ}
    (hdens : IsHalfDensity Ψ) (hΨ : ∀ v, Ψ v ∈ formalFunctions _ ℂ) :
    IsBVPushforward form (fun _ => LinearMap.id) (fun _ => ⊥) Q (√ħ : ℂ) Ψ Ψ :=
  (Supplements.QuadraticFibre.isFixedFrameIntegral_id hQ ħ hdens hΨ).isBVPushforward hħ

end

end BVBFV.BVPushforwardSanity

namespace Supplements.BVPushforwardSanity

noncomputable section

open BVBFV BVBFV.BVPushforwardSanity Filter
open OddSymplecticSanity (form pair)
open GaussianPushforwardSanity (zeroLine)
open FurtherNotions.OddSymplectic (prodForm)
open FurtherNotions.WickParts (source source_mul_parameters iterate_contraction_source_mul)
open QuadraticFibre (Zero zeroMap weight IsWeight isBVPushforward_iff_eq)
open scoped Topology

/-! ### The weight of Dimofte and Garoufalidis -/

/-- **The weight `exp (-H(x, x) / 2)`**, with the entries of `H` in any field over the complex
numbers, is that of `q = i H` for `ħ = 1`: the coefficients of the expectation value of a polynomial
add up to its formal Gaussian integral, which contracts with `H⁻¹`. -/
theorem expectationValue_weight {F : Type*} [Field F] [Algebra ℂ F] {m : ℕ} (deg : Fin m → ℤ)
    {q H : GL (Fin m) F} (hq : (q : Matrix (Fin m) (Fin m) F) =
      algebraMap ℂ F Complex.I • (H : Matrix (Fin m) (Fin m) F))
    (p : MvPolynomial (Fin m) F) :
    ∃ f : Polynomial F, (f : PowerSeries F) =
        expectationValue deg q noParameters (taylor deg p) [] ∧
      f.eval 1 = Published3.formalGaussianIntegral (H⁻¹ : Matrix (Fin m) (Fin m) F) p := by
  obtain ⟨f, hf, h⟩ := expectationValue_taylor deg q p
  refine ⟨f, hf, (h 1).trans (congrArg (Published3.formalGaussianIntegral · p) ?_)⟩
  have hI : algebraMap ℂ F Complex.I ≠ 0 := (map_ne_zero _).2 Complex.I_ne_zero
  have hinv : (algebraMap ℂ F Complex.I • (H : Matrix (Fin m) (Fin m) F))⁻¹ =
      (algebraMap ℂ F Complex.I)⁻¹ • (H : Matrix (Fin m) (Fin m) F)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hI, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 H.isUnit)]
  rw [hq, mul_one, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id, hinv, smul_smul,
    mul_inv_cancel₀ hI, one_smul]

/-- **The perturbative series of an ideal triangulation** is made of expectation values for the
complex matrix `H = -B⁻¹ A + diag (1 / (1 - z))`. -/
theorem coeff_perturbativeSeries {m : ℕ} (deg : Fin m → ℤ) (D : NeumannZagierDatum (Fin m))
    {q H : GL (Fin m) ℂ} (hH : (H : Matrix (Fin m) (Fin m) ℂ) =
      -D.quadraticMatrix + Matrix.diagonal fun j => 1 / (1 - D.z j))
    (hq : (q : Matrix (Fin m) (Fin m) ℂ) = Complex.I • (H : Matrix (Fin m) (Fin m) ℂ)) (k : ℕ) :
    ∃ f : Polynomial ℂ, (f : PowerSeries ℂ) = expectationValue deg q noParameters
        (taylor deg (PowerSeries.coeff (2 * k) ((PowerSeries.exp ℚ).subst D.exponentSeries))) [] ∧
      f.eval 1 = PowerSeries.coeff k D.perturbativeSeries := by
  obtain ⟨f, hf, h⟩ := expectationValue_weight deg hq
    (PowerSeries.coeff (2 * k) ((PowerSeries.exp ℚ).subst D.exponentSeries))
  refine ⟨f, hf, h.trans ?_⟩
  rw [NeumannZagierDatum.perturbativeSeries, PowerSeries.coeff_mk, NeumannZagierDatum.propagator,
    ← hH]
  rfl

/-- **The sum over the graphs with two loops**: the two-loop term of the weight `exp (-H(x, x) / 2)`
with vertices `Γ k` of valence `k` contracts them with `P = H⁻¹`. -/
theorem expectationValue_twoLoopIntegrand {F : Type*} [Field F] [Algebra ℂ F] {m : ℕ}
    (deg : Fin m → ℤ) {q H : GL (Fin m) F} (hq : (q : Matrix (Fin m) (Fin m) F) =
      algebraMap ℂ F Complex.I • (H : Matrix (Fin m) (Fin m) F)) {P : Matrix (Fin m) (Fin m) F}
    (hP : P * H = 1) (hsymm : P.IsSymm) (Γ : ℕ → Fin m → F) (c : F) :
    ∃ f : Polynomial F, (f : PowerSeries F) = expectationValue deg q noParameters
        (taylor deg (FigureEight.twoLoopIntegrand Γ c)) [] ∧
      f.eval 1 = ∑ i, ∑ j, (Γ 1 i * P i j * Γ 1 j / 2 + Γ 1 i * P i j * Γ 3 j * P j j / 2 +
          P i i * Γ 3 i * P i j * Γ 3 j * P j j / 8 + Γ 3 i * P i j ^ 3 * Γ 3 j / 12) +
        ∑ i, (Γ 2 i * P i i / 2 + Γ 4 i * P i i ^ 2 / 8) + c := by
  have := charZero F
  obtain ⟨f, hf, h⟩ := expectationValue_weight deg hq (FigureEight.twoLoopIntegrand Γ c)
  rw [Matrix.inv_eq_left_inv hP] at h
  exact ⟨f, hf, h.trans (FigureEight.formalGaussianIntegral_twoLoopIntegrand hsymm Γ c)⟩

open FigureEight in
/-- **The two-loop invariant of the figure-eight knot**, `11 i / (72 √3)`, is an expectation value
for a complex matrix. -/
theorem expectationValue_figureEight : ∃ (q : GL (Fin 2) ℂ) (f : Polynomial ℂ),
    (q : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • !![shape - 1, -1; -1, shape - 1] ∧
    (f : PowerSeries ℂ) = expectationValue 0 q noParameters
      (taylor 0 (twoLoopIntegrand vertex (1 / 8 - shape / 6))) [] ∧
    f.eval 1 = 11 * Complex.I / (72 * √3) := by
  have hdet : !![shape - 1, -1; -1, shape - 1].det ≠ 0 := fun h => by
    rw [Matrix.det_fin_two_of] at h
    have := congrArg Complex.re (show shape + 1 = 0 by linear_combination shape_sq - h)
    norm_num [shape] at this
  set H : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  set q : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Complex.I • (H : Matrix (Fin 2) (Fin 2) ℂ)) (by
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) H.det_ne_zero)
  obtain ⟨f, hf, h⟩ := expectationValue_weight 0 (q := q) (H := H) rfl
    (twoLoopIntegrand vertex (1 / 8 - shape / 6))
  exact ⟨q, f, rfl, hf, h.trans formalGaussianIntegral_figureEight⟩

/-! ### Wick's rule in all degrees -/

/-- **Wick's rule**, with coordinates of all degrees and with parameters: the coordinate `t r` is
contracted with each other one, with `t s` by `iħ q⁻¹ r s`. -/
theorem expectationValue_coordinate_mul {m : ℕ} {deg : Fin m → ℤ} (q : GL (Fin m) ℝ)
    (heven : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) {W : GradedSpace.{0}}
    {g : List (W.prod (lineSpace deg)).Point → ℂ} (hg : g ∈ formalFunctions _ ℂ) (r : Fin m)
    (l : List W.Point) :
    expectationValue deg q W (mul (coordinate deg W r) g) l =
      PowerSeries.X * ∑ s, (Complex.I * ((q : Matrix (Fin m) (Fin m) ℝ)⁻¹ r s : ℝ)) •
        expectationValue deg q W (fun k => g (⟨Sum.inr s, (1 : ℝ)⟩ :: k)) l := by
  set C : Module.End ℂ (List (W.prod (lineSpace deg)).Point → ℂ) :=
    { toFun := wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W
      map_add' := fun f g => by
        funext l
        simp [wickContraction, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        funext l
        simp [wickContraction, Finset.mul_sum, mul_left_comm] } with hC
  have hC' : ⇑C = contraction deg (q : Matrix (Fin m) (Fin m) ℝ) W := by
    funext g l
    simp [C, wickContraction, contraction]
  have hmul : mul (coordinate deg W r) g = ∑ t, (((q : Matrix (Fin m) (Fin m) ℝ)⁻¹ r t : ℝ) : ℂ) •
      mul (source (deg := deg) (q : Matrix (Fin m) (Fin m) ℝ) 1 W t) g := by
    rw [coordinate_eq_sum _ q, finset_sum_mul']
    simp only [BVBFV.smul_mul']
  have h1 (k : ℕ) (t : Fin m) :
      (C ^ (k + 1)) (mul (source (deg := deg) (q : Matrix (Fin m) (Fin m) ℝ) 1 W t) g)
        (l.map (parameterPoint deg W)) =
      2 * (k + 1) * (C ^ k) (insertion (linePoint deg W t) g) (l.map (parameterPoint deg W)) := by
    rw [Module.End.pow_apply, hC', iterate_contraction_source_mul heven
      q.det_ne_zero hsymm hg, Pi.add_apply, source_mul_parameters, zero_add,
      mul_one, Module.End.pow_apply, hC']
    rfl
  have hE (f : List (W.prod (lineSpace deg)).Point → ℂ) (k : ℕ) :
      PowerSeries.coeff k (expectationValue deg q W f l) =
        (Complex.I / 2) ^ k / (k.factorial : ℂ) * (C ^ k) f (l.map (parameterPoint deg W)) := by
    rw [Module.End.pow_apply, expectationValue, PowerSeries.coeff_mk]
    rfl
  ext k
  rw [hE, hmul, map_sum, Finset.sum_apply]
  obtain _ | k := k
  · rw [PowerSeries.coeff_zero_X_mul, Finset.sum_eq_zero, mul_zero]
    exact fun t _ => by
      rw [pow_zero, Module.End.one_apply, Pi.smul_apply,
        source_mul_parameters, smul_zero]
  · rw [PowerSeries.coeff_succ_X_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, h1, hE]
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    change _ = _ • (_ * (C ^ k) (insertion (linePoint deg W t) g) _)
    rw [pow_succ, Nat.factorial_succ, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp

/-! ### The integral -/

open scoped Matrix SchwartzMap

/-- **Wick's rule is the integral**: for a polynomial in even coordinates the expectation value is a
polynomial in `ħ`, and its value times the Gaussian integral is the integral of the polynomial
against the weight `exp (i xᵀqx / 2ħ)`, the limit of the damped integrals. -/
theorem tendsto_expectationValue {m : ℕ} {deg : Fin m → ℤ} (hdeg : ∀ r, Even (deg r))
    (q : GL (Fin m) ℝ) (hq : (q : Matrix (Fin m) (Fin m) ℝ).IsSymm) (p : MvPolynomial (Fin m) ℂ) :
    ∃ f : Polynomial ℂ, (f : PowerSeries ℂ) =
        expectationValue deg q noParameters (taylor deg p) [] ∧
      ∀ ħ : ℝ, 0 < ħ → Tendsto (fun ε : ℝ => ∫ x : Fin m → ℝ, p.eval (fun r => (x r : ℂ)) *
        Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ (q : Matrix (Fin m) (Fin m) ℝ) *ᵥ x : ℝ) -
          ε * (x ⬝ᵥ x : ℝ))) (𝓝[>] 0) (𝓝 (gaussianIntegral deg q ħ * f.eval (ħ : ℂ))) := by
  obtain ⟨f, hf, h⟩ := expectationValue_taylor deg q p
  refine ⟨f, hf, fun ħ hħ => ?_⟩
  rw [h]
  exact PolynomialWick.tendsto_integral_eval_mul_exp hdeg hq q.det_ne_zero hħ p

/-- **The expectation value is an asymptotic expansion**: for the Taylor series of a Schwartz
function `g` of even coordinates it is that of the integral of `exp (i xᵀqx / 2ħ) g`, divided by the
Gaussian integral, for `ħ → 0`. -/
theorem isBigO_expectationValue {m : ℕ} {deg : Fin m → ℤ} (hdeg : ∀ r, Even (deg r))
    (q : GL (Fin m) ℝ) (hq : (q : Matrix (Fin m) (Fin m) ℝ).IsSymm)
    (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (n : ℕ) :
    (fun ħ : ℝ => oscillatoryIntegral q g ħ - gaussianIntegral deg q ħ *
        ∑ k ∈ Finset.range n, (ħ : ℂ) ^ k *
          (expectationValue deg q noParameters (fun l => iteratedFDeriv ℝ l.length g 0 fun i =>
            EuclideanSpace.single (line (l.get i)).1 (line (l.get i)).2) []).coeff k)
      =O[𝓝[>] 0] fun ħ : ℝ => gaussianIntegral deg q ħ * (ħ : ℂ) ^ n := by
  have h : (fun l : List (noParameters.prod (lineSpace deg)).Point => iteratedFDeriv ℝ l.length g 0
      fun i => EuclideanSpace.single (line (l.get i)).1 (line (l.get i)).2) =
        FibreIntegral.taylor g := by
    refine funext fun l => congrArg _ (funext fun i => ?_)
    obtain ⟨i | r, t⟩ := l.get i
    · exact (show Empty from i).elim
    · rfl
  rw [h]
  exact FibreIntegral.isBigO_expectationValue hdeg q hq g n

/-- The **Berezin integral** of a function of odd coordinates: the coefficient of their product. -/
def berezinIntegral {m : ℕ} {deg : Fin m → ℤ}
    (f : List (noParameters.prod (lineSpace deg)).Point → ℂ) : ℂ :=
  f (List.ofFn fun r => ⟨Sum.inr r, (1 : ℝ)⟩)

/-- **Over odd coordinates Wick's rule is the Berezin integral**: up to a sign, that of the product
of `exp (i q(t, t) / 2ħ)` with a function `g` is the Gaussian integral times the expectation value
of `g`, which is a polynomial in `ħ`. -/
theorem berezinIntegral_eq {m : ℕ} {deg : Fin m → ℤ} (hdeg : ∀ r, Odd (deg r)) (q : GL (Fin m) ℝ)
    (hq : ∀ r s, q r s = -q s r) : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ g ∈ formalFunctions (noParameters.prod (lineSpace deg)) ℂ, ∃ f : Polynomial ℂ,
        (f : PowerSeries ℂ) = expectationValue deg q noParameters g [] ∧
        ∀ ħ : ℝ, 0 < ħ → berezinIntegral (mul (exponential
            (lineQuadratic deg q (Complex.I / ħ) noParameters) (lineQuadratic_nil _ _ _ _)) g) =
          ε * gaussianIntegral deg q ħ * f.eval (ħ : ℂ) :=
  BerezinIntegral.exists_sign hdeg q hq

/-! ### The fibre integral -/

/-- **On a product the fibre integral is the identity times the integral** over a Lagrangian
subspace `L` of the second factor: if the integral of `G` over `L` is `c`, that of `F` times `G` is
`c F`. -/
theorem exists_isBVPushforward_product {V V' : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)] {B : GradedSpace.{0}}
    {K : Type*} [Field K] [Algebra ℂ K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [T2Space K] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}
    {β : ∀ g h, V g × V' g →ₗ[ℝ] V h × V' h →ₗ[ℝ] ℝ}
    (hβ : ∀ g h x y, β g h x y = b g h x.1 y.1 + b' g h x.2 y.2)
    {L : ∀ g, Submodule ℝ (V' g)} {Q : ∀ g h, V' g → V' h → ℝ} {s c : K} (hb : IsOddSymplectic b)
    {F : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K} (hF : IsHalfDensity F)
    (hFu : ∀ u, F u ∈ formalFunctions _ K)
    {G : GradedBasis V' → List ((GradedSpace.ofDegrees V').prod B).Point → K}
    (hG : HasIntegral b' L Q s G c) :
    ∃ Ψ, IsProductDensity F G Ψ ∧ ∀ Ψ₀,
      IsBVPushforward β (fun g => LinearMap.inl ℝ (V g) (V' g))
        (fun g => (L g).map (LinearMap.inr ℝ (V g) (V' g))) (fun g h x y => Q g h x.2 y.2) s Ψ Ψ₀ ↔
      Ψ₀ = fun u => c • F u := by
  obtain rfl : β = prodForm b b' := funext fun g => funext fun h => LinearMap.ext₂ (hβ g h)
  obtain ⟨Ψ, hΨ⟩ := exists_isProductDensity hb hG.2.1 hF hG.2.2.2.2.2.1
  have h := FibreIntegral.isBVPushforward_product hb hFu hG hΨ.1 hΨ.2 fun _ => Module.finBasis ℝ _
  have h0 : comap (residualSubst B fun g => (0 : V g →ₗ[ℝ] Zero g))
      (fun l => if l = [] then c else 0) = c • one := by
    funext l
    rw [FibreIntegral.comap_eq_map (apply_residualSubst _)]
    simp [one]
  simp only [h0, BVBFV.mul_smul', mul_one'] at h
  exact ⟨Ψ, hΨ, fun Ψ₀ => ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩⟩

section Fibre

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}

/-- **With `ħ` formal the fibre integral is an asymptotic expansion**: where the action `A` is
quadratic, with the form `Q` on `L`, and `P` is on `L` the Taylor series of a Schwartz function `g`,
the fibre integral of `T exp (i A / ħ) P` is the expansion for `ħ → 0` of `T` times the integral of
`exp (i Q / ħ) g` over `L`. -/
theorem isBigO_fibreIntegral {Q : ∀ g h, V g → V h → ℝ}
    {A P : List ((GradedSpace.ofDegrees V).prod B).Point → LaurentSeries ℂ}
    (hA : ∀ l, l.length ≠ 2 → A l = 0) (hQ : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      A [leftPoint B x, leftPoint B y] = HahnSeries.C (Q g h x y : ℂ)) {T : GradedBasis V → ℂ}
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → LaurentSeries ℂ}
    (h : IsBVPushforward b Φ L Q (HahnSeries.single 1 1)
      (actionDensity T (hA [] two_ne_zero.symm) P) Ψ₀)
    {u : GradedBasis V₀} {m : ℕ} {e f : Fin m → Σ g, V g} {v : GradedBasis V}
    (hf : IsFibreFrame b Φ L u e f v) (hdeg : ∀ r, Even (e r).1)
    {g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)} (hP : IsTaylorSeries e g P) (N : ℕ) :
    (fun ħ : ℝ => T v * oscillatoryIntegral (.of fun r t => Q (e r).1 (e t).1 (e r).2 (e t).2) g ħ -
        ∑ n ∈ Finset.range N, (Ψ₀ u []).coeff n * (√ħ : ℂ) ^ n)
      =O[𝓝[>] 0] fun ħ : ℝ => √ħ ^ N :=
  isBigO_integral hA hQ h hf hdeg hP N

/-- **The fibre integral is a half-density.** -/
theorem isHalfDensity_of_isBVPushforward {K : Type*} [Field K] [Algebra ℂ K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T2Space K] {Q : ∀ g h, V g → V h → ℝ} {s : K}
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K}
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → K}
    (h : IsBVPushforward b Φ L Q s Ψ Ψ₀) : IsHalfDensity Ψ₀ :=
  FibreIntegral.isHalfDensity_of_isBVPushforward h

/-! ### An interacting theory -/

/-- **The fibre integral of an interacting theory**, with `ħ` formal: the half-density
`T exp (i A / ħ) P`, with any observable `P`, has exactly one fibre integral, and that of its
Laplacian is the Laplacian of it. -/
theorem exists_isBVPushforward_formal {Q : ∀ g h, V g → V h → ℝ} (hL : IsGaugeFixing b b₀ Φ L)
    (hQ : IsEvenForm Q) {A P : List ((GradedSpace.ofDegrees V).prod B).Point → LaurentSeries ℂ}
    (hA : HasCriticalPoint L Q A) (hP : ∀ n, (fun l => (P l).coeff n) ∈ formalFunctions _ ℂ)
    {N : ℤ} (hN : ∀ l, ∀ n < N, (P l).coeff n = 0) {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    ∃ Ψ₀, ∀ Ψ,
      (IsBVPushforward b Φ L Q (HahnSeries.single 1 1) (actionDensity T hA.nil P) Ψ ↔ Ψ = Ψ₀) ∧
      (IsBVPushforward b Φ L Q (HahnSeries.single 1 1)
        (fun v => laplacian b (actionDensity T hA.nil P v)) Ψ ↔
          Ψ = fun u => laplacian b₀ (Ψ₀ u)) := by
  obtain rfl : (fun g h => (b g h).compl₁₂ (Φ g) (Φ h)) = b₀ :=
    funext fun g => funext fun h => LinearMap.ext₂ (hL.form g h)
  obtain ⟨Ψ₀, h, hu⟩ := FibreIntegral.existsUnique_isBVPushforward_formal hA.mem hA.degree hA.nil
    hA.coeff_neg hA.linear hA.quadratic hP hN hL.total hL.base hL.lagrangian hQ hA.nondegenerate hT
  have h' := FibreIntegral.isBVPushforward_laplacian_formal hA.mem hA.degree hA.nil
    hA.coeff_neg hA.linear hA.quadratic hP hN h
  exact ⟨Ψ₀, fun Ψ => ⟨⟨hu Ψ, fun e => e ▸ h⟩, ⟨fun h1 => h1.unique h', fun e => e ▸ h'⟩⟩⟩

end Fibre

/-! ### The operator on the parameters -/

/-- **The fibre integral commutes with `ħ²Δ + Ω`**, where `Ω` acts on the parameters alone: here the
boundary operator of abelian BF theory on the boundary fields. -/
theorem exists_isBVPushforward_quantumOperator {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
    {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ} (hL : IsGaugeFixing b b₀ Φ L)
    (hħ : 0 < ħ) {d : ℕ} {M : PolarisedManifold d}
    {S P : List ((GradedSpace.ofDegrees V).prod (boundaryFields M)).Point → ℂ}
    (hS : IsWeight L Q ħ S) (h0 : S [] = 0) (hP : P ∈ formalFunctions _ ℂ) {n : ℕ}
    (hn : ∀ l, n < l.length → P l = 0) {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    ∃ Ψ₀, ∀ Ψ,
      (IsBVPushforward b Φ L (fun g h x y => Q g h x y) (√ħ : ℂ)
        (fun v => T v • mul (exponential S h0) P) Ψ ↔ Ψ = Ψ₀) ∧
      (IsBVPushforward b Φ L (fun g h x y => Q g h x y) (√ħ : ℂ)
        (fun v => quantumOperator b ħ (T v • mul (exponential S h0) P)) Ψ ↔
          Ψ = fun u => quantumOperator b₀ ħ (Ψ₀ u)) := by
  obtain ⟨Ψ₀, h⟩ := QuadraticFibre.exists_isFixedFrameIntegral_laplacian hL.total hL.base hL.form
    hL.lagrangian hħ.ne' hS hP hn hT
  obtain ⟨⟨hmem, hdeg, h2⟩, hQS, -⟩ := hS
  have h' := isPushforward_quantumOperator hL.total hL.base hL.form hL.lagrangian hħ.ne' hmem
    hdeg h2 hQS hP hn ((h Ψ₀).1.2 rfl)
  simp only [exponential_eq_exp]
  exact ⟨Ψ₀, fun Ψ => ⟨isBVPushforward_iff_eq hħ ((h Ψ₀).1.2 rfl), isBVPushforward_iff_eq hħ h'⟩⟩

/-- **The fibre integral of a solution of the modified quantum master equation** is a solution. -/
theorem solvesMasterEquation_of_isBVPushforward {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
    {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ} (hL : IsGaugeFixing b b₀ Φ L)
    (hħ : 0 < ħ) {d : ℕ} {M : PolarisedManifold d}
    {S P : List ((GradedSpace.ofDegrees V).prod (boundaryFields M)).Point → ℂ}
    (hS : IsWeight L Q ħ S) (h0 : S [] = 0) (hP : P ∈ formalFunctions _ ℂ) {n : ℕ}
    (hn : ∀ l, n < l.length → P l = 0) {T : GradedBasis V → ℂ} (hT : IsHalfDensity T)
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod (boundaryFields M)).Point → ℂ}
    (h : IsBVPushforward b Φ L (fun g h x y => Q g h x y) (√ħ : ℂ)
      (fun v => T v • mul (exponential S h0) P) Ψ₀)
    (hΨ : SolvesMasterEquation b ħ fun v => T v • mul (exponential S h0) P) :
    SolvesMasterEquation b₀ ħ Ψ₀ := by
  obtain ⟨Ψ₁, h₁⟩ := QuadraticFibre.exists_isFixedFrameIntegral_laplacian hL.total hL.base hL.form
    hL.lagrangian hħ.ne' hS hP hn hT
  obtain ⟨⟨hmem, hdeg, h2⟩, hQS, -⟩ := hS
  simp only [exponential_eq_exp] at h hΨ
  obtain rfl := (isBVPushforward_iff_eq hħ ((h₁ Ψ₁).1.2 rfl)).1 h
  exact hΨ.of_isPushforward hL.total hL.base hL.form hL.lagrangian hħ.ne' hmem hdeg h2 hQS
    hP hn ((h₁ _).1.2 rfl)

/-! ### The choice of the Lagrangian subspace -/

/-- **The fibre integral does not depend on the Lagrangian subspace** up to equivalence: for a
quadratic solution `exp S` of the modified quantum master equation the fibre integrals of `T exp S`
over two Lagrangian subspaces differ, up to a sign, by an exact term. -/
theorem areEquivalent_of_isBVPushforward {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
    {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L L' : ∀ g, Submodule ℝ (V g)} {ħ : ℝ} (hħ : 0 < ħ)
    (hL : IsGaugeFixing b b₀ Φ L) (hL' : IsGaugeFixing b b₀ Φ L') {d : ℕ} {M : PolarisedManifold d}
    {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields M)).Point → ℂ} (h0 : S [] = 0)
    (hS : IsWeight L Q ħ S) (hS' : IsWeight L' Q ħ S) (hQ : ∀ g h (x : V g) (y : V h),
      S [leftPoint _ x, leftPoint _ y] = Complex.I / ħ * (Q g h x y : ℂ))
    (hΦ : ∀ g h (x : V₀ g) (y : V h), Q g h (Φ g x) y = 0) (hreg : BVBFV.IsRegular S)
    (hM : quantumOperator b ħ (exponential S h0) = 0)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T)
    {Ψ Ψ' : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod (boundaryFields M)).Point → ℂ}
    (h : IsBVPushforward b Φ L (fun g h x y => Q g h x y) (√ħ : ℂ)
      (fun v => T v • exponential S h0) Ψ)
    (h' : IsBVPushforward b Φ L' (fun g h x y => Q g h x y) (√ħ : ℂ)
      (fun v => T v • exponential S h0) Ψ') : AreEquivalent b₀ ħ Ψ Ψ' := by
  obtain ⟨⟨hmem, hdeg, h2⟩, -, -, -, hnd⟩ := hS
  rw [exponential_eq_exp] at hM
  simp only [exponential_eq_exp] at h h'
  exact Supplements.areEquivalent_of_isBVPushforward hL.total hL.base hL.form hL.lagrangian
    ⟨hmem, h2, hdeg, ((isRegular_iff S).1 hreg).2, hM⟩ hQ
    (fun g k z y => by rw [hQ, hΦ, Complex.ofReal_zero, mul_zero]) hnd hħ hL'.lagrangian hS'.2.2.2.2
    hT h h'

end

end Supplements.BVPushforwardSanity
