import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.Density
import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.LogDerivative
import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.NilpotentValue

/-!
# The derivative of the product of resultants

* `resultantMatrix`: the matrix `M_i ⊗ 1 - 1 ⊗ M_j`, whose determinants are the factors of the
  density of the two-matrix model.
* `isLogDeriv_vandermonde`: the logarithmic derivative of their product, in powers of the blocks.
-/

open MvPolynomial Finset Matrix
open scoped Kronecker

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix

section general

variable {σ : Type*}

/-- The derivative of a scaled polynomial. -/
theorem coeffDerivation_scale (v : σ) (p : MvPolynomial σ ℂ) :
    coeffDerivation (pderiv v) (scale p) = PowerSeries.X * scale (pderiv v p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, mul_zero, ← algebraMap_eq, AlgHom.commutes,
      Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, mul_add]
  | mul_X p u hp =>
    have h : coeffDerivation (pderiv v) (scale (X u : MvPolynomial σ ℂ)) =
        PowerSeries.X * scale (pderiv v (X u)) := by
      have h1 : scale (pderiv v (X u) : MvPolynomial σ ℂ) = PowerSeries.C (pderiv v (X u)) := by
        rcases eq_or_ne u v with rfl | huv
        · rw [pderiv_X_self, map_one, map_one]
        · rw [pderiv_X_of_ne huv, map_zero, map_zero]
      rw [h1, scale, aeval_X]
      ext1 n
      rw [coeff_coeffDerivation]
      cases n with
      | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, map_zero]
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C,
          PowerSeries.coeff_C]
        split_ifs
        · rfl
        · rw [map_zero]
    rw [map_mul, Derivation.leibniz, hp, h, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    ring

/-- Homogeneous polynomials of high degree vanish up to degree `K`. -/
theorem jet_scale_eq_zero {p : MvPolynomial σ ℂ} {k K : ℕ} (hp : p.IsHomogeneous k) (h : K < k) :
    jet K (scale p) = 0 := by
  rw [← map_zero (jet K), jet_eq_iff]
  intro d hd
  rw [coeff_scale, map_zero, homogeneousComponent_of_mem hp, if_neg (by omega)]

end general

section model

variable (m : TwoMatrixModel)

/-- The points `X_i` (for `s = false`) or `Y_i` (for `s = true`). -/
def saddle (s : Bool) (i : Fin m.d) : ℂ := if s then m.saddleY i else m.saddleX i

/-- The derivatives of the variables of the same matrix. -/
theorem map_pderiv_entryMatrix (s : Bool) (a : Fin m.d) (p q : Fin (m.filling a)) :
    (m.entryMatrix s a).map (pderiv (⟨a, s, p, q⟩ : m.Var)) = Matrix.single p q 1 := by
  ext1 p' q'
  rw [Matrix.map_apply, TwoMatrixModel.entryMatrix, of_apply, pderiv_X, single_apply,
    Pi.single_apply]
  refine if_congr ?_ rfl rfl
  simp [eq_comm]

/-- The derivatives of the variables of another matrix. -/
theorem map_pderiv_entryMatrix_of_ne {s t : Bool} {a i : Fin m.d} (h : i ≠ a ∨ t ≠ s)
    (p q : Fin (m.filling a)) :
    (m.entryMatrix t i).map (pderiv (⟨a, s, p, q⟩ : m.Var)) = 0 := by
  ext1 p' q'
  rw [Matrix.map_apply, TwoMatrixModel.entryMatrix, of_apply, pderiv_X_of_ne, Matrix.zero_apply]
  rintro h1
  cases h1
  simp at h

/-- The matrix whose determinant is the resultant of two blocks. -/
def resultantMatrix (s : Bool) (i j : Fin m.d) :
    Matrix (Fin (m.filling i) × Fin (m.filling j)) (Fin (m.filling i) × Fin (m.filling j))
      (MvPolynomial m.Var ℂ) :=
  (saddle m s i • 1 + m.entryMatrix s i) ⊗ₖ 1 - 1 ⊗ₖ (saddle m s j • 1 + m.entryMatrix s j)

/-- The derivative of this matrix. -/
theorem map_resultantMatrix (s : Bool) (i j : Fin m.d)
    (D : Derivation ℂ (MvPolynomial m.Var ℂ) (MvPolynomial m.Var ℂ)) :
    (resultantMatrix m s i j).map D =
      (m.entryMatrix s i).map D ⊗ₖ 1 - 1 ⊗ₖ (m.entryMatrix s j).map D := by
  ext1 ⟨p, q⟩ ⟨p', q'⟩
  simp only [resultantMatrix, Matrix.map_apply, Matrix.sub_apply, kroneckerMap_apply,
    Matrix.add_apply, Matrix.smul_apply, one_apply]
  split_ifs <;> simp

/-- Scaled polynomials up to degree `K`. -/
def jetScale (K : ℕ) : MvPolynomial m.Var ℂ →ₐ[ℂ] JetRing m.Var K := (jet K).comp scale

/-- The scaled matrix of variables up to degree `K`. -/
def jetMatrix (K : ℕ) (s : Bool) (i : Fin m.d) :
    Matrix (Fin (m.filling i)) (Fin (m.filling i)) (JetRing m.Var K) :=
  (m.entryMatrix s i).map (jetScale m K)

/-- The powers of the scaled matrix. -/
theorem jetMatrix_pow (K : ℕ) (s : Bool) (i : Fin m.d) (k : ℕ) :
    jetMatrix m K s i ^ k = (m.entryMatrix s i ^ k).map (jetScale m K) :=
  (map_pow (jetScale m K).mapMatrix (m.entryMatrix s i) k).symm

/-- The scaled matrix is nilpotent. -/
theorem jetMatrix_pow_eq_zero {K : ℕ} (s : Bool) (i : Fin m.d) {k : ℕ} (h : K < k) :
    jetMatrix m K s i ^ k = 0 := by
  rw [jetMatrix_pow]
  ext1 p q
  exact jet_scale_eq_zero (isHomogeneous_entryMatrix_pow m s i k p q) h

/-- The matrix of the resultant up to degree `K`. -/
theorem map_jetScale_resultantMatrix (K : ℕ) (s : Bool) (i j : Fin m.d) :
    (resultantMatrix m s i j).map (jetScale m K) =
      (algebraMap ℂ _ (saddle m s i - saddle m s j) + jetMatrix m K s i) ⊗ₖ 1 -
        1 ⊗ₖ jetMatrix m K s j := by
  ext1 ⟨p, q⟩ ⟨p', q'⟩
  simp only [resultantMatrix, Matrix.map_apply, Matrix.sub_apply, kroneckerMap_apply,
    Matrix.add_apply, Matrix.smul_apply, one_apply, jetMatrix, Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one, sub_smul]
  abel

variable {m}

/-- The interaction of the entry `(q, p)` of block `a` with the block `b`: the entry `(q, p)` of
`Σ_k (M_a - X_b)^(-k-1) Tr A_b^k`. -/
def crossTerm (K : ℕ) (s : Bool) {a : Fin m.d} (p q : Fin (m.filling a)) (b : Fin m.d) :
    JetRing m.Var K :=
  ∑ k ∈ range (K + 1), nilValue K (jetMatrix m K s a)
    ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (k + 1)) q p *
      (jetMatrix m K s b ^ k).trace

/-- The derivatives of a scaled matrix. -/
theorem map_coeffDerivation_scale {ι : Type*} (K : ℕ) (v : m.Var)
    (N : Matrix ι ι (MvPolynomial m.Var ℂ)) :
    ((N.map scale).map (coeffDerivation (pderiv v))).map (jet K) =
      jet K (PowerSeries.X : PowerSeries (MvPolynomial m.Var ℂ)) •
        (N.map (pderiv v)).map (jetScale m K) := by
  ext1 p q
  simp only [Matrix.map_apply, Matrix.smul_apply, coeffDerivation_scale, map_mul, smul_eq_mul]
  rfl

/-- A ring homomorphism commutes with the Kronecker product. -/
theorem map_kronecker {ι κ R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (A : Matrix ι ι R) (B : Matrix κ κ R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext1 ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.map_apply, kroneckerMap_apply, map_mul]

/-- The logarithmic derivative of a resultant with respect to an entry of the first block. -/
theorem isLogDeriv_resultant_left (K : ℕ) (s : Bool) {a b : Fin m.d}
    (h : saddle m s a ≠ saddle m s b) (p q : Fin (m.filling a)) :
    IsLogDeriv (coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))) (jet K)
      (scale (resultantMatrix m s a b).det) (jet K PowerSeries.X * crossTerm K s p q b) := by
  have hab : b ≠ a := fun hab => h (by rw [hab])
  have h1 : ((resultantMatrix m s a b).map scale).map (jet K) *
      ∑ k ∈ range (K + 1), nilValue K (jetMatrix m K s a)
        ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (k + 1)) ⊗ₖ
          (jetMatrix m K s b ^ k) = 1 := by
    change (resultantMatrix m s a b).map (jetScale m K) * _ = 1
    rw [map_jetScale_resultantMatrix]
    exact sub_mul_sum_nilValue (fun x y => x ⊗ₖ y)
      (fun a a' b b' => (mul_kronecker_mul a a' b b').symm)
      one_kronecker_one (fun a => kronecker_zero a) (jetMatrix_pow_eq_zero m s a K.lt_succ_self)
      (jetMatrix_pow_eq_zero m s b K.lt_succ_self) (sub_ne_zero.2 h)
  have h2 := IsLogDeriv.det (D := coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))) h1
  rw [map_coeffDerivation_scale, map_resultantMatrix, map_pderiv_entryMatrix,
    map_pderiv_entryMatrix_of_ne m (.inl hab), kronecker_zero, sub_zero] at h2
  rw [map_kronecker, Matrix.map_single, map_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_smul, trace_smul, smul_eq_mul, Finset.sum_mul, trace_sum] at h2
  simp only [← mul_kronecker_mul, Matrix.mul_one, trace_kronecker, trace_mul_single,
    MulOpposite.op_one, one_smul] at h2
  rw [AlgHom.map_det]
  exact h2

/-- The logarithmic derivative of a resultant with respect to an entry of the second block. -/
theorem isLogDeriv_resultant_right (K : ℕ) (s : Bool) {a b : Fin m.d}
    (h : saddle m s a ≠ saddle m s b) (p q : Fin (m.filling a)) :
    IsLogDeriv (coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))) (jet K)
      (scale (resultantMatrix m s b a).det) (jet K PowerSeries.X * crossTerm K s p q b) := by
  have hab : b ≠ a := fun hab => h (by rw [hab])
  have h1 : ((resultantMatrix m s b a).map scale).map (jet K) *
      (-∑ k ∈ range (K + 1), (jetMatrix m K s b ^ k) ⊗ₖ nilValue K (jetMatrix m K s a)
        ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (k + 1))) = 1 := by
    change (resultantMatrix m s b a).map (jetScale m K) * _ = 1
    rw [map_jetScale_resultantMatrix, Matrix.mul_neg, ← Matrix.neg_mul]
    refine Eq.trans (congrArg (· * _) ?_) (sub_mul_sum_nilValue (fun x y => y ⊗ₖ x)
      (fun a a' b b' => (mul_kronecker_mul b b' a a').symm)
      one_kronecker_one (fun a => zero_kronecker a) (jetMatrix_pow_eq_zero m s a K.lt_succ_self)
      (jetMatrix_pow_eq_zero m s b K.lt_succ_self) (sub_ne_zero.2 h))
    ext1 ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.neg_apply, Matrix.sub_apply, kroneckerMap_apply, Matrix.add_apply,
      Matrix.algebraMap_matrix_apply, one_apply, map_sub]
    split_ifs <;> ring
  have h2 := IsLogDeriv.det (D := coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))) h1
  rw [map_coeffDerivation_scale, map_resultantMatrix, map_pderiv_entryMatrix,
    map_pderiv_entryMatrix_of_ne m (.inl hab), zero_kronecker, zero_sub] at h2
  have h3 (N : Matrix (Fin (m.filling b) × Fin (m.filling a))
      (Fin (m.filling b) × Fin (m.filling a)) (MvPolynomial m.Var ℂ)) :
      (-N).map (jetScale m K) = -N.map (jetScale m K) := by
    ext1 x y
    exact map_neg (jetScale m K) _
  rw [h3, map_kronecker, Matrix.map_single, map_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Finset.sum_mul, trace_sum] at h2
  simp only [← mul_kronecker_mul, Matrix.mul_one, trace_kronecker, trace_mul_single,
    MulOpposite.op_one, one_smul] at h2
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, crossTerm]
  simpa only [mul_comm] using h2

/-- A resultant that does not contain a variable has logarithmic derivative zero. -/
theorem isLogDeriv_resultant_of_ne (K : ℕ) {s t : Bool} {a i j : Fin m.d}
    (hi : i ≠ a ∨ t ≠ s) (hj : j ≠ a ∨ t ≠ s) (p q : Fin (m.filling a)) :
    IsLogDeriv (coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))) (jet K)
      (scale (resultantMatrix m t i j).det) 0 := by
  rw [IsLogDeriv, coeffDerivation_scale, derivation_det_eq_trace, map_resultantMatrix,
    map_pderiv_entryMatrix_of_ne m hi, map_pderiv_entryMatrix_of_ne m hj, kronecker_zero,
    zero_kronecker, sub_zero, Matrix.mul_zero, trace_zero, map_zero, mul_zero, mul_zero, map_zero]

/-- The points `X_i` are distinct, and so are the points `Y_i`. -/
theorem saddle_injective (s : Bool) : Function.Injective (saddle m s) := by
  intro i j h
  refine m.saddle_injective (Prod.ext ?_ ?_)
  · cases s
    · exact h
    · change m.saddleX i = m.saddleX j
      rw [← m.saddle₂ i, ← m.saddle₂ j, show m.saddleY i = m.saddleY j from h]
  · cases s
    · change m.saddleY i = m.saddleY j
      rw [← m.saddle₁ i, ← m.saddle₁ j, show m.saddleX i = m.saddleX j from h]
    · exact h

/-- **The logarithmic derivative of the product of resultants.** -/
theorem isLogDeriv_vandermonde (K : ℕ) (s : Bool) {a : Fin m.d} (p q : Fin (m.filling a)) :
    IsLogDeriv (coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))) (jet K) (scale m.vandermonde)
      (jet K PowerSeries.X * ∑ b ∈ univ.erase a, crossTerm K s p q b) := by
  have h1 : m.vandermonde = ∏ i, ∏ j, if j < i then
      (resultantMatrix m false i j).det * (resultantMatrix m true i j).det else 1 := rfl
  let c (b : Fin m.d) : JetRing m.Var K := jet K PowerSeries.X * crossTerm K s p q b
  have h2 (i j : Fin m.d) (hij : j < i) : IsLogDeriv
      (coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))) (jet K)
      (scale (resultantMatrix m s i j).det)
      ((if i = a then c j else 0) + if j = a then c i else 0) := by
    by_cases hi : i = a
    · subst hi
      rw [if_pos rfl, if_neg hij.ne, add_zero]
      exact isLogDeriv_resultant_left K s (fun h => hij.ne' (saddle_injective s h)) p q
    · by_cases hj : j = a
      · subst hj
        rw [if_neg hi, if_pos rfl, zero_add]
        exact isLogDeriv_resultant_right K s (fun h => hij.ne (saddle_injective s h)) p q
      · rw [if_neg hi, if_neg hj, add_zero]
        exact isLogDeriv_resultant_of_ne K (.inl hi) (.inl hj) p q
  have h3 : IsLogDeriv (coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))) (jet K)
      (scale m.vandermonde) (∑ i, ∑ j, if j < i then
        (if i = a then c j else 0) + (if j = a then c i else 0) else 0) := by
    rw [h1, map_prod]
    refine IsLogDeriv.prod _ fun i _ => ?_
    rw [map_prod]
    refine IsLogDeriv.prod _ fun j _ => ?_
    by_cases hij : j < i
    · rw [if_pos hij, if_pos hij, map_mul]
      cases s
      · simpa only [add_zero] using
          (h2 i j hij).mul (isLogDeriv_resultant_of_ne K (t := true) (.inr (by simp))
            (.inr (by simp)) p q)
      · simpa only [zero_add] using
          (isLogDeriv_resultant_of_ne K (t := false) (.inr (by simp)) (.inr (by simp)) p q).mul
            (h2 i j hij)
    · rw [if_neg hij, if_neg hij, map_one]
      exact IsLogDeriv.one
  have h4 (i j : Fin m.d) : (if j < i then (if i = a then c j else 0) + (if j = a then c i else 0)
      else 0) = (if i = a then if j < a then c j else 0 else 0) +
        if j = a then if a < i then c i else 0 else 0 := by
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]
  convert h3 using 1
  simp only [h4, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rw [mul_sum, sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [← sum_add_distrib, ← add_sum_erase _ _ (mem_univ a), if_neg (lt_irrefl a), add_zero, zero_add]
  refine sum_congr rfl fun b hb => ?_
  rcases lt_or_gt_of_ne (ne_of_mem_erase hb) with h | h
  · rw [if_pos h, if_neg h.le.not_gt, add_zero]
  · rw [if_neg h.le.not_gt, if_pos h, zero_add]

end model

end ComplementaryLemmas.TwoMatrix
