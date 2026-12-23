import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.IntegrationByParts

/-!
# The Schwinger–Dyson equation for products of traces

* `jetAverage_trace`: integration by parts, summed over the entries of one block.
* `jetAverage_nilValue`: the same for a power series in the block.
-/

open MvPolynomial Finset Matrix

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix

variable {m : TwoMatrixModel}

/-- Scaling commutes with traces. -/
theorem jetScale_trace (N : ℕ) {ι : Type*} [Fintype ι] (M : Matrix ι ι (MvPolynomial m.Var ℂ)) :
    jetScale m N M.trace = (M.map (jetScale m N)).trace :=
  AddMonoidHom.map_trace (jetScale m N) M

/-- Scaling commutes with products of powers. -/
theorem jetMatrix_pow_mul_pow (N : ℕ) (s t : Bool) (a : Fin m.d) (k l : ℕ) :
    jetMatrix m N s a ^ k * jetMatrix m N t a ^ l =
      (m.entryMatrix s a ^ k * m.entryMatrix t a ^ l).map (jetScale m N) := by
  rw [jetMatrix_pow, jetMatrix_pow, Matrix.map_mul]

/-- The divergence of the matrix field `A^k B^l` with respect to the entries of `A`. -/
theorem sum_pderiv_pow_mul_pow (s : Bool) (a : Fin m.d) (k l : ℕ) :
    ∑ p, ∑ q, pderiv (⟨a, s, q, p⟩ : m.Var)
      ((m.entryMatrix s a ^ k * m.entryMatrix (!s) a ^ l) q p) =
        ∑ i ∈ range k, (m.entryMatrix s a ^ i).trace *
          (m.entryMatrix s a ^ (k - 1 - i) * m.entryMatrix (!s) a ^ l).trace := by
  have h1 (p q : Fin (m.filling a)) : pderiv (⟨a, s, q, p⟩ : m.Var)
      ((m.entryMatrix s a ^ k * m.entryMatrix (!s) a ^ l) q p) =
        ∑ i ∈ range k, (m.entryMatrix s a ^ i) q q *
          (m.entryMatrix s a ^ (k - 1 - i) * m.entryMatrix (!s) a ^ l) p p := by
    have h2 : (m.entryMatrix (!s) a ^ l).map (pderiv (⟨a, s, q, p⟩ : m.Var)) = 0 := by
      rw [map_derivation_pow, map_pderiv_entryMatrix_of_ne m (.inr (by simp))]
      simp
    have h3 := congrArg (fun M => M q p) (map_derivation_mul (pderiv (⟨a, s, q, p⟩ : m.Var))
      (m.entryMatrix s a ^ k) (m.entryMatrix (!s) a ^ l))
    rw [h2, map_derivation_pow, map_pderiv_entryMatrix, Matrix.mul_zero, add_zero,
      Finset.sum_mul] at h3
    refine h3.trans ?_
    rw [Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_apply, Finset.sum_eq_single q]
    · rw [single_mul_apply_same, one_mul]
    · intro x _ hx
      rw [single_mul_apply_of_ne _ _ _ _ _ hx, mul_zero]
    · exact fun h => absurd (mem_univ q) h
  simp only [h1, Matrix.trace, diag_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (t := range k)]

/-- **The Schwinger–Dyson equation** for the matrix field `A^k B^l` times a factor that does not
contain the entries of `A`. -/
theorem jetAverage_trace (N : ℕ) (s : Bool) (a : Fin m.d) (k l : ℕ)
    {f : PowerSeries (MvPolynomial m.Var ℂ)}
    (hf : ∀ p q, coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var)) f = 0) :
    m.size * jetAverage m N (((nilValue N (jetMatrix m N s a) (potential m s a) -
      saddle m (!s) a • 1 - jetMatrix m N (!s) a) *
        (jetMatrix m N s a ^ k * jetMatrix m N (!s) a ^ l)).trace * jet N f) =
      jetAverage m N (jet N PowerSeries.X ^ 2 *
        (∑ i ∈ range k, (jetMatrix m N s a ^ i).trace *
          (jetMatrix m N s a ^ (k - 1 - i) * jetMatrix m N (!s) a ^ l).trace +
        ∑ b ∈ univ.erase a, ∑ i ∈ range (N + 1), (jetMatrix m N s b ^ i).trace *
          (nilValue N (jetMatrix m N s a)
            ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1)) *
              (jetMatrix m N s a ^ k * jetMatrix m N (!s) a ^ l)).trace) * jet N f) := by
  let W := m.entryMatrix s a ^ k * m.entryMatrix (!s) a ^ l
  have hW : jetMatrix m N s a ^ k * jetMatrix m N (!s) a ^ l = W.map (jetScale m N) :=
    jetMatrix_pow_mul_pow N s (!s) a k l
  have h1 (p q : Fin (m.filling a)) : jet N (PowerSeries.X * coeffDerivation
      (pderiv (⟨a, s, q, p⟩ : m.Var)) (scale (W q p) * f)) = jet N PowerSeries.X ^ 2 *
        jetScale m N (pderiv ⟨a, s, q, p⟩ (W q p)) * jet N f := by
    have h : jetScale m N (pderiv ⟨a, s, q, p⟩ (W q p)) =
      jet N (scale (pderiv ⟨a, s, q, p⟩ (W q p))) := rfl
    rw [Derivation.leibniz, hf, smul_zero, zero_add, coeffDerivation_scale, h, ← map_pow, ← map_mul,
      ← map_mul, smul_eq_mul]
    exact congrArg (jet N) (by ring)
  have h2 : jetScale m N (∑ p, ∑ q, pderiv (⟨a, s, q, p⟩ : m.Var) (W q p)) =
      ∑ i ∈ range k, (jetMatrix m N s a ^ i).trace *
        (jetMatrix m N s a ^ (k - 1 - i) * jetMatrix m N (!s) a ^ l).trace := by
    rw [sum_pderiv_pow_mul_pow, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [jetMatrix_pow, jetMatrix_pow_mul_pow, ← jetScale_trace, ← jetScale_trace]
    exact map_mul (jetScale m N) _ _
  have h3 (M : Matrix (Fin (m.filling a)) (Fin (m.filling a)) (JetRing m.Var N)) :
      (M * W.map (jetScale m N)).trace = ∑ p, ∑ q, M p q * jetScale m N (W q p) := rfl
  have h4 : ∑ p, ∑ q, (∑ b ∈ univ.erase a, crossTerm N s q p b) * jetScale m N (W q p) =
      ∑ b ∈ univ.erase a, ∑ i ∈ range (N + 1), (jetMatrix m N s b ^ i).trace *
        (nilValue N (jetMatrix m N s a)
          ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1)) *
            W.map (jetScale m N)).trace := by
    simp only [h3, crossTerm, Finset.mul_sum, Finset.sum_mul]
    rw [sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    ring
  have h5 (p q : Fin (m.filling a)) := jetAverage_entry m N s p q (scale (W q p) * f)
  rw [hW, h3, ← h2, ← h4, Finset.sum_mul, map_sum, mul_sum]
  have h6 : jet N PowerSeries.X ^ 2 *
      (jetScale m N (∑ p, ∑ q, pderiv (⟨a, s, q, p⟩ : m.Var) (W q p)) + ∑ p, ∑ q,
        (∑ b ∈ univ.erase a, crossTerm N s q p b) * jetScale m N (W q p)) * jet N f =
      ∑ p, ∑ q, (jet N (PowerSeries.X * coeffDerivation
      (pderiv (⟨a, s, q, p⟩ : m.Var)) (scale (W q p) * f)) + jet N PowerSeries.X ^ 2 *
        (∑ b ∈ univ.erase a, crossTerm N s q p b) * jet N (scale (W q p) * f)) := by
    have h (p q : Fin (m.filling a)) :
      jet N (scale (W q p) * f) = jetScale m N (W q p) * jet N f := map_mul (jet N) _ _
    simp only [h1, h, map_sum, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun q _ => by ring
  rw [h6, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← h5, mul_assoc, map_mul (jet N)]
  rfl

/-- A double sum over `i + j < N`. -/
theorem sum_range_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M)
    (hF : ∀ i j, N ≤ i + j → F i j = 0) :
    ∑ k ∈ range (N + 1), ∑ i ∈ range k, F i (k - 1 - i) =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), F i j := by
  symm
  rw [← Finset.sum_product', ← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 + x.2 < N),
    Finset.sum_sigma']
  · refine Finset.sum_nbij' (fun y => ⟨y.1 + y.2 + 1, y.1⟩) (fun x => (x.2, x.1 - 1 - x.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h
      simp only [mem_sigma, mem_range, mem_filter, mem_product] at h ⊢
      omega
    · rintro ⟨k, i⟩ h
      simp only [mem_sigma, mem_range, mem_filter, mem_product] at h ⊢
      omega
    · rintro ⟨i, j⟩ _
      simp only [Prod.mk.injEq, true_and]
      omega
    · rintro ⟨k, i⟩ h
      simp only [mem_sigma, mem_range] at h
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · rintro ⟨i, j⟩ _
      simp only
      rw [show i + j + 1 - 1 - i = j by omega]
  · intro x _ hx
    by_contra h
    exact hx (hF _ _ (not_lt.1 h))

/-- Scaled homogeneous polynomials times a power of `s` vanish in high degree. -/
theorem jet_X_pow_mul_jetScale {N e k : ℕ} {p : MvPolynomial m.Var ℂ} (hp : p.IsHomogeneous k)
    (h : N < e + k) : jet N PowerSeries.X ^ e * jetScale m N p = 0 := by
  have h1 : jet N (PowerSeries.X ^ e * scale p) = 0 := by
    rw [← map_zero (jet N), jet_eq_iff]
    intro d hd
    rw [PowerSeries.coeff_X_pow_mul', map_zero]
    split_ifs with hed
    · rw [coeff_scale, homogeneousComponent_of_mem hp, if_neg (by omega)]
    · rfl
  rw [← map_pow, ← h1, map_mul]
  rfl

/-- The trace of a product of powers of the matrices of variables is homogeneous. -/
theorem isHomogeneous_trace (s t : Bool) (a : Fin m.d) (k l : ℕ) :
    ((m.entryMatrix s a ^ k * m.entryMatrix t a ^ l).trace).IsHomogeneous (k + l) := by
  refine IsHomogeneous.sum _ _ _ fun p _ => ?_
  rw [diag_apply, mul_apply]
  exact IsHomogeneous.sum _ _ _ fun q _ =>
    (isHomogeneous_entryMatrix_pow m s a k p q).mul (isHomogeneous_entryMatrix_pow m t a l q p)

/-- **The Schwinger–Dyson equation** for the matrix field `h(A) B^l`. -/
theorem jetAverage_nilValue (N : ℕ) (s : Bool) (a : Fin m.d) (h : PowerSeries ℂ) (l : ℕ)
    {f : PowerSeries (MvPolynomial m.Var ℂ)}
    (hf : ∀ p q, coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var)) f = 0) :
    m.size * jetAverage m N (((nilValue N (jetMatrix m N s a) (potential m s a) -
      saddle m (!s) a • 1 - jetMatrix m N (!s) a) *
        (nilValue N (jetMatrix m N s a) h * jetMatrix m N (!s) a ^ l)).trace * jet N f) =
      jetAverage m N (jet N PowerSeries.X ^ 2 *
        (∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), PowerSeries.coeff (i + j + 1) h •
          ((jetMatrix m N s a ^ i).trace *
            (jetMatrix m N s a ^ j * jetMatrix m N (!s) a ^ l).trace) +
        ∑ b ∈ univ.erase a, ∑ i ∈ range (N + 1), (jetMatrix m N s b ^ i).trace *
          (nilValue N (jetMatrix m N s a)
            ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1) * h) *
              jetMatrix m N (!s) a ^ l).trace) * jet N f) := by
  have h1 (M : Matrix (Fin (m.filling a)) (Fin (m.filling a)) (JetRing m.Var N)) :
      (M * (nilValue N (jetMatrix m N s a) h * jetMatrix m N (!s) a ^ l)).trace =
        ∑ k ∈ range (N + 1), PowerSeries.coeff k h •
          (M * (jetMatrix m N s a ^ k * jetMatrix m N (!s) a ^ l)).trace := by
    rw [nilValue, Finset.sum_mul, Finset.mul_sum, trace_sum]
    exact sum_congr rfl fun k _ => by rw [smul_mul_assoc, mul_smul_comm, trace_smul]
  rw [h1, Finset.sum_mul, map_sum, mul_sum]
  have h2 (k : ℕ) := jetAverage_trace N s a k l hf
  simp only [smul_mul_assoc, map_smul, mul_smul_comm, h2]
  simp only [← map_smul, ← map_sum]
  have h3 (b : Fin m.d) (i : ℕ) : (nilValue N (jetMatrix m N s a)
      ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1) * h) *
        jetMatrix m N (!s) a ^ l).trace = ∑ k ∈ range (N + 1), PowerSeries.coeff k h •
          (nilValue N (jetMatrix m N s a)
            ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1)) *
              (jetMatrix m N s a ^ k * jetMatrix m N (!s) a ^ l)).trace := by
    rw [nilValue_mul (jetMatrix_pow_eq_zero m s a N.lt_succ_self), Matrix.mul_assoc, h1]
  have h4 : jet N PowerSeries.X ^ 2 * ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
      PowerSeries.coeff (i + j + 1) h • ((jetMatrix m N s a ^ i).trace *
        (jetMatrix m N s a ^ j * jetMatrix m N (!s) a ^ l).trace) =
      jet N PowerSeries.X ^ 2 * ∑ k ∈ range (N + 1), PowerSeries.coeff k h • ∑ i ∈ range k,
        (jetMatrix m N s a ^ i).trace *
          (jetMatrix m N s a ^ (k - 1 - i) * jetMatrix m N (!s) a ^ l).trace := by
    simp only [Finset.mul_sum, Finset.smul_sum]
    rw [← sum_range_sum_range]
    · refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
      have h := mem_range.1 hi
      rw [show i + (k - 1 - i) + 1 = k by omega]
    · intro i j hij
      have h5 : (jetMatrix m N s a ^ i).trace *
          (jetMatrix m N s a ^ j * jetMatrix m N (!s) a ^ l).trace =
            jetScale m N ((m.entryMatrix s a ^ i).trace *
              (m.entryMatrix s a ^ j * m.entryMatrix (!s) a ^ l).trace) := by
        rw [jetMatrix_pow, jetMatrix_pow_mul_pow, ← jetScale_trace, ← jetScale_trace]
        exact (map_mul (jetScale m N) _ _).symm
      have h6 := isHomogeneous_trace s s a i 0
      rw [pow_zero, Matrix.mul_one] at h6
      rw [h5, mul_smul_comm, jet_X_pow_mul_jetScale (h6.mul (isHomogeneous_trace s (!s) a j l))
        (by omega), smul_zero]
  have h5 : ∑ b ∈ univ.erase a, ∑ i ∈ range (N + 1), (jetMatrix m N s b ^ i).trace *
      (nilValue N (jetMatrix m N s a)
        ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1) * h) *
          jetMatrix m N (!s) a ^ l).trace = ∑ k ∈ range (N + 1), PowerSeries.coeff k h •
      ∑ b ∈ univ.erase a, ∑ i ∈ range (N + 1), (jetMatrix m N s b ^ i).trace *
        (nilValue N (jetMatrix m N s a)
          ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1)) *
            (jetMatrix m N s a ^ k * jetMatrix m N (!s) a ^ l)).trace := by
    simp only [h3, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
    rw [sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
  congr 1
  rw [mul_add, h4, ← mul_add, h5, ← sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← smul_add, mul_smul_comm, smul_mul_assoc]

end ComplementaryLemmas.TwoMatrix
