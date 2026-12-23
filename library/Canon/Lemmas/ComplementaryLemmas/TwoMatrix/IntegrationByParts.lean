import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.Vandermonde

/-!
# Integration by parts in the formal two-matrix model

* `potential`: the Taylor series of `V₁'` and `V₂'` at the points `X_i` and `Y_i`.
* `jetAverage_entry`: integration by parts for one matrix entry.
-/

open MvPolynomial Finset Matrix

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix ComplementaryLemmas.Gaussian

variable (m : TwoMatrixModel)

/-- Only two entries are correlated with a given one. -/
theorem sum_propagator_mul (s : Bool) {a : Fin m.d} (p q : Fin (m.filling a)) (f : m.Var → ℂ) :
    ∑ v, m.propagator ⟨a, s, p, q⟩ v * f v =
      ((m.size : ℂ) * (m.hess false a * m.hess true a - 1))⁻¹ *
        (m.hess (!s) a * f ⟨a, s, q, p⟩ + f ⟨a, !s, q, p⟩) := by
  classical
  rw [← Finset.sum_subset (subset_univ {(⟨a, s, q, p⟩ : m.Var), ⟨a, !s, q, p⟩}), sum_pair]
  · simp [TwoMatrixModel.propagator]
    ring
  · simp
  · rintro ⟨b, t, p', q'⟩ _ hv
    rw [TwoMatrixModel.propagator, if_neg, zero_mul]
    rintro ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    subst h1
    rw [← Fin.ext h2, ← Fin.ext h3] at hv
    refine hv ?_
    cases s <;> cases t <;> simp

/-- The entries of a nonempty block make the size positive. -/
theorem size_ne_zero {a : Fin m.d} (p : Fin (m.filling a)) : (m.size : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  have h := Finset.single_le_sum (f := m.filling) (fun i _ => Nat.zero_le _) (mem_univ a)
  exact (p.pos.trans_le h).ne'

/-- Integration by parts for one entry of a matrix. -/
theorem moment_entry_mul (s : Bool) {a : Fin m.d} (p q : Fin (m.filling a))
    (Q : MvPolynomial m.Var ℂ) :
    m.size * moment (propagator_comm m)
      ((m.hess s a • X ⟨a, s, p, q⟩ - X ⟨a, !s, p, q⟩) * Q) =
        moment (propagator_comm m) (pderiv ⟨a, s, q, p⟩ Q) := by
  rw [sub_mul, smul_mul_assoc, map_sub, map_smul, moment_X_mul_eq_sum, moment_X_mul_eq_sum,
    sum_propagator_mul, sum_propagator_mul, Bool.not_not, smul_eq_mul]
  have h1 := size_ne_zero m p
  have h2 : m.hess false a * m.hess true a - 1 ≠ 0 := sub_ne_zero.2 (m.nondegenerate a)
  have h3 : m.hess s a * m.hess (!s) a = m.hess false a * m.hess true a := by
    cases s
    · rfl
    · exact mul_comm _ _
  field_simp
  linear_combination h3 * moment (propagator_comm m) (pderiv ⟨a, s, q, p⟩ Q)

/-- The Taylor series of `V₁'` at `X_a` (for `s = false`) or of `V₂'` at `Y_a`. -/
def potential (s : Bool) (a : Fin m.d) : PowerSeries ℂ :=
  PowerSeries.mk fun k => if s then ratTaylorCoeff m.numer₂ m.denom₂ (m.saddleY a) k
    else ratTaylorCoeff m.numer₁ m.denom₁ (m.saddleX a) k

/-- The constant term of a Taylor series. -/
theorem ratTaylorCoeff_zero (p q : Polynomial ℂ) (x : ℂ) :
    ratTaylorCoeff p q x 0 = p.eval x / q.eval x := by
  rw [ratTaylorCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_zero, div_eq_mul_inv]

/-- `V₁'(X_a) = Y_a` and `V₂'(Y_a) = X_a`. -/
theorem coeff_zero_potential (s : Bool) (a : Fin m.d) :
    PowerSeries.coeff 0 (potential m s a) = saddle m (!s) a := by
  rw [potential, PowerSeries.coeff_mk, ratTaylorCoeff_zero, ratTaylorCoeff_zero]
  cases s
  · exact m.saddle₁ a
  · exact m.saddle₂ a

/-- The derivative of the exponent. -/
theorem X_mul_coeffDerivation_actionSeries (s : Bool) {a : Fin m.d} (p q : Fin (m.filling a)) :
    PowerSeries.X * coeffDerivation (pderiv (⟨a, s, q, p⟩ : m.Var)) (actionSeries m) =
      PowerSeries.mk fun k => if 2 ≤ k then -(m.size : ℂ) •
        (PowerSeries.coeff k (potential m s a) • (m.entryMatrix s a ^ k) p q) else 0 := by
  ext1 k
  rw [PowerSeries.coeff_mk]
  cases k with
  | zero => rw [PowerSeries.coeff_zero_X_mul, if_neg (by omega)]
  | succ k =>
    have h1 (t : Bool) (i : Fin m.d) (h : i ≠ a ∨ t ≠ s) : pderiv (⟨a, s, q, p⟩ : m.Var)
        (m.deltaVCoeff t i (k + 2) • (m.entryMatrix t i ^ (k + 2)).trace) = 0 := by
      rw [Derivation.map_smul, derivation_trace_pow, map_pderiv_entryMatrix_of_ne m h,
        Matrix.mul_zero, trace_zero, smul_zero, smul_zero]
    have h2 : pderiv (⟨a, s, q, p⟩ : m.Var)
        (m.deltaVCoeff s a (k + 2) • (m.entryMatrix s a ^ (k + 2)).trace) =
          if 2 ≤ k + 1 then PowerSeries.coeff (k + 1) (potential m s a) •
            (m.entryMatrix s a ^ (k + 1)) p q else 0 := by
      rw [Derivation.map_smul, derivation_trace_pow, map_pderiv_entryMatrix, trace_mul_single,
        MulOpposite.op_one, one_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        TwoMatrixModel.deltaVCoeff, potential, PowerSeries.coeff_mk]
      by_cases hk : 2 ≤ k + 1
      · rw [if_pos (by omega), if_pos hk,
          div_mul_cancel₀ _ (by exact_mod_cast (k + 1).succ_ne_zero)]
        rfl
      · rw [if_neg (by omega), if_neg hk, zero_mul, zero_smul]
    rw [PowerSeries.coeff_succ_X_mul, coeff_coeffDerivation, actionSeries, PowerSeries.coeff_mk,
      Derivation.map_smul, map_sum, Finset.sum_eq_single a]
    · rw [← smul_ite_zero, ← h2, map_add]
      cases s
      · rw [h1 true a (.inr (by simp)), add_zero]
      · rw [h1 false a (.inr (by simp)), zero_add]
    · intro i _ hi
      rw [map_add, h1 _ _ (.inl hi), h1 _ _ (.inl hi), add_zero]
    · exact fun h => absurd (mem_univ a) h

/-- A series whose coefficient of `s^k` is homogeneous of degree `k`, up to degree `N`. -/
theorem jet_eq_sum_jetScale {N : ℕ} {f : PowerSeries (MvPolynomial m.Var ℂ)}
    (hf : ∀ k, (PowerSeries.coeff k f).IsHomogeneous k) :
    jet N f = ∑ k ∈ range (N + 1), jetScale m N (PowerSeries.coeff k f) := by
  rw [← map_sum]
  change jet N f = jet N (scale _)
  refine jet_eq_iff.2 fun d hd => ?_
  rw [coeff_scale, map_sum, Finset.sum_congr rfl fun k _ => homogeneousComponent_of_mem (hf k),
    Finset.sum_ite_eq, if_pos (by simpa [Nat.lt_succ_iff] using hd)]

/-- Every element of `JetRing` comes from a power series. -/
theorem jet_surjective (N : ℕ) : Function.Surjective (jet (σ := m.Var) N) :=
  Ideal.Quotient.mk_surjective

/-- The functional `average` on series up to degree `N`. -/
def jetAverage (N : ℕ) : JetRing m.Var N →ₗ[ℂ] ℂ where
  toFun x := average m N (Function.surjInv (jet_surjective m N) x)
  map_add' x y := by
    rw [← map_add]
    exact average_congr m (by simp only [map_add, Function.surjInv_eq])
  map_smul' c x := by
    rw [← map_smul]
    exact average_congr m (by simp only [map_smul, Function.surjInv_eq, RingHom.id_apply])

/-- The values of this functional. -/
theorem jetAverage_jet (N : ℕ) (f : PowerSeries (MvPolynomial m.Var ℂ)) :
    jetAverage m N (jet N f) = average m N f :=
  average_congr m (Function.surjInv_eq (jet_surjective m N) _)

/-- The logarithmic derivative of the density. -/
theorem isLogDeriv_density (N : ℕ) (s : Bool) {a : Fin m.d} (p q : Fin (m.filling a)) :
    IsLogDeriv (coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))) (jet N) (density m)
      (jet N PowerSeries.X * ∑ b ∈ univ.erase a, crossTerm N s p q b +
        jet N (coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var)) (actionSeries m))) :=
  (isLogDeriv_vandermonde N s p q).mul (by
    rw [IsLogDeriv, coeffDerivation_expSeries _ (constantCoeff_actionSeries m), map_mul])

/-- Integration by parts for one entry of a matrix, in every degree. -/
theorem moment_coeff_entry_mul (N : ℕ) (s : Bool) {a : Fin m.d} (p q : Fin (m.filling a))
    (g : PowerSeries (MvPolynomial m.Var ℂ)) :
    m.size * moment (propagator_comm m) (PowerSeries.coeff N
      (scale (m.hess s a • X ⟨a, s, p, q⟩ - X ⟨a, !s, p, q⟩) * g)) =
        moment (propagator_comm m) (PowerSeries.coeff N
          (PowerSeries.X * coeffDerivation (pderiv (⟨a, s, q, p⟩ : m.Var)) g)) := by
  have h : scale (m.hess s a • X ⟨a, s, p, q⟩ - X ⟨a, !s, p, q⟩ : MvPolynomial m.Var ℂ) =
      PowerSeries.X * PowerSeries.C (m.hess s a • X ⟨a, s, p, q⟩ - X ⟨a, !s, p, q⟩) := by
    rw [map_sub, map_smul, scale, aeval_X, aeval_X, map_sub, mul_sub, Algebra.smul_def,
      Algebra.smul_def, map_mul, mul_left_comm, PowerSeries.algebraMap_apply]
  rw [h, mul_assoc]
  cases N with
  | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, map_zero, mul_zero]
  | succ N =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      moment_entry_mul, coeff_coeffDerivation]

/-- **Integration by parts** against the density of the model, for one entry of a matrix. -/
theorem jetAverage_entry (N : ℕ) (s : Bool) {a : Fin m.d} (p q : Fin (m.filling a))
    (f : PowerSeries (MvPolynomial m.Var ℂ)) :
    m.size * jetAverage m N ((nilValue N (jetMatrix m N s a) (potential m s a) -
      saddle m (!s) a • 1 - jetMatrix m N (!s) a) p q * jet N f) =
      jetAverage m N (jet N (PowerSeries.X *
          coeffDerivation (pderiv (⟨a, s, q, p⟩ : m.Var)) f) +
        jet N PowerSeries.X ^ 2 * (∑ b ∈ univ.erase a, crossTerm N s q p b) * jet N f) := by
  obtain ⟨c, hc⟩ := jet_surjective m N (∑ b ∈ univ.erase a, crossTerm N s q p b)
  have h1 := moment_coeff_entry_mul m N s p q (density m * f)
  have h2 : jet N (PowerSeries.X * coeffDerivation (pderiv (⟨a, s, q, p⟩ : m.Var))
      (density m * f)) = jet N (density m *
        (PowerSeries.X * coeffDerivation (pderiv (⟨a, s, q, p⟩ : m.Var)) f +
          PowerSeries.X ^ 2 * c * f + PowerSeries.X *
            coeffDerivation (pderiv (⟨a, s, q, p⟩ : m.Var)) (actionSeries m) * f)) := by
    have h := isLogDeriv_density m N s q p
    rw [IsLogDeriv, ← hc] at h
    simp only [Derivation.leibniz, map_mul, map_add, map_pow, h, smul_eq_mul]
    ring
  let S : Matrix (Fin (m.filling a)) (Fin (m.filling a)) (JetRing m.Var N) :=
    ∑ k ∈ range (N + 1), if 2 ≤ k then PowerSeries.coeff k (potential m s a) •
      jetMatrix m N s a ^ k else 0
  have h3 : jet N (PowerSeries.X * coeffDerivation (pderiv (⟨a, s, q, p⟩ : m.Var))
      (actionSeries m)) = -(m.size : ℂ) • S p q := by
    have hS : S p q = ∑ k ∈ range (N + 1), (if 2 ≤ k then
        PowerSeries.coeff k (potential m s a) • jetMatrix m N s a ^ k else 0 : Matrix _ _ _) p q :=
      Matrix.sum_apply _ _ _ _
    rw [X_mul_coeffDerivation_actionSeries, jet_eq_sum_jetScale, hS, smul_sum]
    · refine sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_mk]
      split_ifs
      · rw [map_smul, map_smul, jetMatrix_pow]
        rfl
      · rw [map_zero, Matrix.zero_apply, smul_zero]
    · intro k
      rw [PowerSeries.coeff_mk]
      split_ifs
      · exact Submodule.smul_mem (homogeneousSubmodule _ _ _) _ (Submodule.smul_mem _ _
          (isHomogeneous_entryMatrix_pow m s a k p q))
      · exact isHomogeneous_zero _ _ _
  have h4 : nilValue N (jetMatrix m N s a) (potential m s a) - saddle m (!s) a • 1 -
      jetMatrix m N (!s) a = m.hess s a • jetMatrix m N s a - jetMatrix m N (!s) a + S := by
    have h5 : PowerSeries.coeff 1 (potential m s a) = m.hess s a := PowerSeries.coeff_mk _ _
    rw [nilValue_eq (jetMatrix_pow_eq_zero m s a N.lt_succ_self), coeff_zero_potential, h5]
    abel
  have h6 : (m.hess s a • jetMatrix m N s a - jetMatrix m N (!s) a) p q =
      jetScale m N (m.hess s a • X ⟨a, s, p, q⟩ - X ⟨a, !s, p, q⟩) := by
    rw [map_sub, map_smul]
    rfl
  rw [jet_eq_iff.1 h2 N le_rfl, mul_left_comm, ← average_apply, ← average_apply, ← jetAverage_jet,
    ← jetAverage_jet, map_add, map_mul (jet N) _ f, map_mul (jet N) (PowerSeries.X * _) f, h3,
    map_add, smul_mul_assoc, map_smul, map_add (jet N), map_mul (jet N) (_ ^ 2 * _),
    map_mul (jet N) (_ ^ 2), map_pow, hc] at h1
  rw [h4, Matrix.add_apply, add_mul, map_add, mul_add, h6]
  refine (congrArg (· + _) h1).trans ?_
  rw [smul_eq_mul, neg_mul]
  exact neg_add_cancel_right _ _

end ComplementaryLemmas.TwoMatrix
