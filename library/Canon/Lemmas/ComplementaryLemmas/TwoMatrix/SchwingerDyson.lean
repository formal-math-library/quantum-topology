import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.MixedExpectation

/-!
# The Schwinger–Dyson equations of the two-matrix model

* `mixedIntegral_potentialMul`: the equation for `V₁'(M₁) 1/(x - M₁) g(M₂)`.
* `mixedIntegral_potentialMul_one`: the equation for `f(M₁) V₂'(M₂)`.
-/

open MvPolynomial Finset Matrix

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix

variable {m : TwoMatrixModel}

/-- The sum over the sets of blocks in `mixedExpectation`, before the division by the partition
function. -/
def mixedIntegral (f g : Fin m.d → ℕ → ℂ) (obs : ℕ → MvPolynomial m.Var ℂ) : PowerSeries ℂ :=
  ∑ S : Finset (Fin m.d) with S.Nonempty,
    (-(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹)) ^ (S.card - 1) *
      m.formalIntegral fun K => TwoMatrixModel.mixedTrace m f g S K * obs K

/-- The mixed expectation is the quotient by the partition function. -/
theorem mixedExpectation_eq (f g : Fin m.d → ℕ → ℂ) (obs : ℕ → MvPolynomial m.Var ℂ) :
    TwoMatrixModel.mixedExpectation m f g obs = mixedIntegral f g obs * m.partitionFunction⁻¹ := by
  rw [TwoMatrixModel.mixedExpectation, mixedIntegral, Finset.sum_mul]
  exact sum_congr rfl fun S _ => (mul_assoc _ _ _).symm

/-- The coefficients in a higher degree, with a factor `s²`. -/
theorem sum_average_X_sq_mul (f g : Fin m.d → ℕ → ℂ) {obs : ℕ → MvPolynomial m.Var ℂ}
    (hobs : IsCoherent m obs) (k : ℕ) :
    ∑ κ ∈ box _ (2 * k), ∑ μ ∈ box _ (2 * k),
        multDifference (saddle m false) (fun i => PowerSeries.mk (f i)) κ *
          multDifference (saddle m true) (fun i => PowerSeries.mk (g i)) μ *
            average m (2 * k) (PowerSeries.X ^ 2 * scale (obs (2 * k)) * weight false κ μ) =
      PowerSeries.coeff k (PowerSeries.X * (-(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹) *
        mixedIntegral f g obs)) := by
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    refine sum_eq_zero fun κ _ => sum_eq_zero fun μ _ => ?_
    rw [mul_assoc (PowerSeries.X ^ 2), average_X_pow_mul_of_lt (by omega), mul_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, mixedIntegral, coeff_mul_sum_formalIntegral f g hobs,
      ← sum_subset (box_subset (show 2 * k ≤ 2 * (k + 1) by omega))]
    · refine sum_congr rfl fun κ _ => ?_
      rw [← sum_subset (box_subset (show 2 * k ≤ 2 * (k + 1) by omega))]
      · refine sum_congr rfl fun μ _ => ?_
        rw [mul_assoc (PowerSeries.X ^ 2), average_X_pow_mul (by omega),
          show 2 * (k + 1) - 2 = 2 * k by omega]
        refine congrArg _ (average_congr m ?_)
        rw [map_mul, map_mul, hobs.jet_eq (show 2 * k ≤ 2 * (k + 1) by omega) le_rfl]
      · intro μ _ hμ
        rw [mul_assoc (PowerSeries.X ^ 2), average_X_pow_mul (by omega),
          show 2 * (k + 1) - 2 = 2 * k by omega, average_weight_eq_zero false (.inr hμ), mul_zero]
    · intro κ _ hκ
      refine sum_eq_zero fun μ _ => ?_
      rw [mul_assoc (PowerSeries.X ^ 2), average_X_pow_mul (by omega),
        show 2 * (k + 1) - 2 = 2 * k by omega, average_weight_eq_zero false (.inl hκ), mul_zero]

/-- The Taylor coefficients of `V₁' f` at the points `X_i`, or of `V₂' f` at the points `Y_i`. -/
def potentialMul (s : Bool) (f : Fin m.d → ℕ → ℂ) (i : Fin m.d) (k : ℕ) : ℂ :=
  PowerSeries.coeff k (potential m s i * PowerSeries.mk (f i))

/-- The Taylor coefficients of `u f(u)` at the points `X_i` or `Y_i`. -/
def variableMul (s : Bool) (f : Fin m.d → ℕ → ℂ) (i : Fin m.d) (k : ℕ) : ℂ :=
  PowerSeries.coeff k ((PowerSeries.C (saddle m s i) + PowerSeries.X) * PowerSeries.mk (f i))

/-- The series with these coefficients. -/
theorem mk_potentialMul (s : Bool) (f : Fin m.d → ℕ → ℂ) (i : Fin m.d) :
    PowerSeries.mk (potentialMul s f i) = potential m s i * PowerSeries.mk (f i) := by
  ext
  simp [potentialMul]

/-- The series with these coefficients. -/
theorem mk_variableMul (s : Bool) (f : Fin m.d → ℕ → ℂ) (i : Fin m.d) :
    PowerSeries.mk (variableMul s f i) =
      (PowerSeries.C (saddle m s i) + PowerSeries.X) * PowerSeries.mk (f i) := by
  ext
  simp [variableMul]

/-- `-T/n` is not zero. -/
theorem neg_X_mul_C_ne_zero (hn : m.size ≠ 0) :
    -(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹) ≠ 0 := by
  rw [neg_ne_zero]
  refine mul_ne_zero PowerSeries.X_ne_zero fun h => ?_
  have h1 := congrArg PowerSeries.constantCoeff h
  rw [PowerSeries.constantCoeff_C, map_zero, inv_eq_zero, Nat.cast_eq_zero] at h1
  exact hn h1

/-- The Taylor coefficients of `1/(x - u)` at the points `X_i`. -/
def resolventCoeff (m : TwoMatrixModel) (x : ℂ) (i : Fin m.d) (k : ℕ) : ℂ :=
  ((x - m.saddleX i) ^ (k + 1))⁻¹

/-- A constant observable is coherent. -/
theorem isCoherent_one : IsCoherent m fun _ => 1 := fun _ _ _ => rfl

/-- The divided differences of `1/(x - u)` are multiplicative. -/
theorem multDifference_resolventCoeff_add {x : ℂ} (hx : ∀ i, x ≠ m.saddleX i)
    (g : Fin m.d → PowerSeries ℂ) (N i : ℕ) (b : Fin m.d) (κ μ : Fin m.d → ℕ)
    (f : PowerSeries (MvPolynomial m.Var ℂ)) :
    multDifference (saddle m false) (fun i => PowerSeries.mk (resolventCoeff m x i))
        (κ + Pi.single b (i + 1)) * multDifference (saddle m true) g μ *
          average m N (f * weight false κ μ) =
      ((x - m.saddleX b) ^ (i + 1))⁻¹ *
        (multDifference (saddle m false) (fun i => PowerSeries.mk (resolventCoeff m x i)) κ *
          multDifference (saddle m true) g μ * average m N (f * weight false κ μ)) := by
  have h1 (κ : Fin m.d → ℕ) :
      multDifference (saddle m false) (fun i => PowerSeries.mk (resolventCoeff m x i)) κ =
        (∏ i, (x - saddle m false i)⁻¹ ^ κ i) - if ∑ i, κ i = 0 then 1 else 0 :=
    multDifference_resolvent (saddle_injective false) hx κ
  rcases eq_or_ne κ 0 with rfl | hκ
  · have h2 : multDifference (saddle m true) g μ * average m N (f * weight false 0 μ) = 0 := by
      rcases eq_or_ne μ 0 with rfl | hμ
      · rw [multDifference_zero, zero_mul]
      · obtain ⟨i, hi : μ i ≠ 0⟩ := Function.ne_iff.1 hμ
        obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        have h3 : weight false 0 μ = 0 := prod_eq_zero (mem_univ i) (by rw [hl]; rfl)
        rw [h3, mul_zero, map_zero, mul_zero]
    rw [mul_assoc, h2, mul_assoc, h2, mul_zero, mul_zero, mul_zero]
  · have h2 : ∑ j, κ j ≠ 0 := fun h => hκ (funext fun j => sum_eq_zero_iff.1 h j (mem_univ j))
    have h3 : ∑ j, (κ + Pi.single b (i + 1) : Fin m.d → ℕ) j ≠ 0 := by
      simp only [Pi.add_apply, sum_add_distrib]
      omega
    have h4 : ∏ j, (x - saddle m false j)⁻¹ ^ (κ + Pi.single b (i + 1) : Fin m.d → ℕ) j =
        ((x - m.saddleX b) ^ (i + 1))⁻¹ * ∏ j, (x - saddle m false j)⁻¹ ^ κ j := by
      simp only [Pi.add_apply]
      rw [prod_congr rfl fun j _ => pow_add _ (κ j) _, prod_mul_distrib, mul_comm,
        prod_eq_single b, Pi.single_eq_same, inv_pow]
      · rfl
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, pow_zero]
      · exact fun h => absurd (mem_univ b) h
    have h5 := h1 (κ + Pi.single b (i + 1))
    have h6 := h1 κ
    rw [if_neg h3, sub_zero, h4] at h5
    rw [if_neg h2, sub_zero] at h6
    rw [← h6] at h5
    refine (congrArg (fun t => t * _ * _) h5).trans ?_
    ring

/-- **The first Schwinger–Dyson equation**, before the division by the partition function. -/
theorem mixedIntegral_potentialMul (hn : m.size ≠ 0) {x : ℂ} (hx : ∀ i, x ≠ m.saddleX i)
    (g : Fin m.d → ℕ → ℂ) :
    mixedIntegral (potentialMul false (resolventCoeff m x)) g (fun _ => 1) -
      mixedIntegral (resolventCoeff m x) (variableMul true g) (fun _ => 1) =
      PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹ * mixedIntegral (resolventCoeff m x) g
        fun K => ∑ i, (m.resolventBlock x i K).trace := by
  refine mul_left_cancel₀ (neg_X_mul_C_ne_zero hn) ?_
  ext k
  rw [mul_sub, map_sub, mixedIntegral, mixedIntegral,
    coeff_mul_sum_formalIntegral _ _ isCoherent_one,
    coeff_mul_sum_formalIntegral _ _ isCoherent_one]
  have h3 := multDifference_equation (m := m) (2 * k) false
    (fun i => PowerSeries.mk (resolventCoeff m x i))
    (G := multDifference (saddle m true) fun i => PowerSeries.mk (g i))
    (G' := multDifference (saddle m true) fun i =>
      (PowerSeries.C (saddle m true i) + PowerSeries.X) * PowerSeries.mk (g i))
    fun a μ l => multDifference_mul_id (saddle_injective true) a _ μ l
  simp only [mk_potentialMul, mk_variableMul, map_one]
  rw [h3]
  have h4 : ∑ b, ∑ i ∈ range (2 * k + 1), ((x - m.saddleX b) ^ (i + 1))⁻¹ • traceFactor false b i =
      (m.size : ℂ)⁻¹ • (PowerSeries.X ^ 2 *
        scale (∑ b, (m.resolventBlock x b (2 * k)).trace)) := by
    rw [map_sum, mul_sum, smul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [TwoMatrixModel.resolventBlock, matPowerSum, trace_sum, map_sum, mul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [traceFactor, trace_smul, map_smul, mul_smul_comm, smul_comm]
  have h5 : PowerSeries.coeff k (-(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹) *
      (PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹ * mixedIntegral (resolventCoeff m x) g
        fun K => ∑ i, (m.resolventBlock x i K).trace)) = (m.size : ℂ)⁻¹ *
      ∑ κ ∈ box _ (2 * k), ∑ μ ∈ box _ (2 * k),
        multDifference (saddle m false) (fun i => PowerSeries.mk (resolventCoeff m x i)) κ *
          multDifference (saddle m true) (fun i => PowerSeries.mk (g i)) μ *
            average m (2 * k) (PowerSeries.X ^ 2 *
              scale (∑ i, (m.resolventBlock x i (2 * k)).trace) * weight false κ μ) := by
    rw [sum_average_X_sq_mul _ _ (isCoherent_resolventBlock x), ← PowerSeries.coeff_C_mul]
    exact congrArg _ (by ring)
  rw [h5, mul_sum]
  simp only [multDifference_resolventCoeff_add hx]
  rw [sum_congr rfl fun b _ => sum_sum_sum_comm _ _ _ _, sum_sum_sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  have h6 := congrArg (fun f => average m (2 * k) (f * weight false κ μ)) h4
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum (average m (2 * k)), map_smul,
    smul_eq_mul] at h6
  rw [mul_left_comm, ← h6, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The Taylor coefficients of the constant function `1`. -/
def oneCoeff (m : TwoMatrixModel) (_ : Fin m.d) (k : ℕ) : ℂ := if k = 0 then 1 else 0

/-- The two matrices play the same role in the weights. -/
theorem weight_true (κ μ : Fin m.d → ℕ) : weight true κ μ = weight false μ κ := by
  refine prod_congr rfl fun i _ => ?_
  match κ i, μ i with
  | 0, 0 => rfl
  | k + 1, l + 1 =>
    rw [blockFactor, blockFactor, trace_mul_comm]
    rfl
  | k + 1, 0 => rfl
  | 0, l + 1 => rfl

/-- **The second Schwinger–Dyson equation**, before the division by the partition function. -/
theorem mixedIntegral_potentialMul_one (hn : m.size ≠ 0) (f : Fin m.d → ℕ → ℂ) :
    mixedIntegral f (potentialMul true (oneCoeff m)) (fun _ => 1) =
      mixedIntegral (variableMul false f) (oneCoeff m) (fun _ => 1) := by
  refine mul_left_cancel₀ (neg_X_mul_C_ne_zero hn) ?_
  ext k
  have h1 (i : Fin m.d) : PowerSeries.mk (oneCoeff m i) = 1 := by
    ext
    simp [oneCoeff, PowerSeries.coeff_one]
  have h2 := multDifference_equation (m := m) (2 * k) true (fun _ => 1)
    (G := multDifference (saddle m false) fun i => PowerSeries.mk (f i))
    (G' := multDifference (saddle m false) fun i =>
      (PowerSeries.C (saddle m false i) + PowerSeries.X) * PowerSeries.mk (f i))
    fun a μ l => multDifference_mul_id (saddle_injective false) a _ μ l
  have h3 : ∑ b, ∑ i ∈ range (2 * k + 1), ∑ κ ∈ box _ (2 * k), ∑ μ ∈ box _ (2 * k),
      multDifference (saddle m true) (fun _ => 1) (κ + Pi.single b (i + 1)) *
        multDifference (saddle m false) (fun i => PowerSeries.mk (f i)) μ *
          average m (2 * k) (traceFactor true b i * weight true κ μ) = 0 := by
    refine sum_eq_zero fun b _ => sum_eq_zero fun i _ => sum_eq_zero fun κ _ =>
      sum_eq_zero fun μ _ => ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · rw [multDifference_zero, mul_zero, zero_mul]
    rcases eq_or_ne κ 0 with rfl | hκ
    · obtain ⟨j, hj : μ j ≠ 0⟩ := Function.ne_iff.1 hμ
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have h : weight true 0 μ = 0 := prod_eq_zero (mem_univ j) (by rw [hl]; rfl)
      rw [h, mul_zero, map_zero, mul_zero]
    · have h : ∑ j, κ j ≠ 0 := fun h => hκ (funext fun j => sum_eq_zero_iff.1 h j (mem_univ j))
      have h4 : ∑ j, (κ + Pi.single b (i + 1) : Fin m.d → ℕ) j = ∑ j, κ j + (i + 1) := by
        simp only [Pi.add_apply, sum_add_distrib]
        rw [Finset.sum_pi_single', if_pos (mem_univ b)]
      rw [multDifference_one (saddle_injective true), if_neg (by omega), zero_mul, zero_mul]
  rw [h3, sub_eq_zero] at h2
  rw [mixedIntegral, mixedIntegral, coeff_mul_sum_formalIntegral _ _ isCoherent_one,
    coeff_mul_sum_formalIntegral _ _ isCoherent_one]
  simp only [mk_potentialMul, mk_variableMul, map_one, h1]
  simp only [weight_true] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · exact Finset.sum_comm.trans (sum_congr rfl fun κ _ => sum_congr rfl fun μ _ => by ring)
  · exact Finset.sum_comm.trans (sum_congr rfl fun κ _ => sum_congr rfl fun μ _ => by ring)

end ComplementaryLemmas.TwoMatrix
