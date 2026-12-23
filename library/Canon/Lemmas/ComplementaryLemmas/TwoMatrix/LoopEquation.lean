import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.SchwingerDyson

/-!
# The loop equation of the two-matrix model

* `mixedExpectation_oneCoeff`: `⟨Tr f(M₁)⟩` as a mixed expectation.
* `mixedExpectation_potentialMul`, `mixedExpectation_potentialMul_one`: the Schwinger–Dyson
  equations.
* `loopPolynomial_eq`: the loop equation `E(x,y) = (y - Y(x)) U(x,y) + (T/n)² U(x,y;x)`.
-/

open MvPolynomial Finset Matrix

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix

variable {m : TwoMatrixModel}

/-- The partition function does not vanish at `T = 0`. -/
theorem constantCoeff_partitionFunction_ne_zero :
    PowerSeries.constantCoeff m.partitionFunction ≠ 0 := by
  have h (s : Bool) {i j : Fin m.d} (hij : j < i) :
      constantCoeff (resultantMatrix m s i j).det ≠ 0 := by
    have h1 : (resultantMatrix m s i j).map constantCoeff =
        (saddle m s i - saddle m s j) • 1 := by
      ext1 ⟨p, q⟩ ⟨p', q'⟩
      by_cases hp : p = p' <;> by_cases hq : q = q' <;>
        simp [resultantMatrix, TwoMatrixModel.entryMatrix, hp, hq]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (sub_ne_zero.2 fun h => hij.ne' (saddle_injective s h))
  have h2 : PowerSeries.constantCoeff m.partitionFunction = constantCoeff m.vandermonde := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TwoMatrixModel.partitionFunction,
      TwoMatrixModel.formalIntegral, PowerSeries.coeff_mk]
    simp [TwoMatrixModel.integralCoeff, wickMoment]
  rw [h2, TwoMatrixModel.vandermonde, map_prod, prod_ne_zero_iff]
  intro i _
  rw [map_prod, prod_ne_zero_iff]
  intro j _
  split_ifs with hij
  · rw [map_mul]
    exact mul_ne_zero (h false hij) (h true hij)
  · simp

/-- The formal integral of a sum. -/
theorem formalIntegral_sum {ι : Type*} (s : Finset ι) (obs : ι → ℕ → MvPolynomial m.Var ℂ) :
    m.formalIntegral (fun K => ∑ i ∈ s, obs i K) = ∑ i ∈ s, m.formalIntegral (obs i) := by
  ext k
  rw [map_sum]
  simp only [TwoMatrixModel.formalIntegral, PowerSeries.coeff_mk, TwoMatrixModel.integralCoeff,
    wickMoment, mul_sum, map_sum]
  exact Finset.sum_comm

/-- The expectation of zero. -/
theorem expectation_zero : m.expectation (fun _ => 0) = 0 := by
  have h := formalIntegral_sum (m := m) (∅ : Finset ℕ) fun _ _ => 0
  simp only [sum_empty] at h
  rw [TwoMatrixModel.expectation, h, zero_mul]

/-- The divided differences of the constant function. -/
theorem dividedDifference_oneCoeff (S : Finset (Fin m.d)) (k : S → ℕ) :
    TwoMatrixModel.dividedDifference (fun i : S => m.saddleY i) (fun i => oneCoeff m i) k =
      if ∑ i, (k i + 1) = 1 then 1 else 0 := by
  have h1 (i : Fin m.d) : PowerSeries.mk (oneCoeff m i) = 1 := by
    ext
    simp [oneCoeff, PowerSeries.coeff_one]
  have h2 := multDifference_extendMult (saddle m true) (oneCoeff m) S k
  simp only [h1] at h2
  refine h2.symm.trans ((multDifference_one (saddle_injective true) _).trans (if_congr ?_ rfl rfl))
  rw [← sum_subset (subset_univ S), ← sum_coe_sort S]
  · simp only [extendMult]
    simp
  · exact fun i _ hi => dif_neg hi

/-- The mixed trace with the constant function vanishes for two or more blocks. -/
theorem mixedTrace_oneCoeff_of_two_le (f : Fin m.d → ℕ → ℂ) {S : Finset (Fin m.d)} (hS : 2 ≤ S.card)
    (K : ℕ) : TwoMatrixModel.mixedTrace m f (oneCoeff m) S K = 0 := by
  refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
  have h1 : ∑ i : S, ((l i : ℕ) + 1) ≠ 1 := by
    rw [sum_add_distrib]
    simp
    omega
  rw [dividedDifference_oneCoeff, if_neg h1, mul_zero, zero_smul]

/-- The mixed trace with the constant function for one block. -/
theorem mixedTrace_oneCoeff_singleton (f : Fin m.d → ℕ → ℂ) (i : Fin m.d) (K : ℕ) :
    TwoMatrixModel.mixedTrace m f (oneCoeff m) {i} K =
      (matPowerSum (f i) K (m.entryMatrix false i)).trace := by
  have h1 (k : ({i} : Finset (Fin m.d)) → ℕ) : TwoMatrixModel.dividedDifference
      (fun j : ({i} : Finset (Fin m.d)) => m.saddleX j) (fun j => f j) k = f i (k default) := by
    rw [TwoMatrixModel.dividedDifference, Fintype.sum_unique]
    have h2 : univ.erase (default : ({i} : Finset (Fin m.d))) = ∅ := by
      ext j
      simp [Subsingleton.elim j default]
    rw [h2, prod_empty, mul_one, PowerSeries.coeff_mk]
    rfl
  rw [TwoMatrixModel.mixedTrace, matPowerSum, trace_sum, ← Fin.sum_univ_eq_sum_range
    (fun k => (f i k • m.entryMatrix false i ^ k).trace)]
  refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun k => ?_
  rw [Fintype.sum_eq_single 0, dividedDifference_oneCoeff, h1, if_pos, mul_one, Fintype.prod_unique]
  · simp
  · simp
  · intro l hl
    have h2 : (l default : ℕ) ≠ 0 := fun h => hl (funext fun j => by
      rw [Subsingleton.elim j default]
      exact Fin.ext h)
    rw [dividedDifference_oneCoeff, if_neg, mul_zero, zero_smul]
    rw [Fintype.sum_unique]
    omega

/-- **The mixed expectation with the constant function** is the plain expectation. -/
theorem mixedExpectation_oneCoeff (f : Fin m.d → ℕ → ℂ) (obs : ℕ → MvPolynomial m.Var ℂ) :
    TwoMatrixModel.mixedExpectation m f (oneCoeff m) obs =
      m.expectation fun K =>
        (∑ i, (matPowerSum (f i) K (m.entryMatrix false i)).trace) * obs K := by
  rw [TwoMatrixModel.mixedExpectation,
    ← sum_subset (s₁ := univ.map ⟨singleton, singleton_injective⟩)]
  · rw [sum_map]
    simp only [Function.Embedding.coeFn_mk, card_singleton, Nat.sub_self, pow_zero, one_mul,
      mixedTrace_oneCoeff_singleton, TwoMatrixModel.expectation, Finset.sum_mul]
    rw [formalIntegral_sum, Finset.sum_mul]
  · intro S hS
    obtain ⟨i, -, rfl⟩ := mem_map.1 hS
    exact mem_filter.2 ⟨mem_univ _, singleton_nonempty i⟩
  · intro S hS h
    have h2 : 2 ≤ S.card := by
      have h3 := (mem_filter.1 hS).2.card_pos
      have h4 : S.card ≠ 1 := fun h4 => by
        obtain ⟨i, rfl⟩ := card_eq_one.1 h4
        exact h (mem_map_of_mem _ (mem_univ i))
      omega
    simp only [mixedTrace_oneCoeff_of_two_le f h2, zero_mul, expectation_zero, mul_zero]

/-- The expectation is linear. -/
theorem expectation_smul_sub (a : ℂ) (P Q : ℕ → MvPolynomial m.Var ℂ) :
    m.expectation (fun K => a • P K - Q K) =
      PowerSeries.C a * m.expectation P - m.expectation Q := by
  simp only [TwoMatrixModel.expectation]
  rw [← mul_assoc, ← sub_mul]
  congr 1
  ext k
  simp only [TwoMatrixModel.formalIntegral, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, TwoMatrixModel.integralCoeff, wickMoment, mul_sub, map_sub,
    mul_smul_comm, map_smul]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [constantCoeff_smul]
  simp only [smul_eq_mul]
  ring

/-- The mixed expectation is linear in the mixed trace. -/
theorem mixedExpectation_of_mixedTrace {a : ℂ} {f f' f'' g g' g'' : Fin m.d → ℕ → ℂ}
    (h : ∀ S K, TwoMatrixModel.mixedTrace m f'' g'' S K =
      a • TwoMatrixModel.mixedTrace m f g S K - TwoMatrixModel.mixedTrace m f' g' S K)
    (obs : ℕ → MvPolynomial m.Var ℂ) : TwoMatrixModel.mixedExpectation m f'' g'' obs =
      PowerSeries.C a * TwoMatrixModel.mixedExpectation m f g obs -
        TwoMatrixModel.mixedExpectation m f' g' obs := by
  simp only [TwoMatrixModel.mixedExpectation, h, sub_mul, smul_mul_assoc, expectation_smul_sub,
    mul_sub, sum_sub_distrib]
  rw [mul_sum]
  exact congrArg (· - _) (sum_congr rfl fun S _ => mul_left_comm _ _ _)

/-- The mixed expectation is linear in the first function. -/
theorem mixedExpectation_left (a : ℂ) (f f' g : Fin m.d → ℕ → ℂ)
    (obs : ℕ → MvPolynomial m.Var ℂ) :
    TwoMatrixModel.mixedExpectation m (fun i k => a * f i k - f' i k) g obs =
      PowerSeries.C a * TwoMatrixModel.mixedExpectation m f g obs -
        TwoMatrixModel.mixedExpectation m f' g obs := by
  refine mixedExpectation_of_mixedTrace (fun S K => ?_) obs
  have h (i : Fin m.d) : PowerSeries.mk (fun k => a * f i k - f' i k) =
      PowerSeries.C a * PowerSeries.mk (f i) - PowerSeries.mk (f' i) := by
    ext
    simp
  simp only [mixedTrace_eq, h, multDifference_C_mul_sub, smul_sum, ← sum_sub_distrib, smul_smul,
    ← sub_smul]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [sub_mul, mul_assoc]

/-- The mixed expectation is linear in the second function. -/
theorem mixedExpectation_right (a : ℂ) (f g g' : Fin m.d → ℕ → ℂ)
    (obs : ℕ → MvPolynomial m.Var ℂ) :
    TwoMatrixModel.mixedExpectation m f (fun i k => a * g i k - g' i k) obs =
      PowerSeries.C a * TwoMatrixModel.mixedExpectation m f g obs -
        TwoMatrixModel.mixedExpectation m f g' obs := by
  refine mixedExpectation_of_mixedTrace (fun S K => ?_) obs
  have h (i : Fin m.d) : PowerSeries.mk (fun k => a * g i k - g' i k) =
      PowerSeries.C a * PowerSeries.mk (g i) - PowerSeries.mk (g' i) := by
    ext
    simp
  simp only [mixedTrace_eq, h, multDifference_C_mul_sub, smul_sum, ← sum_sub_distrib, smul_smul,
    ← sub_smul]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mul_sub, mul_left_comm]

/-- **The first Schwinger–Dyson equation.** -/
theorem mixedExpectation_potentialMul (hn : m.size ≠ 0) {x : ℂ} (hx : ∀ i, x ≠ m.saddleX i)
    (g : Fin m.d → ℕ → ℂ) :
    TwoMatrixModel.mixedExpectation m (potentialMul false (resolventCoeff m x)) g (fun _ => 1) -
      TwoMatrixModel.mixedExpectation m (resolventCoeff m x) (variableMul true g) (fun _ => 1) =
      PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹ * TwoMatrixModel.mixedExpectation m
        (resolventCoeff m x) g fun K => ∑ i, (m.resolventBlock x i K).trace := by
  simp only [mixedExpectation_eq]
  rw [← sub_mul, mixedIntegral_potentialMul hn hx, mul_assoc]

/-- The Taylor coefficients of `u/(x - u)`. -/
theorem variableMul_resolventCoeff {x : ℂ} (hx : ∀ i, x ≠ m.saddleX i) :
    variableMul false (resolventCoeff m x) =
      fun i k => x * resolventCoeff m x i k - oneCoeff m i k := by
  ext i k
  have hi : x - m.saddleX i ≠ 0 := sub_ne_zero.2 (hx i)
  have h1 : saddle m false i = m.saddleX i := rfl
  rw [variableMul, add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, oneCoeff, h1]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, if_pos rfl, resolventCoeff]
    field_simp
    ring
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, if_neg k.succ_ne_zero, PowerSeries.coeff_mk, resolventCoeff,
      resolventCoeff]
    field_simp
    ring

/-- **The second Schwinger–Dyson equation.** -/
theorem mixedExpectation_potentialMul_one (hn : m.size ≠ 0) {x : ℂ} (hx : ∀ i, x ≠ m.saddleX i) :
    TwoMatrixModel.mixedExpectation m (resolventCoeff m x) (potentialMul true (oneCoeff m))
      (fun _ => 1) = PowerSeries.C x * m.expectation (fun K =>
        ∑ i, (m.resolventBlock x i K).trace) - PowerSeries.C (m.size : ℂ) := by
  rw [mixedExpectation_eq, mixedIntegral_potentialMul_one hn, ← mixedExpectation_eq,
    variableMul_resolventCoeff hx, mixedExpectation_left, mixedExpectation_oneCoeff,
    mixedExpectation_oneCoeff]
  simp only [mul_one]
  refine congrArg₂ _ rfl ?_
  have h1 (K : ℕ) (i : Fin m.d) : (matPowerSum (oneCoeff m i) K (m.entryMatrix false i)).trace =
      (m.filling i : ℂ) • 1 := by
    rw [matPowerSum, sum_eq_single 0]
    · simp [oneCoeff, trace_one, Algebra.smul_def]
    · intro k _ hk
      rw [oneCoeff, if_neg hk, zero_smul]
    · simp
  have h2 := expectation_smul_sub (m := m) (m.size : ℂ) (fun _ => 1) fun _ => 0
  have h3 : m.expectation (fun _ => 1) = 1 :=
    PowerSeries.mul_inv_cancel _ constantCoeff_partitionFunction_ne_zero
  simp only [expectation_zero, h3, mul_one, sub_zero] at h2
  simp only [h1, ← Finset.sum_smul]
  rw [← h2, TwoMatrixModel.size, Nat.cast_sum]

/-- The product of `V₁'` and `1/(x - u)`. -/
theorem potentialMul_resolventCoeff {x : ℂ} (hx : ∀ i, x ≠ m.saddleX i) :
    potentialMul false (resolventCoeff m x) = fun i k =>
      m.numer₁.eval x / m.denom₁.eval x * resolventCoeff m x i k -
        divDiffCoeff m.numer₁ m.denom₁ (m.saddleX i) x k := by
  ext i k
  have hi : x - m.saddleX i ≠ 0 := sub_ne_zero.2 (hx i)
  rw [potentialMul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    divDiffCoeff, if_neg (hx i), sub_div, resolventCoeff, ← div_eq_mul_inv, sub_sub_cancel,
    div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h1 : k + 1 = j + (k - j + 1) := by
    have := mem_range.1 hj
    omega
  rw [potential, PowerSeries.coeff_mk, PowerSeries.coeff_mk, resolventCoeff, h1, pow_add,
    if_neg Bool.false_ne_true]
  field_simp
  ring

/-- The product of the variable and the divided difference of `V₂'` at `y`. -/
theorem variableMul_divDiffCoeff (y : ℂ) :
    variableMul true (fun i => divDiffCoeff m.numer₂ m.denom₂ (m.saddleY i) y) = fun i k =>
      y * divDiffCoeff m.numer₂ m.denom₂ (m.saddleY i) y k -
        (m.numer₂.eval y / m.denom₂.eval y * oneCoeff m i k -
          potentialMul true (oneCoeff m) i k) := by
  ext i k
  have h1 : potentialMul true (oneCoeff m) i k =
      ratTaylorCoeff m.numer₂ m.denom₂ (m.saddleY i) k := by
    have h2 : PowerSeries.mk (oneCoeff m i) = 1 := by
      ext
      simp [oneCoeff, PowerSeries.coeff_one]
    rw [potentialMul, h2, mul_one, potential, PowerSeries.coeff_mk]
    rfl
  have h2 : saddle m true i = m.saddleY i := rfl
  rw [h1, variableMul, add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, h2,
    oneCoeff]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, if_pos rfl, divDiffCoeff]
    split_ifs with hy
    · rw [hy, ratTaylorCoeff_zero]
      ring
    · have hi : y - m.saddleY i ≠ 0 := sub_ne_zero.2 hy
      rw [zero_add, sum_range_one, pow_zero]
      field_simp
      ring
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, if_neg k.succ_ne_zero, PowerSeries.coeff_mk, divDiffCoeff,
      divDiffCoeff]
    split_ifs with hy
    · rw [hy]
      ring
    · have hi : y - m.saddleY i ≠ 0 := sub_ne_zero.2 hy
      rw [sum_range_succ _ (k + 1)]
      field_simp
      ring

/-- **The loop equation of the two-matrix model.** -/
theorem loopPolynomial_eq (hn : m.size ≠ 0) {x : ℂ} (hx : ∀ i, x ≠ m.saddleX i) (y : ℂ) :
    m.loopPolynomial x y = (PowerSeries.C y - m.resolventY x) * m.resolventU x y +
      (PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹) ^ 2 * m.resolventUTwo x y x := by
  have h1 := mixedExpectation_potentialMul hn hx
    fun i => divDiffCoeff m.numer₂ m.denom₂ (m.saddleY i) y
  have h2 := mixedExpectation_potentialMul_one hn hx
  have h3 : TwoMatrixModel.mixedExpectation m (resolventCoeff m x) (oneCoeff m) (fun _ => 1) =
      m.expectation fun K => ∑ i, (m.resolventBlock x i K).trace := by
    rw [mixedExpectation_oneCoeff]
    simp only [mul_one]
    rfl
  have h4 : PowerSeries.C (m.size : ℂ)⁻¹ * PowerSeries.C (m.size : ℂ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), map_one]
  have h5 (obs : ℕ → MvPolynomial m.Var ℂ) : TwoMatrixModel.mixedResolvent m x y obs =
      TwoMatrixModel.mixedExpectation m (resolventCoeff m x)
        (fun i => divDiffCoeff m.numer₂ m.denom₂ (m.saddleY i) y) obs := rfl
  rw [potentialMul_resolventCoeff hx, mixedExpectation_left, variableMul_divDiffCoeff,
    mixedExpectation_right, mixedExpectation_right, h2, h3] at h1
  rw [TwoMatrixModel.loopPolynomial, TwoMatrixModel.resolventY, TwoMatrixModel.resolventU,
    TwoMatrixModel.resolventUTwo, h5, h5, map_mul, map_sub, map_sub]
  linear_combination (PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹) * h1 - PowerSeries.X * h4

end ComplementaryLemmas.TwoMatrix
