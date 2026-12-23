import Canon.Analysis.Complex.TopologicalRecursion.Kontsevich

/-!
# Tests for the Kontsevich integral

The formal integral is tested on what determines it: `Λ` is the saddle point, the propagator inverts
the quadratic part of the exponent, and the average of `M²` is the external field. The coefficients
of `1 × 1` matrices are those of the Airy function, and the first correction to the average of `M`
is read off from the classical curve.
-/

noncomputable section

open Finset
open scoped Kronecker

namespace ComplementaryLemmas

open RandomMatrix Published3

namespace FormalGaussianIntegral

variable {σ : Type*} [Fintype σ] {P : Matrix σ σ ℂ}

/-- Integration by parts. -/
theorem formalGaussianIntegral_X_mul (hP : P.IsSymm) (v : σ) (p : MvPolynomial σ ℂ) :
    formalGaussianIntegral P (.X v * p) =
      ∑ w, P v w * formalGaussianIntegral P (MvPolynomial.pderiv w p) := by
  refine (Links.FormalGaussian.gaussianAverage_X_mul P hP v p).trans ?_
  refine (map_sum (formalGaussianIntegral P) _ _).trans (sum_congr rfl fun w _ => ?_)
  rw [map_smul, smul_eq_mul]

/-- The integral of `1` is `1`. -/
theorem formalGaussianIntegral_one : formalGaussianIntegral P 1 = 1 := by
  simp [formalGaussianIntegral, MvPolynomial.gaussianAverage]

/-- The even moments of one variable. -/
theorem formalGaussianIntegral_X_pow (hP : P.IsSymm) (v : σ) (n : ℕ) :
    formalGaussianIntegral P (.X v ^ (2 * n)) =
      (2 * n).factorial / (n.factorial * 2 ^ n) * P v v ^ n := by
  classical
  induction n with
  | zero => simp [formalGaussianIntegral_one]
  | succ n ih =>
    have h : ∀ w, formalGaussianIntegral P (MvPolynomial.pderiv w (.X v ^ (2 * n + 1))) =
        if w = v then (2 * n + 1) * formalGaussianIntegral P (.X v ^ (2 * n)) else 0 := by
      intro w
      split_ifs with h
      · rw [h, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, Nat.add_sub_cancel,
          ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
        push_cast
        ring
      · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (Ne.symm h), mul_zero, map_zero]
    have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have h2 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [mul_add, mul_one, pow_succ' _ (2 * n + 1), formalGaussianIntegral_X_mul hP]
    simp only [h, mul_ite, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ v), ih, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

end FormalGaussianIntegral

open FormalGaussianIntegral

namespace CubicMatrixModel

variable {N : ℕ} (m : CubicMatrixModel N)

/-- The exponent at `M = Λ + A`: the terms linear in `A` of `Tr(M³/3 - M Λ²)` cancel, so `Λ` is a
saddle point, and the terms quadratic in `A` are `Tr(Λ A²)`. -/
theorem trace_action (A : Matrix (Fin N) (Fin N) ℂ) (t : ℂ) :
    ((3⁻¹ : ℂ) • (m.saddle + A) ^ 3 - (m.saddle + A) * (m.saddle ^ 2 + t • 1)).trace =
      ((3⁻¹ : ℂ) • m.saddle ^ 3 - m.saddle * (m.saddle ^ 2 + t • 1)).trace +
        (m.saddle * A ^ 2).trace + ((3⁻¹ : ℂ) • A ^ 3 - t • A).trace := by
  have e : (m.saddle + A) ^ 3 = m.saddle ^ 3 +
      (m.saddle * m.saddle * A + m.saddle * A * m.saddle + A * m.saddle * m.saddle) +
      (m.saddle * A * A + A * m.saddle * A + A * A * m.saddle) + A ^ 3 := by
    noncomm_ring
  have h1 : (m.saddle * A * m.saddle).trace = (m.saddle * m.saddle * A).trace := by
    rw [Matrix.trace_mul_comm, mul_assoc]
  have h2 : (A * m.saddle * m.saddle).trace = (m.saddle * m.saddle * A).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm]
  have h3 : (A * m.saddle * A).trace = (m.saddle * A * A).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm]
  have h4 : (A * A * m.saddle).trace = (m.saddle * A * A).trace := by
    rw [Matrix.trace_mul_comm, mul_assoc]
  rw [e]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, h1, h2, h3, h4, add_mul,
    mul_add, pow_two, mul_smul_comm, mul_one, smul_eq_mul]
  rw [← mul_assoc m.saddle m.saddle m.saddle, ← mul_assoc A m.saddle m.saddle, h2, ← mul_assoc]
  ring

/-- The map `A ↦ Λ A + A Λ` as a matrix. -/
def hessian : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  m.saddle ⊗ₖ 1 + 1 ⊗ₖ m.saddle.transpose

/-- The value of the map `A ↦ Λ A + A Λ`. -/
theorem hessian_mulVec (A : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    m.hessian.mulVec (fun u => A u.1 u.2) (a, b) = (m.saddle * A + A * m.saddle) a b := by
  simp [hessian, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply, mul_add,
    sum_add_distrib, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]

/-- The map `A ↦ Λ A + A Λ` is invertible. -/
theorem isUnit_det_hessian : IsUnit m.hessian.det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hv ?_
  have h0 := m.nondegenerate (Matrix.of fun a b => v (a, b)) <| by
    ext a b
    rw [← hessian_mulVec]
    exact congrFun h (a, b)
  exact funext fun u => congrFun₂ h0 u.1 u.2

/-- The propagator, by entries. -/
theorem propagator_apply (u v : Fin N × Fin N) :
    m.propagator u v = (N : ℂ)⁻¹ * m.hessian⁻¹ u v.swap := rfl

/-- The propagator is symmetric. -/
theorem propagator_isSymm : m.propagator.IsSymm := by
  have h : m.hessian.transpose = m.hessian.submatrix Prod.swap Prod.swap := by
    ext u v
    simp [hessian, Matrix.one_apply, mul_comm, add_comm, eq_comm]
  have h' : m.hessian⁻¹.transpose = m.hessian⁻¹.submatrix Prod.swap Prod.swap := by
    rw [Matrix.transpose_nonsing_inv, h]
    exact Matrix.inv_submatrix_equiv _ (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  ext u v
  have := congrFun₂ h' u.swap v
  rw [Matrix.transpose_apply, Matrix.submatrix_apply, Prod.swap_swap] at this
  rw [Matrix.transpose_apply, propagator_apply, propagator_apply, this]

/-- The propagator solves `Λ G + G Λ = 1/N`. -/
theorem sum_hessian_mul_propagator (u w : Fin N × Fin N) :
    ∑ v, m.hessian u v * m.propagator v w = if w = u.swap then (N : ℂ)⁻¹ else 0 := by
  have h := congrFun₂ (Matrix.mul_nonsing_inv _ m.isUnit_det_hessian) u w.swap
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [propagator_apply, mul_left_comm _ (N : ℂ)⁻¹]
  rw [← mul_sum, h]
  have : u = w.swap ↔ w = u.swap := ⟨fun h => by rw [h, Prod.swap_swap], fun h => by
    rw [h, Prod.swap_swap]⟩
  simp [this]

/-- The derivative of a product of matrices. -/
theorem map_derivation_mul {R : Type*} [CommRing R] [Algebra ℂ R] (D : Derivation ℂ R R)
    (P Q : Matrix (Fin N) (Fin N) R) : (P * Q).map D = P.map D * Q + P * Q.map D := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by ring

/-- The derivative of the interaction: `-N (A² - t)`. -/
theorem pderiv_interaction (a b : Fin N) : MvPolynomial.pderiv (b, a) m.interaction =
    (-N : ℂ) • ((Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ 2) a b -
      (m.shift : ℂ) • (1 : Matrix (Fin N) (Fin N) (MvPolynomial _ ℂ)) a b) := by
  set A := Matrix.mvPolynomialX (Fin N) (Fin N) ℂ
  set D := MvPolynomial.pderiv (R := ℂ) (b, a)
  have hA : A.map D = Matrix.single b a 1 := by
    ext1 i j
    by_cases h : b = i ∧ a = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [A, D]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
      exact MvPolynomial.pderiv_X_of_ne fun h' => h ⟨(congrArg Prod.fst h').symm,
        (congrArg Prod.snd h').symm⟩
  have hD : ∀ P : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ),
      D P.trace = (P.map D).trace := fun P => by simp [Matrix.trace, map_sum]
  have h3 : ((A ^ 3).map D).trace = (3 : ℂ) • (A ^ 2) a b := by
    rw [pow_succ, pow_two, map_derivation_mul, map_derivation_mul, hA, add_mul, Matrix.trace_add,
      Matrix.trace_add, mul_assoc, Matrix.trace_single_mul, mul_assoc, Matrix.trace_mul_comm A,
      mul_assoc, Matrix.trace_single_mul, Matrix.trace_mul_comm, Matrix.trace_single_mul]
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul, one_smul]
  have h1 : (A.map D).trace = (1 : Matrix (Fin N) (Fin N) (MvPolynomial _ ℂ)) a b := by
    rw [hA, ← mul_one (Matrix.single b a _), Matrix.trace_single_mul, one_smul]
  rw [interaction, Derivation.map_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    map_sub, Derivation.map_smul, Derivation.map_smul, hD, hD, h1, h3, inv_smul_smul₀ three_ne_zero]

/-- The formal integral of a polynomial in the entries of `M - Λ`. -/
theorem coeff_formalIntegral_coe (p : MvPolynomial (Fin N × Fin N) ℂ) (k : ℕ) :
    PowerSeries.coeff k (m.formalIntegral p) = ∑ l ∈ range (2 * k + 1), (l.factorial : ℂ)⁻¹ *
      formalGaussianIntegral m.propagator
        (m.interaction ^ l * MvPolynomial.homogeneousComponent (2 * k - l) p) := by
  rw [formalIntegral, PowerSeries.coeff_mk]
  refine sum_congr rfl fun l hl => ?_
  congr 3
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rw [MvPowerSeries.coeff_truncTotal _ (by rw [h]; omega), MvPolynomial.coeff_coe]
  · rfl

/-- The partition function: the averages of the even powers of the interaction. -/
theorem coeff_partitionFunction (k : ℕ) : PowerSeries.coeff k m.partitionFunction =
    ((2 * k).factorial : ℂ)⁻¹ * formalGaussianIntegral m.propagator (m.interaction ^ (2 * k)) := by
  rw [partitionFunction, ← MvPolynomial.coe_one, coeff_formalIntegral_coe, sum_range_succ,
    sum_eq_zero, zero_add, Nat.sub_self]
  · simp
  · intro l hl
    rw [mem_range] at hl
    rw [MvPolynomial.homogeneousComponent_of_mem (n := 0) (MvPolynomial.isHomogeneous_one _ _),
      if_neg (by omega), mul_zero, map_zero, mul_zero]

/-- The partition function starts with `1`. -/
theorem constantCoeff_partitionFunction : PowerSeries.constantCoeff m.partitionFunction = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partitionFunction]
  simp [formalGaussianIntegral_one]

/-- The matrix `M` itself, with polynomials in the entries of `M - Λ` as entries. -/
def field : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ) :=
  m.saddle.map MvPolynomial.C + Matrix.mvPolynomialX (Fin N) (Fin N) ℂ

/-- The entries of `M²` by degree in the entries of `M - Λ`. -/
theorem field_sq_apply (a b : Fin N) : (m.field ^ 2) a b = MvPolynomial.C ((m.saddle ^ 2) a b) +
    ∑ u, m.hessian (a, b) u • MvPolynomial.X u +
      (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ 2) a b := by
  have h1 : m.saddle.map MvPolynomial.C * Matrix.mvPolynomialX (Fin N) (Fin N) ℂ +
      Matrix.mvPolynomialX (Fin N) (Fin N) ℂ * m.saddle.map MvPolynomial.C =
      Matrix.of fun a b => ∑ u, m.hessian (a, b) u • MvPolynomial.X (R := ℂ) u := by
    ext1 a b
    simp [hessian, Matrix.mul_apply, add_smul, sum_add_distrib, Fintype.sum_prod_type,
      Matrix.one_apply, MvPolynomial.smul_eq_C_mul, mul_comm]
  have h2 := congrFun₂ h1 a b
  rw [Matrix.of_apply] at h2
  rw [← h2, field, pow_two, add_mul, mul_add, mul_add, ← Matrix.map_mul, pow_two, pow_two]
  simp only [Matrix.add_apply, Matrix.map_apply]
  ring

/-- Integration by parts in the formal integral. -/
theorem formalGaussianIntegral_interaction_pow (a b : Fin N) (k : ℕ) :
    formalGaussianIntegral m.propagator
      (m.interaction ^ (k + 1) * ∑ u, m.hessian (a, b) u • MvPolynomial.X u) =
      (k + 1) * (m.shift * (1 : Matrix (Fin N) (Fin N) ℂ) a b *
        formalGaussianIntegral m.propagator (m.interaction ^ k) -
        formalGaussianIntegral m.propagator
          (m.interaction ^ k * (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ 2) a b)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos a).ne'
  have h : ∀ u, formalGaussianIntegral m.propagator
      (m.interaction ^ (k + 1) * m.hessian (a, b) u • MvPolynomial.X u) =
      ∑ w, m.hessian (a, b) u * m.propagator u w *
        formalGaussianIntegral m.propagator (MvPolynomial.pderiv w (m.interaction ^ (k + 1))) := by
    intro u
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm, mul_comm _ (MvPolynomial.X u),
      formalGaussianIntegral_X_mul m.propagator_isSymm, mul_comm, mul_sum]
    exact sum_congr rfl fun w _ => (mul_assoc _ _ _).symm
  rw [mul_sum, map_sum, sum_congr rfl fun u _ => h u, sum_comm]
  simp only [← sum_mul, sum_hessian_mul_propagator, Prod.swap_prod_mk, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true]
  have h1 : (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ)) a b =
      MvPolynomial.C ((1 : Matrix (Fin N) (Fin N) ℂ) a b) := by
    simp [Matrix.one_apply, apply_ite MvPolynomial.C]
  have e : MvPolynomial.pderiv (b, a) (m.interaction ^ (k + 1)) =
      (N * (k + 1) * (m.shift * (1 : Matrix (Fin N) (Fin N) ℂ) a b)) • m.interaction ^ k +
        (-(N * (k + 1)) : ℂ) •
          (m.interaction ^ k * (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ 2) a b) := by
    rw [MvPolynomial.pderiv_pow, pderiv_interaction, h1]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_neg, map_add, map_one, map_natCast,
      Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  rw [e, map_add, map_smul, smul_eq_mul, map_smul, smul_eq_mul]
  field_simp
  ring

/-- The parts of `M²` of a given degree. -/
theorem homogeneousComponent_field_sq (a b : Fin N) (n : ℕ) :
    MvPolynomial.homogeneousComponent n ((m.field ^ 2) a b) =
      (if n = 0 then MvPolynomial.C ((m.saddle ^ 2) a b) else 0) +
        (if n = 1 then ∑ u, m.hessian (a, b) u • MvPolynomial.X u else 0) +
          if n = 2 then (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ 2) a b else 0 := by
  have h1 : (∑ u, m.hessian (a, b) u • MvPolynomial.X (R := ℂ) u).IsHomogeneous 1 :=
    .sum _ _ _ fun u _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isHomogeneous_X _ _).C_mul _
  have h2 : ((Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ 2) a b).IsHomogeneous 2 := by
    rw [pow_two, Matrix.mul_apply]
    exact .sum _ _ _ fun c _ =>
      (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  rw [field_sq_apply, map_add, map_add,
    MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ _),
    MvPolynomial.homogeneousComponent_of_mem h1, MvPolynomial.homogeneousComponent_of_mem h2]

/-- **The loop equation** `⟨M²⟩ = Λ² + T t`. At `T = 1` the right side is the external field. -/
theorem expectation_field_sq (a b : Fin N) : m.expectation ((m.field ^ 2) a b : MvPolynomial _ ℂ) =
    PowerSeries.C ((m.saddle ^ 2) a b) +
      PowerSeries.C (m.shift * (1 : Matrix (Fin N) (Fin N) ℂ) a b) * PowerSeries.X := by
  have hZ : PowerSeries.constantCoeff m.partitionFunction ≠ 0 := by
    rw [constantCoeff_partitionFunction]
    exact one_ne_zero
  rw [expectation, eq_comm, PowerSeries.eq_mul_inv_iff_mul_eq hZ]
  ext k
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
    coeff_formalIntegral_coe]
  simp only [homogeneousComponent_field_sq]
  have h0 : ∀ p q r : MvPolynomial (Fin N × Fin N) ℂ, p = 0 → q = 0 → r = 0 → ∀ s,
      formalGaussianIntegral m.propagator (s * (p + q + r)) = 0 := by
    rintro _ _ _ rfl rfl rfl s
    simp
  have hC : ∀ (s : MvPolynomial (Fin N × Fin N) ℂ) (c : ℂ),
      formalGaussianIntegral m.propagator (s * MvPolynomial.C c) =
        c * formalGaussianIntegral m.propagator s := fun s c => by
     rw [mul_comm, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, coeff_partitionFunction]
    simpa using (hC 1 ((m.saddle ^ 2) a b)).symm
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_partitionFunction, coeff_partitionFunction,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_eq_zero fun l hl => ?_, zero_add]
    · have e0 : 2 * (k + 1) - 2 * k = 2 := by omega
      have e1 : 2 * (k + 1) - (2 * k + 1) = 1 := by omega
      have e2 : 2 * (k + 1) - (2 * k + 2) = 0 := by omega
      simp only [e0, e1, e2, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero,
        zero_ne_one, (OfNat.ofNat_ne_zero 2).symm, (OfNat.ofNat_ne_one 2).symm, if_false, zero_add,
        add_zero, hC, formalGaussianIntegral_interaction_pow]
      rw [Nat.factorial_succ (2 * k), mul_add 2 k 1, mul_one]
      have : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast at this ⊢
      field_simp
      ring
    · rw [mem_range] at hl
      rw [h0 _ _ _ (if_neg (by omega)) (if_neg (by omega)) (if_neg (by omega)), mul_zero]

/-- The propagator of a `1 × 1` model. -/
theorem propagator_one (m : CubicMatrixModel 1) (u v : Fin 1 × Fin 1) :
    m.propagator u v = (2 * m.saddle 0 0)⁻¹ := by
  have h := m.sum_hessian_mul_propagator u v
  rw [Fintype.sum_subsingleton _ u, if_pos (Subsingleton.elim _ _)] at h
  obtain rfl := Subsingleton.elim u (0, 0)
  have e : m.hessian (0, 0) (0, 0) = 2 * m.saddle 0 0 := by
    simp [hessian, two_mul]
  rw [e, Nat.cast_one, inv_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-- The interaction of a `1 × 1` model. -/
theorem interaction_one (m : CubicMatrixModel 1) : m.interaction =
    (m.shift : ℂ) • .X (0, 0) - (3⁻¹ : ℂ) • .X (0, 0) ^ 3 := by
  have h : ∀ n : ℕ, (Matrix.mvPolynomialX (Fin 1) (Fin 1) ℂ ^ n).trace = .X (0, 0) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp [Matrix.trace, Matrix.mul_apply]
  rw [interaction, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, h,
    ← pow_one (Matrix.mvPolynomialX _ _ _), h]
  simp

/-- The `1 × 1` model without shift: the coefficients of its partition function are, up to sign,
those of the asymptotic expansion of the Airy function. -/
theorem coeff_partitionFunction_one (m : CubicMatrixModel 1) (h : m.shift = 0) (k : ℕ) :
    PowerSeries.coeff k m.partitionFunction =
      ((6 * k).factorial : ℂ) / ((2 * k).factorial * (3 * k).factorial * 576 ^ k) *
        (m.saddle 0 0 ^ (3 * k))⁻¹ := by
  have e : m.interaction ^ (2 * k) = (9⁻¹ ^ k : ℂ) • .X (0, 0) ^ (2 * (3 * k)) := by
    rw [interaction_one, h, Complex.ofReal_zero, zero_smul, zero_sub, neg_pow, pow_mul (-1),
      neg_one_sq, one_pow, one_mul, smul_pow, ← pow_mul (MvPolynomial.X _),
      show 3 * (2 * k) = 2 * (3 * k) by ring, pow_mul (3⁻¹ : ℂ)]
    norm_num
  have h576 : (576 : ℂ) ^ k = 9 ^ k * 2 ^ (3 * k) * 2 ^ (3 * k) := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  rw [coeff_partitionFunction, e, map_smul, smul_eq_mul,
    formalGaussianIntegral_X_pow m.propagator_isSymm, propagator_one, h576, ← mul_assoc 2 3 k,
    show 2 * 3 = 6 from rfl]
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]
  ring

/-- The number `t₁ = (1/N) Tr Λ⁻¹` is real. -/
theorem ofReal_kontsevichShift {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℂ} (hΛ : Λ.IsHermitian) :
    (kontsevichShift Λ : ℂ) = (N : ℂ)⁻¹ * (Λ⁻¹).trace := by
  have h : star (Λ⁻¹).trace = (Λ⁻¹).trace := by
    rw [← Matrix.trace_conjTranspose, hΛ.inv.eq]
  refine (Complex.conj_eq_iff_re.1 ?_)
  rw [map_mul, map_inv₀, Complex.conj_natCast]
  exact congrArg ((N : ℂ)⁻¹ * ·) h

/-- The first coefficient of the Kontsevich integral of a `1 × 1` matrix `λ`: `5 / (48 λ³)`. -/
theorem coeff_one_partitionFunction_kontsevichModel (Λ : Matrix (Fin 1) (Fin 1) ℂ)
    (hΛ : Λ.IsHermitian) (h : ∀ A : Matrix (Fin 1) (Fin 1) ℂ, Λ * A + A * Λ = 0 → A = 0) :
    PowerSeries.coeff 1 (kontsevichModel Λ hΛ h).partitionFunction = 5 / (48 * Λ 0 0 ^ 3) := by
  set m := kontsevichModel Λ hΛ h with hm
  have hl : Λ 0 0 ≠ 0 := fun h0 => by
    have := congrFun₂ (h 1 (by ext i j; fin_cases i; fin_cases j; simp [h0])) 0 0
    simp at this
  have ht : (m.shift : ℂ) = (Λ 0 0)⁻¹ := by
    rw [hm, kontsevichModel, ofReal_kontsevichShift hΛ]
    simp [Matrix.trace]
  have e : m.interaction ^ 2 = (m.shift ^ 2 : ℂ) • .X (0, 0) ^ (2 * 1) +
      ((-(2 / 3) * m.shift : ℂ) • .X (0, 0) ^ (2 * 2) + (9⁻¹ : ℂ) • .X (0, 0) ^ (2 * 3)) := by
    rw [interaction_one, show (-(2 / 3) * m.shift : ℂ) = -(2 * 3⁻¹ * m.shift) by ring,
      show (9⁻¹ : ℂ) = 3⁻¹ * 3⁻¹ by norm_num]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_neg, map_pow, map_ofNat]
    ring
  rw [coeff_partitionFunction, mul_one, e, map_add, map_add,
    map_smul, smul_eq_mul, map_smul, smul_eq_mul, map_smul, smul_eq_mul,
    formalGaussianIntegral_X_pow m.propagator_isSymm,
    formalGaussianIntegral_X_pow m.propagator_isSymm,
    formalGaussianIntegral_X_pow m.propagator_isSymm, propagator_one, ht]
  have : m.saddle = Λ := rfl
  rw [this]
  simp [Nat.factorial]
  field_simp
  norm_num

/-- To first order the average `⟨M_aa⟩` for a diagonal matrix `Λ` is `-x(-λ_a)`, where `x(z)` is the
first coordinate of the rational parametrisation of the classical curve. -/
theorem coeff_one_expectation_kontsevichModel {N : ℕ} (l : Fin N → ℝ)
    (hΛ : (Matrix.diagonal fun a => (l a : ℂ)).IsHermitian)
    (h : ∀ A : Matrix (Fin N) (Fin N) ℂ, Matrix.diagonal (fun a => (l a : ℂ)) * A +
      A * Matrix.diagonal (fun a => (l a : ℂ)) = 0 → A = 0) (a : Fin N) :
    l a + PowerSeries.coeff 1 ((kontsevichModel _ hΛ h).expectation (MvPowerSeries.X (a, a))) =
        -(kontsevichParametrization (Matrix.diagonal fun a => (l a : ℂ)) (-l a)).1 := by
  set m := kontsevichModel _ hΛ h with hm
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos a).ne'
  have hH : ∀ c d, m.hessian (c, d) = Pi.single (c, d) ((l c : ℂ) + l d) := by
    intro c d
    ext ⟨c', d'⟩
    have hs : m.saddle = Matrix.diagonal fun a => (l a : ℂ) := rfl
    rw [Pi.single_apply, hessian, hs, Matrix.diagonal_transpose]
    by_cases h1 : c = c' <;> by_cases h2 : d = d' <;> simp [h1, h2, eq_comm]
  have hl : ∀ c d, (l c : ℂ) + l d ≠ 0 := by
    intro c d h0
    have := m.sum_hessian_mul_propagator (c, d) (d, c)
    rw [hH, h0, Pi.single_zero] at this
    simp at this
    exact hN this.symm
  have hG : ∀ c, m.propagator (a, c) (c, a) = (N : ℂ)⁻¹ * ((l a : ℂ) + l c)⁻¹ := by
    intro c
    have := m.sum_hessian_mul_propagator (a, c) (c, a)
    rw [hH] at this
    simp [Pi.single_apply] at this
    have := hl a c
    field_simp at *
    linear_combination this
  have h0 : PowerSeries.coeff 0 (m.formalIntegral (MvPowerSeries.X (a, a))) = 0 := by
    rw [← MvPolynomial.coe_X, coeff_formalIntegral_coe]
    simp [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℂ (a, a))]
  have h1 : PowerSeries.coeff 1 (m.formalIntegral (MvPowerSeries.X (a, a))) =
      formalGaussianIntegral m.propagator (m.interaction * .X (a, a)) := by
    rw [← MvPolynomial.coe_X, coeff_formalIntegral_coe]
    simp [sum_range_succ,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℂ (a, a))]
  have h2 := m.formalGaussianIntegral_interaction_pow a a 0
  have h3 : formalGaussianIntegral m.propagator
      ((Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ 2) a a) =
      ∑ c, (N : ℂ)⁻¹ * ((l a : ℂ) + l c)⁻¹ := by
    rw [pow_two, Matrix.mul_apply, map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [Matrix.mvPolynomialX_apply, Matrix.mvPolynomialX_apply,
      formalGaussianIntegral_X_mul m.propagator_isSymm, sum_eq_single (c, a), hG]
    · simp [formalGaussianIntegral_one]
    · intro u _ hu
      rw [MvPolynomial.pderiv_X_of_ne hu.symm, map_zero, mul_zero]
    · simp
  have h4 : ∑ u, m.hessian (a, a) u • MvPolynomial.X (R := ℂ) u =
      ((l a : ℂ) + l a) • MvPolynomial.X (a, a) := by
    rw [hH, sum_eq_single (a, a)] <;> simp +contextual
  rw [h4, mul_smul_comm, map_smul, smul_eq_mul, pow_zero, one_mul, h3,
    formalGaussianIntegral_one] at h2
  have hE : PowerSeries.coeff 1 (m.expectation (MvPowerSeries.X (a, a))) =
      formalGaussianIntegral m.propagator (m.interaction * .X (a, a)) := by
    rw [CubicMatrixModel.expectation, PowerSeries.coeff_mul, Nat.antidiagonal_succ]
    simp [h0, h1, constantCoeff_partitionFunction]
  have hd : ∀ v : Fin N → ℂ, (∀ c, v c ≠ 0) →
      (Matrix.diagonal v)⁻¹ = Matrix.diagonal fun c => (v c)⁻¹ := fun v hv =>
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun c => mul_inv_cancel₀ (hv c))
  have hl0 : ∀ c, (l c : ℂ) ≠ 0 := fun c h0 => hl c c (by rw [h0, add_zero])
  have ht : (m.shift : ℂ) = ∑ c, (N : ℂ)⁻¹ * (l c : ℂ)⁻¹ := by
    rw [hm, kontsevichModel, ofReal_kontsevichShift hΛ, hd _ hl0, Matrix.trace_diagonal, mul_sum]
  have hx : (kontsevichParametrization (Matrix.diagonal fun a => (l a : ℂ)) (-l a)).1 =
      -l a - ∑ c, (2 * N : ℂ)⁻¹ * (((l a : ℂ) + l c)⁻¹ * (l c : ℂ)⁻¹) := by
    have e : (-l a : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal (fun a => (l a : ℂ)) =
        Matrix.diagonal fun c => -((l a : ℂ) + l c) := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      exact congrArg _ (funext fun c => by ring)
    rw [kontsevichParametrization, e, hd _ hl0, hd _ fun c => neg_ne_zero.2 (hl a c),
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, mul_sum, sub_eq_add_neg,
      ← sum_neg_distrib]
    simp only [inv_neg, neg_mul, mul_neg]
  have h5 : 2 * (l a : ℂ) * formalGaussianIntegral m.propagator (m.interaction * .X (a, a)) =
      2 * l a * ∑ c, (2 * N : ℂ)⁻¹ * (((l a : ℂ) + l c)⁻¹ * (l c : ℂ)⁻¹) := by
    simp only [zero_add, pow_one, Nat.cast_zero, one_mul, mul_one, Matrix.one_apply_eq, ht] at h2
    rw [two_mul, h2, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have := hl a c
    have := hl0 c
    field_simp
    ring
  rw [hE, hx, mul_left_cancel₀ (mul_ne_zero two_ne_zero (hl0 a)) h5]
  ring

/-- The partition function of the Kontsevich integral is not zero: the formal integral exists. -/
theorem partitionFunction_kontsevichModel_ne_zero {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℂ)
    (hΛ : Λ.IsHermitian) (h : ∀ A : Matrix (Fin N) (Fin N) ℂ, Λ * A + A * Λ = 0 → A = 0) :
    (kontsevichModel Λ hΛ h).partitionFunction ≠ 0 := fun h0 => by
  have := constantCoeff_partitionFunction (kontsevichModel Λ hΛ h)
  rw [h0, map_zero] at this
  exact zero_ne_one this

end CubicMatrixModel

end ComplementaryLemmas

end
