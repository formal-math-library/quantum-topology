/-
The Jacobian of the equations of a surface group at a representation with a non-commuting handle.
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.FourthEntry
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Jacobian of the surface equations

The representations of the surface group of genus `g` in `SL₂` are the zeros of the `2 g + 3`
polynomials `CharacterVariety.surfaceEquations k g` in the entries of `2 g` matrices.  At a zero
`x` one of whose handles `(A, B)` does not commute, the Jacobian of these equations is surjective.

The derivative of a polynomial in a direction `v` is a linear form satisfying the Leibniz rule, so
the derivative of the relator `W = ∏ⱼ [Aⱼ, Bⱼ]` in a direction which moves only the handle `i` is
`P · d[A, B] · Q`, where `P [A, B] Q = W = 1` at `x`.  A linear combination of the derivatives of
the equations which vanishes in the directions moving `A` and in those moving `B` gives a matrix
commuting with `A` and with `B`; since `A` and `B` do not commute it is a scalar, and the
coefficients of the three entries of the relator vanish.  The coefficients of the determinants then
vanish too, as the derivative of `det` at `A` in the direction `A` is `2`.

## Main definitions

* `CharacterVariety.dirDeriv x v`: the derivative of polynomials at the point `x` in the direction
  `v`, as a linear form.

## Main results

* `CharacterVariety.relatorMatrix_surfaceRelator`: the matrix of the surface relator is the
  product of the commutators of the handles.
* `CharacterVariety.eq_zero_of_forall_sum_mul_dirDeriv_surfaceEquations`: the rows of the Jacobian
  are linearly independent at a representation with a non-commuting handle.
* `CharacterVariety.surjective_jacobian_surfaceEquations`: the Jacobian is surjective there.
-/

namespace CharacterVariety

open Matrix

open Surface (surfaceRelator)

section TwoByTwo

variable {K : Type*}

/-- The adjugate of a `2 × 2` matrix `M` is `tr M - M`. -/
theorem adjugate_eq_trace_smul_one_sub [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    M.adjugate = M.trace • (1 : Matrix (Fin 2) (Fin 2) K) - M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two]

/-- The adjugate is self-adjoint for the form `tr (M V)` on `2 × 2` matrices. -/
theorem trace_mul_adjugate_eq [CommRing K] (M V : Matrix (Fin 2) (Fin 2) K) :
    (M * V.adjugate).trace = (M.adjugate * V).trace := by
  simp only [trace_fin_two, adjugate_fin_two, mul_apply, Fin.sum_univ_two]
  simp
  ring

/-- A `2 × 2` matrix over a field which commutes with two matrices that do not commute with each
other is a scalar matrix. -/
theorem eq_smul_one_of_commute_of_ne [Field K] {T a b : Matrix (Fin 2) (Fin 2) K}
    (ha : T * a = a * T) (hb : T * b = b * T) (hab : a * b ≠ b * a) :
    T = T 0 0 • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have ha00 := congrFun (congrFun ha 0) 0
  have ha01 := congrFun (congrFun ha 0) 1
  have ha10 := congrFun (congrFun ha 1) 0
  have hb00 := congrFun (congrFun hb 0) 0
  have hb01 := congrFun (congrFun hb 0) 1
  have hb10 := congrFun (congrFun hb 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at ha00 ha01 ha10 hb00 hb01 hb10
  by_contra hT
  apply hab
  have key : ∀ z : K, z ≠ 0 → z * (a 0 1 * b 1 0 - b 0 1 * a 1 0) = 0 →
      z * (b 0 1 * (a 0 0 - a 1 1) - a 0 1 * (b 0 0 - b 1 1)) = 0 →
      z * (a 1 0 * (b 0 0 - b 1 1) - b 1 0 * (a 0 0 - a 1 1)) = 0 → a * b = b * a := by
    intro z hz h1 h2 h3
    have h1' := (mul_eq_zero.mp h1).resolve_left hz
    have h2' := (mul_eq_zero.mp h2).resolve_left hz
    have h3' := (mul_eq_zero.mp h3).resolve_left hz
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [mul_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, Fin.isValue]
    · linear_combination h1'
    · linear_combination h2'
    · linear_combination h3'
    · linear_combination -h1'
  by_cases h01 : T 0 1 = 0
  · by_cases h10 : T 1 0 = 0
    · have hd : T 0 0 - T 1 1 ≠ 0 := by
        intro hd
        apply hT
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10]
        linear_combination -hd
      refine key _ hd ?_ ?_ ?_
      · linear_combination b 1 0 * ha01 + b 0 1 * ha10 + (a 0 0 - a 1 1) * hb00
      · linear_combination -(b 0 0 - b 1 1) * ha01 + (a 0 0 - a 1 1) * hb01
      · linear_combination -(b 0 0 - b 1 1) * ha10 + (a 0 0 - a 1 1) * hb10
    · refine key _ h10 ?_ ?_ ?_
      · linear_combination -b 1 0 * ha00 + a 1 0 * hb00
      · linear_combination (b 0 0 - b 1 1) * ha00 + b 0 1 * ha10 + a 1 0 * hb01
      · linear_combination -b 1 0 * ha10 + a 1 0 * hb10
  · refine key _ h01 ?_ ?_ ?_
    · linear_combination -b 0 1 * ha00 + a 0 1 * hb00
    · linear_combination -b 0 1 * ha01 + a 0 1 * hb01
    · linear_combination (b 0 0 - b 1 1) * ha00 + b 1 0 * ha01 + a 0 1 * hb10

/-- The linear algebra behind the surjectivity of the Jacobian.  Let `a`, `b` be matrices of
determinant `1` which do not commute, with `p [a, b] q = 1`.  If a linear form `tr (Z ·)` on the
derivative of `p [a, b] q` in the directions `V` of `a`, corrected by a multiple of the derivative
of `det a`, vanishes, and likewise for `b`, and the entry `Z 1 1` is zero, then `Z = 0`. -/
theorem eq_zero_of_forall_trace_commutator_derivative [Field K] (h2 : (2 : K) ≠ 0)
    {a b p q Z : Matrix (Fin 2) (Fin 2) K} (ha : a.det = 1) (hb : b.det = 1)
    (hpq : p * (a * b * a.adjugate * b.adjugate) * q = 1) (hab : a * b ≠ b * a)
    (hZ : Z 1 1 = 0) (cA cB : K)
    (hA : ∀ V : Matrix (Fin 2) (Fin 2) K, cA * (a.adjugate * V).trace +
      (Z * (p * (V * b * a.adjugate * b.adjugate + a * b * V.adjugate * b.adjugate) * q)).trace
        = 0)
    (hB : ∀ V : Matrix (Fin 2) (Fin 2) K, cB * (b.adjugate * V).trace +
      (Z * (p * (a * V * a.adjugate * b.adjugate + a * b * a.adjugate * V.adjugate) * q)).trace
        = 0) :
    Z = 0 := by
  have haa : a * a.adjugate = 1 := by rw [mul_adjugate, ha, one_smul]
  have haa' : a.adjugate * a = 1 := by rw [adjugate_mul, ha, one_smul]
  have hbb : b * b.adjugate = 1 := by rw [mul_adjugate, hb, one_smul]
  have hbb' : b.adjugate * b = 1 := by rw [adjugate_mul, hb, one_smul]
  have adj_a' : a.adjugate.adjugate = a := by
    rw [adjugate_adjugate _ (by simp), ha]; simp
  have adj_b' : b.adjugate.adjugate = b := by
    rw [adjugate_adjugate _ (by simp), hb]; simp
  obtain ⟨a', ha'⟩ : ∃ a', a.adjugate = a' := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b.adjugate = b' := ⟨_, rfl⟩
  simp only [ha', hb'] at hpq hA hB haa haa' hbb hbb' adj_a' adj_b'
  have c1 : ∀ M : Matrix (Fin 2) (Fin 2) K, a * (a' * M) = M := fun M => by
    rw [← Matrix.mul_assoc, haa, Matrix.one_mul]
  have c2 : ∀ M : Matrix (Fin 2) (Fin 2) K, a' * (a * M) = M := fun M => by
    rw [← Matrix.mul_assoc, haa', Matrix.one_mul]
  have c3 : ∀ M : Matrix (Fin 2) (Fin 2) K, b * (b' * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hbb, Matrix.one_mul]
  have c4 : ∀ M : Matrix (Fin 2) (Fin 2) K, b' * (b * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hbb', Matrix.one_mul]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q * Z * p := ⟨_, rfl⟩
  -- the two matrix equations
  have hNA : cA • a' + b * a' * b' * Y + b' * a' * Y.adjugate * b = 0 := by
    refine ext_iff_trace_mul_right.mpr fun V => ?_
    have T1 : (Z * (p * (V * b * a' * b') * q)).trace = (b * a' * b' * Y * V).trace := by
      rw [show Z * (p * (V * b * a' * b') * q) = (Z * p * V) * (b * a' * b' * q) by
        simp only [Matrix.mul_assoc], trace_mul_comm, hY]
      simp only [Matrix.mul_assoc]
    have T2 : (Z * (p * (a * b * V.adjugate * b') * q)).trace =
        (b' * a' * Y.adjugate * b * V).trace := by
      rw [show Z * (p * (a * b * V.adjugate * b') * q) = (Z * p * a * b * V.adjugate) * (b' * q) by
        simp only [Matrix.mul_assoc], trace_mul_comm,
        show b' * q * (Z * p * a * b * V.adjugate) = (b' * Y * a * b) * V.adjugate by
          simp only [hY, Matrix.mul_assoc], trace_mul_adjugate_eq]
      simp only [adjugate_mul_distrib, ha', hb', adj_b', Matrix.mul_assoc]
    have hsplit : (Z * (p * (V * b * a' * b' + a * b * V.adjugate * b') * q)).trace =
        (Z * (p * (V * b * a' * b') * q)).trace +
          (Z * (p * (a * b * V.adjugate * b') * q)).trace := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, trace_add]
    rw [Matrix.zero_mul, trace_zero, ← hA V, hsplit, T1, T2]
    simp only [Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have hNB : cB • b' + a' * b' * Y * a + a * b' * a' * Y.adjugate = 0 := by
    refine ext_iff_trace_mul_right.mpr fun V => ?_
    have T1 : (Z * (p * (a * V * a' * b') * q)).trace = (a' * b' * Y * a * V).trace := by
      rw [show Z * (p * (a * V * a' * b') * q) = (Z * p * a * V) * (a' * b' * q) by
        simp only [Matrix.mul_assoc], trace_mul_comm, hY]
      simp only [Matrix.mul_assoc]
    have T2 : (Z * (p * (a * b * a' * V.adjugate) * q)).trace =
        (a * b' * a' * Y.adjugate * V).trace := by
      rw [show Z * (p * (a * b * a' * V.adjugate) * q) = (Z * p * a * b * a' * V.adjugate) * q by
        simp only [Matrix.mul_assoc], trace_mul_comm,
        show q * (Z * p * a * b * a' * V.adjugate) = (Y * a * b * a') * V.adjugate by
          simp only [hY, Matrix.mul_assoc], trace_mul_adjugate_eq]
      simp only [adjugate_mul_distrib, ha', hb', adj_a', Matrix.mul_assoc]
    have hsplit : (Z * (p * (a * V * a' * b' + a * b * a' * V.adjugate) * q)).trace =
        (Z * (p * (a * V * a' * b') * q)).trace +
          (Z * (p * (a * b * a' * V.adjugate) * q)).trace := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, trace_add]
    rw [Matrix.zero_mul, trace_zero, ← hB V, hsplit, T1, T2]
    simp only [Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  -- the matrix `T` which commutes with `a` and `b`
  obtain ⟨U, hU⟩ : ∃ U, U = a' * b' * Y * a := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = U * b := ⟨_, rfl⟩
  have hUadj : U.adjugate = a' * Y.adjugate * b * a := by
    simp only [hU, adjugate_mul_distrib, ha', adj_a', adj_b', Matrix.mul_assoc]
  have hTadj : T.adjugate = b' * U.adjugate := by rw [hT, adjugate_mul_distrib, hb']
  have hI : cA • (1 : Matrix (Fin 2) (Fin 2) K) + b * U + (T.trace • 1 - T) = 0 := by
    have h := congrArg (· * a) hNA
    simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.smul_mul, haa'] at h
    rw [← adjugate_eq_trace_smul_one_sub, hTadj, hUadj, hU, ← h]
    simp only [Matrix.mul_assoc]
  have hII : cB • (1 : Matrix (Fin 2) (Fin 2) K) + T + a * (T.trace • 1 - T) * a' = 0 := by
    have h := congrArg (· * b) hNB
    simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.smul_mul, hbb'] at h
    rw [← adjugate_eq_trace_smul_one_sub, hTadj, hUadj, hT, hU, ← h]
    simp only [Matrix.mul_assoc, haa, Matrix.mul_one]
  have trI : cA + T.trace = 0 := by
    have h := congrArg Matrix.trace hI
    rw [trace_add, trace_add, trace_sub, trace_smul, trace_smul, trace_one, trace_mul_comm, ← hT,
      trace_zero] at h
    simp only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * (cA + T.trace) = 0)).resolve_left h2
  have hbU : b * U = T := by
    have h : b * U - T = -(cA + T.trace) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [neg_smul, add_smul, ← sub_eq_zero, ← hI]; abel
    rw [trI, neg_zero, zero_smul, sub_eq_zero] at h
    exact h
  have hconj : a * (T.trace • (1 : Matrix (Fin 2) (Fin 2) K) - T) * a' =
      T.trace • 1 - a * T * a' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, haa]
  have trII : cB + T.trace = 0 := by
    have h := congrArg Matrix.trace hII
    rw [hconj, trace_add, trace_add, trace_sub, trace_smul, trace_smul, trace_one,
      trace_mul_comm, ← Matrix.mul_assoc, haa', Matrix.one_mul, trace_zero] at h
    simp only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * (cB + T.trace) = 0)).resolve_left h2
  have hTa : T * a = a * T := by
    have h : T - a * T * a' = -(cB + T.trace) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [neg_smul, add_smul, ← sub_eq_zero, ← hII, hconj]; abel
    rw [trII, neg_zero, zero_smul, sub_eq_zero] at h
    calc T * a = a * T * a' * a := by rw [← h]
      _ = a * T := by rw [Matrix.mul_assoc, haa', Matrix.mul_one]
  have hTb : T * b = b * T := by
    rw [hT, ← Matrix.mul_assoc b, hbU, hT]
  have hscal := eq_smul_one_of_commute_of_ne hTa hTb hab
  obtain ⟨t, ht⟩ : ∃ t, t = T 0 0 := ⟨_, rfl⟩
  rw [← ht] at hscal
  have hYt : Y = t • (b * a * b' * a') := by
    have hUT : U = T * b' := by rw [hT, Matrix.mul_assoc, hbb, Matrix.mul_one]
    calc Y = b * a * U * a' := by simp only [hU, Matrix.mul_assoc, c1, c3, haa, Matrix.mul_one]
      _ = t • (b * a * b' * a') := by
        rw [hUT, hscal]
        simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
  have hZt : Z = t • (1 : Matrix (Fin 2) (Fin 2) K) := by
    calc Z = (p * (a * b * a' * b') * q) * Z * (p * (a * b * a' * b') * q) := by
          rw [hpq, Matrix.one_mul, Matrix.mul_one]
      _ = p * (a * b * a' * b') * Y * ((a * b * a' * b') * q) := by
          simp only [hY, Matrix.mul_assoc]
      _ = t • (p * (a * b * a' * b') * q) := by
          rw [hYt]
          simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, c2, c3, c4]
      _ = t • 1 := by rw [hpq]
  have ht0 : t = 0 := by
    have h := congrFun (congrFun hZt 1) 1
    rw [hZ] at h
    simpa using h.symm
  rw [hZt, ht0, zero_smul]

end TwoByTwo

section DirDeriv

variable {k : Type*} [CommRing k] {σ : Type*} [Fintype σ]

/-- The derivative of a polynomial at the point `x` in the direction `v`. -/
noncomputable def dirDeriv (x v : σ → k) : MvPolynomial σ k →ₗ[k] k where
  toFun F := ∑ j, v j * MvPolynomial.eval x (MvPolynomial.pderiv j F)
  map_add' F G := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c F := by simp [Finset.mul_sum, mul_left_comm, MvPolynomial.smul_eval]

/-- The directional derivative is the sum of the partial derivatives at `x` weighted by `v`. -/
theorem dirDeriv_apply (x v : σ → k) (F : MvPolynomial σ k) :
    dirDeriv x v F = ∑ j, v j * MvPolynomial.eval x (MvPolynomial.pderiv j F) :=
  rfl

/-- The Leibniz rule for the directional derivative. -/
theorem dirDeriv_mul (x v : σ → k) (F G : MvPolynomial σ k) :
    dirDeriv x v (F * G) =
      MvPolynomial.eval x F * dirDeriv x v G + dirDeriv x v F * MvPolynomial.eval x G := by
  simp only [dirDeriv_apply, MvPolynomial.pderiv_mul, map_add, map_mul, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The derivative of a variable is the coordinate of the direction. -/
theorem dirDeriv_X (x v : σ → k) (j : σ) : dirDeriv x v (MvPolynomial.X j) = v j := by
  classical
  simp [dirDeriv_apply, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]

/-- The derivative of the constant `1` vanishes. -/
theorem dirDeriv_one (x v : σ → k) : dirDeriv x v 1 = 0 := by
  simp [dirDeriv_apply]

variable {n : Type*} [Fintype n]

/-- The Leibniz rule for the directional derivative of a product of matrices. -/
theorem map_dirDeriv_mul (x v : σ → k) (M N : Matrix n n (MvPolynomial σ k)) :
    (M * N).map (dirDeriv x v) = M.map (MvPolynomial.eval x) * N.map (dirDeriv x v) +
      M.map (dirDeriv x v) * N.map (MvPolynomial.eval x) := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, dirDeriv_mul, Finset.sum_add_distrib]

omit [Fintype n] in
/-- The derivative of the identity matrix vanishes. -/
theorem map_dirDeriv_one [DecidableEq n] (x v : σ → k) :
    (1 : Matrix n n (MvPolynomial σ k)).map (dirDeriv x v) = 0 := by
  ext i j
  simp [one_apply, apply_ite, dirDeriv_one]

/-- The adjugate of a `2 × 2` matrix is linear in the matrix, so it commutes with derivatives. -/
theorem map_dirDeriv_adjugate (x v : σ → k) (M : Matrix (Fin 2) (Fin 2) (MvPolynomial σ k)) :
    M.adjugate.map (dirDeriv x v) = (M.map (dirDeriv x v)).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

/-- The derivative of a product of matrices with vanishing derivatives vanishes. -/
theorem map_dirDeriv_list_prod_eq_zero [DecidableEq n] (x v : σ → k)
    (L : List (Matrix n n (MvPolynomial σ k))) (h : ∀ M ∈ L, M.map (dirDeriv x v) = 0) :
    L.prod.map (dirDeriv x v) = 0 := by
  induction L with
  | nil => simpa using map_dirDeriv_one x v
  | cons M L ih =>
    rw [List.prod_cons, map_dirDeriv_mul, h M List.mem_cons_self,
      ih fun N hN => h N (List.mem_cons_of_mem _ hN)]
    simp

/-- The derivative of a product of matrices all of whose factors but one have vanishing
derivatives. -/
theorem map_dirDeriv_list_prod_append_cons [DecidableEq n] (x v : σ → k)
    (L₁ L₂ : List (Matrix n n (MvPolynomial σ k))) (M : Matrix n n (MvPolynomial σ k))
    (h₁ : ∀ N ∈ L₁, N.map (dirDeriv x v) = 0) (h₂ : ∀ N ∈ L₂, N.map (dirDeriv x v) = 0) :
    (L₁ ++ M :: L₂).prod.map (dirDeriv x v) =
      L₁.prod.map (MvPolynomial.eval x) * M.map (dirDeriv x v) *
        L₂.prod.map (MvPolynomial.eval x) := by
  rw [List.prod_append, List.prod_cons, map_dirDeriv_mul, map_dirDeriv_mul,
    map_dirDeriv_list_prod_eq_zero x v L₁ h₁, map_dirDeriv_list_prod_eq_zero x v L₂ h₂]
  simp [Matrix.mul_assoc]

end DirDeriv

section Generators

variable {k : Type*} [CommRing k] {α : Type*}

/-- Evaluation at a point commutes with the adjugate. -/
theorem map_eval_adjugate {σ : Type*} (x : σ → k)
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial σ k)) :
    M.adjugate.map (MvPolynomial.eval x) = (M.map (MvPolynomial.eval x)).adjugate :=
  (MvPolynomial.eval x).map_adjugate M

/-- The value of the generic matrix of a generator at the point `x`. -/
theorem map_eval_generatorMatrix (x : α × Fin 2 × Fin 2 → k) (a : α) :
    (generatorMatrix k a).map (MvPolynomial.eval x) = pointMatrix x a := by
  ext i j
  simp [generatorMatrix, pointMatrix]

/-- The derivative of the generic matrix of a generator is the matrix of the direction. -/
theorem map_dirDeriv_generatorMatrix [Fintype α] (x v : α × Fin 2 × Fin 2 → k) (a : α) :
    (generatorMatrix k a).map (dirDeriv x v) = pointMatrix v a := by
  ext i j
  simp [generatorMatrix, pointMatrix, dirDeriv_X]

/-- The derivative of the equation of the determinant of a generator. -/
theorem dirDeriv_det_generatorMatrix_sub_one [Fintype α] (x v : α × Fin 2 × Fin 2 → k) (a : α) :
    dirDeriv x v ((generatorMatrix k a).det - 1) =
      ((pointMatrix x a).adjugate * pointMatrix v a).trace := by
  simp only [det_fin_two, map_sub, dirDeriv_mul, dirDeriv_one, generatorMatrix, of_apply,
    dirDeriv_X, MvPolynomial.eval_X, trace_fin_two, adjugate_fin_two, mul_apply, Fin.sum_univ_two,
    pointMatrix]
  simp
  ring

end Generators

section Relator

/-- The reduced word of the surface relator: the four letters of each handle in turn. -/
theorem toWord_surfaceRelator (g : ℕ) :
    (surfaceRelator g).toWord = (List.ofFn fun i : Fin g =>
      [((Sum.inl i : Fin g ⊕ Fin g), true), (Sum.inr i, true), (Sum.inl i, false),
        (Sum.inr i, false)]).flatten := by
  have hmk : surfaceRelator g = FreeGroup.mk (List.ofFn fun i : Fin g =>
      [((Sum.inl i : Fin g ⊕ Fin g), true), (Sum.inr i, true), (Sum.inl i, false),
        (Sum.inr i, false)]).flatten := by
    unfold surfaceRelator
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    induction List.finRange g with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.flatten_cons, ← FreeGroup.mul_mk]
      rfl
  have key : ∀ l : List (Fin g),
      FreeGroup.IsReduced (l.map fun i : Fin g =>
        [((Sum.inl i : Fin g ⊕ Fin g), true), (Sum.inr i, true), (Sum.inl i, false),
          (Sum.inr i, false)]).flatten ∧
      ∀ z : (Fin g ⊕ Fin g) × Bool, (∃ j, z.1 = Sum.inr j) →
        FreeGroup.IsReduced (z :: (l.map fun i : Fin g =>
          [((Sum.inl i : Fin g ⊕ Fin g), true), (Sum.inr i, true), (Sum.inl i, false),
            (Sum.inr i, false)]).flatten) := by
    intro l
    induction l with
    | nil => exact ⟨FreeGroup.IsReduced.nil, fun z _ => FreeGroup.IsReduced.singleton⟩
    | cons i l ih =>
      have h4 := ih.2 (Sum.inr i, false) ⟨i, rfl⟩
      refine ⟨?_, fun z hz => ?_⟩
      · simpa using h4
      · obtain ⟨j, hj⟩ := hz
        simpa [hj] using h4
  rw [hmk, FreeGroup.toWord_mk, List.ofFn_eq_map]
  exact (key _).1.reduce_eq

/-- The matrix of the surface relator is the product of the commutators of the handles, the
inverses being read as adjugates. -/
theorem relatorMatrix_surfaceRelator (k : Type*) [CommRing k] (g : ℕ) :
    relatorMatrix k (surfaceRelator g) = (List.ofFn fun i : Fin g =>
      generatorMatrix k (Sum.inl i : Fin g ⊕ Fin g) * generatorMatrix k (Sum.inr i) *
        (generatorMatrix k (Sum.inl i)).adjugate *
        (generatorMatrix k (Sum.inr i)).adjugate).prod := by
  rw [relatorMatrix, toWord_surfaceRelator, List.ofFn_eq_map, List.ofFn_eq_map]
  induction List.finRange g with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append, List.prod_append, ih, List.map_cons,
      List.prod_cons]
    simp [Matrix.mul_assoc]

end Relator

section Jacobian

variable {k : Type*} {g : ℕ}

/-- The value at a point of the commutator of the generic matrices of a handle. -/
theorem map_eval_commutator [CommRing k] (x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k) (i : Fin g) :
    (generatorMatrix k (Sum.inl i : Fin g ⊕ Fin g) * generatorMatrix k (Sum.inr i) *
        (generatorMatrix k (Sum.inl i)).adjugate *
        (generatorMatrix k (Sum.inr i)).adjugate).map (MvPolynomial.eval x) =
      pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) *
        (pointMatrix x (Sum.inl i)).adjugate * (pointMatrix x (Sum.inr i)).adjugate := by
  simp only [Matrix.map_mul, map_eval_adjugate, map_eval_generatorMatrix]

/-- The derivative of the commutator of the generic matrices of a handle. -/
theorem map_dirDeriv_commutator [CommRing k] (x v : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k)
    (i : Fin g) :
    (generatorMatrix k (Sum.inl i : Fin g ⊕ Fin g) * generatorMatrix k (Sum.inr i) *
        (generatorMatrix k (Sum.inl i)).adjugate *
        (generatorMatrix k (Sum.inr i)).adjugate).map (dirDeriv x v) =
      pointMatrix v (Sum.inl i) * pointMatrix x (Sum.inr i) *
          (pointMatrix x (Sum.inl i)).adjugate * (pointMatrix x (Sum.inr i)).adjugate +
        pointMatrix x (Sum.inl i) * pointMatrix v (Sum.inr i) *
          (pointMatrix x (Sum.inl i)).adjugate * (pointMatrix x (Sum.inr i)).adjugate +
        pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) *
          (pointMatrix v (Sum.inl i)).adjugate * (pointMatrix x (Sum.inr i)).adjugate +
        pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) *
          (pointMatrix x (Sum.inl i)).adjugate * (pointMatrix v (Sum.inr i)).adjugate := by
  simp only [map_dirDeriv_mul, Matrix.map_mul, map_eval_adjugate, map_dirDeriv_adjugate,
    map_eval_generatorMatrix, map_dirDeriv_generatorMatrix, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- The rows of the Jacobian of the surface equations at a representation with a non-commuting
handle are linearly independent: a linear combination of the derivatives of the equations which
vanishes in all directions has zero coefficients. -/
theorem eq_zero_of_forall_sum_mul_dirDeriv_surfaceEquations [Field k] (h2 : (2 : k) ≠ 0)
    (x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k)
    (hx : ∀ i, MvPolynomial.eval x (surfaceEquations k g i) = 0)
    (hnc : ∃ i : Fin g, pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) ≠
      pointMatrix x (Sum.inr i) * pointMatrix x (Sum.inl i))
    (c : (Fin g ⊕ Fin g) ⊕ Fin 3 → k)
    (h : ∀ v, ∑ i, c i * dirDeriv x v (surfaceEquations k g i) = 0) : c = 0 := by
  classical
  -- the matrices of the point have determinant `1`
  have hdetE : ∀ a, MvPolynomial.eval x (generatorMatrix k a).det = 1 := by
    intro a
    have := hx (Sum.inl a)
    simpa only [surfaceEquations, Sum.elim_inl, map_sub, map_one, sub_eq_zero] using this
  have hdet : ∀ a, (pointMatrix x a).det = 1 := by
    intro a
    rw [← map_eval_generatorMatrix, ← hdetE a]
    exact ((MvPolynomial.eval x).map_det _).symm
  -- the relator is the identity at the point
  have hW1 : (relatorMatrix k (surfaceRelator g)).map (MvPolynomial.eval x) = 1 := by
    have hd : ((relatorMatrix k (surfaceRelator g)).map (MvPolynomial.eval x)).det = 1 := by
      have := (MvPolynomial.eval x).map_det (relatorMatrix k (surfaceRelator g))
      rw [RingHom.mapMatrix_apply] at this
      rw [← this, det_relatorMatrix, map_list_prod, List.map_map]
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
      exact hdetE p.1
    have h00 := hx (Sum.inr 0)
    have h01 := hx (Sum.inr 1)
    have h10 := hx (Sum.inr 2)
    simp [surfaceEquations, sub_eq_zero] at h00 h01 h10
    rw [det_fin_two] at hd
    simp only [map_apply, h00, h01, h10, one_mul, mul_zero, sub_zero] at hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, hd]
  -- the combination of the derivatives in terms of matrices
  have hsum : ∀ v, ∑ a, c (Sum.inl a) * ((pointMatrix x a).adjugate * pointMatrix v a).trace +
      (!![c (Sum.inr 0), c (Sum.inr 2); c (Sum.inr 1), 0] *
        (relatorMatrix k (surfaceRelator g)).map (dirDeriv x v)).trace = 0 := by
    intro v
    have hZ : ∀ M : Matrix (Fin 2) (Fin 2) k,
        (!![c (Sum.inr 0), c (Sum.inr 2); c (Sum.inr 1), 0] * M).trace =
          c (Sum.inr 0) * M 0 0 + c (Sum.inr 1) * M 0 1 + c (Sum.inr 2) * M 1 0 := by
      intro M
      rw [trace_fin_two, mul_apply, mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp
      ring
    refine Eq.trans ?_ (h v)
    rw [hZ]
    conv_rhs => rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    simp [surfaceEquations, dirDeriv_det_generatorMatrix_sub_one, dirDeriv_one]
  -- the handle that does not commute splits the product of the commutators
  obtain ⟨i₀, hi₀⟩ := hnc
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem (List.mem_finRange i₀)
  have hnd : i₀ ∉ L₁ ++ L₂ := by
    have := List.nodup_finRange g
    rw [hL, List.nodup_middle, List.nodup_cons] at this
    exact this.1
  obtain ⟨C, hC⟩ : ∃ C : Fin g →
      Matrix (Fin 2) (Fin 2) (MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k),
      C = fun i => generatorMatrix k (Sum.inl i : Fin g ⊕ Fin g) * generatorMatrix k (Sum.inr i) *
        (generatorMatrix k (Sum.inl i)).adjugate * (generatorMatrix k (Sum.inr i)).adjugate :=
    ⟨_, rfl⟩
  have hCE : ∀ i, (C i).map (MvPolynomial.eval x) =
      pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) *
        (pointMatrix x (Sum.inl i)).adjugate * (pointMatrix x (Sum.inr i)).adjugate := by
    intro i
    rw [hC]
    exact map_eval_commutator x i
  have hCD : ∀ (v : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k) (i : Fin g),
      (C i).map (dirDeriv x v) =
        pointMatrix v (Sum.inl i) * pointMatrix x (Sum.inr i) *
            (pointMatrix x (Sum.inl i)).adjugate * (pointMatrix x (Sum.inr i)).adjugate +
          pointMatrix x (Sum.inl i) * pointMatrix v (Sum.inr i) *
            (pointMatrix x (Sum.inl i)).adjugate * (pointMatrix x (Sum.inr i)).adjugate +
          pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) *
            (pointMatrix v (Sum.inl i)).adjugate * (pointMatrix x (Sum.inr i)).adjugate +
          pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) *
            (pointMatrix x (Sum.inl i)).adjugate * (pointMatrix v (Sum.inr i)).adjugate := by
    intro v i
    rw [hC]
    exact map_dirDeriv_commutator x v i
  have hW : relatorMatrix k (surfaceRelator g) = (L₁.map C ++ C i₀ :: L₂.map C).prod := by
    rw [relatorMatrix_surfaceRelator, List.ofFn_eq_map, hL, List.map_append, List.map_cons, hC]
  obtain ⟨P, hP⟩ : ∃ P, P = (L₁.map C).prod.map (MvPolynomial.eval x) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (L₂.map C).prod.map (MvPolynomial.eval x) := ⟨_, rfl⟩
  have hPQ : P * (pointMatrix x (Sum.inl i₀) * pointMatrix x (Sum.inr i₀) *
      (pointMatrix x (Sum.inl i₀)).adjugate * (pointMatrix x (Sum.inr i₀)).adjugate) * Q = 1 := by
    rw [← hW1, hW, List.prod_append, List.prod_cons, Matrix.map_mul, Matrix.map_mul, hCE, hP, hQ,
      Matrix.mul_assoc]
  -- the derivative of the relator in a direction at the handle `i₀`
  have hWd : ∀ v : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k,
      (∀ j, j ≠ i₀ → pointMatrix v (Sum.inl j) = 0 ∧ pointMatrix v (Sum.inr j) = 0) →
      (relatorMatrix k (surfaceRelator g)).map (dirDeriv x v) =
        P * (C i₀).map (dirDeriv x v) * Q := by
    intro v hv
    have h0 : ∀ j, j ≠ i₀ → (C j).map (dirDeriv x v) = 0 := by
      intro j hj
      rw [hCD, (hv j hj).1, (hv j hj).2]
      simp
    rw [hW, map_dirDeriv_list_prod_append_cons, hP, hQ]
    · intro N hN
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hN
      exact h0 j fun e => hnd (List.mem_append_left _ (e ▸ hj))
    · intro N hN
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hN
      exact h0 j fun e => hnd (List.mem_append_right _ (e ▸ hj))
  -- the directions which move one generator
  obtain ⟨dir, hdir⟩ : ∃ dir : (Fin g ⊕ Fin g) → Matrix (Fin 2) (Fin 2) k →
      (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k,
      dir = fun a₀ V s => if s.1 = a₀ then V s.2.1 s.2.2 else 0 := ⟨_, rfl⟩
  have hdir_same : ∀ a₀ V, pointMatrix (dir a₀ V) a₀ = V := by
    intro a₀ V
    ext i j
    simp [hdir, pointMatrix]
  have hdir_ne : ∀ a₀ V a, a ≠ a₀ → pointMatrix (dir a₀ V) a = 0 := by
    intro a₀ V a ha
    ext i j
    simp [hdir, pointMatrix, ha]
  have hsum' : ∀ a₀ V, c (Sum.inl a₀) * ((pointMatrix x a₀).adjugate * V).trace +
      (!![c (Sum.inr 0), c (Sum.inr 2); c (Sum.inr 1), 0] *
        (relatorMatrix k (surfaceRelator g)).map (dirDeriv x (dir a₀ V))).trace = 0 := by
    intro a₀ V
    have := hsum (dir a₀ V)
    rw [Finset.sum_eq_single a₀ (fun a _ ha => by rw [hdir_ne a₀ V a ha]; simp)
      (fun h => absurd (Finset.mem_univ _) h), hdir_same] at this
    exact this
  -- the coefficients of the entries of the relator vanish
  have hZ0 : !![c (Sum.inr 0), c (Sum.inr 2); c (Sum.inr 1), 0] =
      (0 : Matrix (Fin 2) (Fin 2) k) := by
    refine eq_zero_of_forall_trace_commutator_derivative h2 (hdet (Sum.inl i₀))
      (hdet (Sum.inr i₀)) hPQ hi₀ (by simp) (c (Sum.inl (Sum.inl i₀)))
      (c (Sum.inl (Sum.inr i₀))) (fun V => ?_) (fun V => ?_)
    · have hv : ∀ j, j ≠ i₀ → pointMatrix (dir (Sum.inl i₀) V) (Sum.inl j) = 0 ∧
          pointMatrix (dir (Sum.inl i₀) V) (Sum.inr j) = 0 := fun j hj =>
        ⟨hdir_ne _ _ _ (by simpa using hj), hdir_ne _ _ _ (by simp)⟩
      have := hsum' (Sum.inl i₀) V
      rw [hWd _ hv, hCD, hdir_same, hdir_ne _ _ (Sum.inr i₀) (by simp)] at this
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, adjugate_zero] at this
      exact this
    · have hv : ∀ j, j ≠ i₀ → pointMatrix (dir (Sum.inr i₀) V) (Sum.inl j) = 0 ∧
          pointMatrix (dir (Sum.inr i₀) V) (Sum.inr j) = 0 := fun j hj =>
        ⟨hdir_ne _ _ _ (by simp), hdir_ne _ _ _ (by simpa using hj)⟩
      have := hsum' (Sum.inr i₀) V
      rw [hWd _ hv, hCD, hdir_same, hdir_ne _ _ (Sum.inl i₀) (by simp)] at this
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, adjugate_zero] at this
      exact this
  -- the coefficients of the determinants vanish
  have hcdet : ∀ a₀, c (Sum.inl a₀) = 0 := by
    intro a₀
    have := hsum' a₀ (pointMatrix x a₀)
    rw [hZ0, Matrix.zero_mul, trace_zero, add_zero, adjugate_mul, hdet, one_smul, trace_one] at this
    simpa [h2] using this
  funext i
  rcases i with a | j
  · exact hcdet a
  · have h00 := congrFun (congrFun hZ0 0) 0
    have h01 := congrFun (congrFun hZ0 0) 1
    have h10 := congrFun (congrFun hZ0 1) 0
    simp at h00 h01 h10
    fin_cases j
    · exact h00
    · exact h10
    · exact h01

/-- At a representation with a non-commuting handle the Jacobian of the `2 g + 3` equations of the
surface group is surjective. -/
theorem surjective_jacobian_surfaceEquations {k : Type*} [Field k] [CharZero k] (g : ℕ)
    (x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k)
    (hx : ∀ i, MvPolynomial.eval x (surfaceEquations k g i) = 0)
    (hnc : ∃ i : Fin g, pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) ≠
      pointMatrix x (Sum.inr i) * pointMatrix x (Sum.inl i)) :
    Function.Surjective fun (v : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k)
        (i : (Fin g ⊕ Fin g) ⊕ Fin 3) =>
      ∑ j, v j * MvPolynomial.eval x (MvPolynomial.pderiv j (surfaceEquations k g i)) := by
  classical
  let J : ((Fin g ⊕ Fin g) × Fin 2 × Fin 2 → k) →ₗ[k] ((Fin g ⊕ Fin g) ⊕ Fin 3 → k) :=
    { toFun := fun v i =>
        ∑ j, v j * MvPolynomial.eval x (MvPolynomial.pderiv j (surfaceEquations k g i))
      map_add' := fun v w => by
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext i
        simp [Finset.mul_sum, mul_assoc] }
  change Function.Surjective J
  refine LinearMap.dualMap_injective_iff.mp ((injective_iff_map_eq_zero _).mpr fun ψ hψ => ?_)
  have hc := eq_zero_of_forall_sum_mul_dirDeriv_surfaceEquations two_ne_zero x hx hnc
    (fun i => ψ fun j => if i = j then 1 else 0) fun v => by
      have h1 : ψ (J v) = 0 := by
        rw [← LinearMap.dualMap_apply, hψ]
        rfl
      rw [LinearMap.pi_apply_eq_sum_univ ψ (J v)] at h1
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
      rw [smul_eq_mul, mul_comm]
      rfl
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.pi_apply_eq_sum_univ ψ w]
  simp [fun i => congrFun hc i]

end Jacobian

end CharacterVariety
