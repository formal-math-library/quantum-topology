/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.QuadraticWord.Relator
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Jacobian

/-!
# The Jacobian of the equations of a quadratic word

The representations in `SL₂` of the group of a quadratic word, a product of commutators and
squares of distinct generators, are the zeros of the polynomials
`CharacterVariety.quadraticEquations k fs`.  A factor is *regular* at a point when it is a
commutator `[a, b]` whose matrices `A`, `B` do not commute, or a square `c²` whose matrix has
non-zero trace.  At a zero with a regular factor the Jacobian of the equations is surjective.

For a commutator this is the computation of the orientable case
(`CharacterVariety.eq_zero_of_forall_trace_commutator_derivative`).  For a square, the derivative
of `P C² Q` in the direction `V` of `C` is `P (C V + V C) Q`; a linear form `tr (Z ·)` on these
derivatives, corrected by a multiple of the derivative of `det C`, vanishes only if `T = C Q Z P C`
satisfies `T C + C T = (tr T) C`, which forces `T`, and then `Z`, to be scalar when `tr C ≠ 0`.

## Main definitions

* `CharacterVariety.QuadraticFactor.IsRegularAt x f`: the factor `f` is regular at the point `x`.

## Main results

* `CharacterVariety.eq_zero_of_forall_trace_square_derivative`: the linear algebra for a square.
* `CharacterVariety.eq_zero_of_forall_sum_mul_dirDeriv_quadraticEquations`: the rows of the
  Jacobian are linearly independent at a zero with a regular factor.
* `CharacterVariety.surjective_jacobian_quadraticEquations`: the Jacobian is surjective there.
-/

namespace CharacterVariety

open Matrix

section TwoByTwo

variable {K : Type*}

/-- The linear algebra behind the surjectivity of the Jacobian at a square.  Let `a` be a matrix
of determinant `1` and non-zero trace, with `p a² q = 1`.  If a linear form `tr (Z ·)` on the
derivative of `p a² q` in the directions `V` of `a`, corrected by a multiple of the derivative of
`det a`, vanishes, and the entry `Z 1 1` is zero, then `Z = 0`. -/
theorem eq_zero_of_forall_trace_square_derivative [Field K] (h2 : (2 : K) ≠ 0)
    {a p q Z : Matrix (Fin 2) (Fin 2) K} (ha : a.det = 1) (hpq : p * (a * a) * q = 1)
    (htr : a.trace ≠ 0) (hZ : Z 1 1 = 0) (cA : K)
    (hA : ∀ V : Matrix (Fin 2) (Fin 2) K, cA * (a.adjugate * V).trace +
      (Z * (p * (a * V + V * a) * q)).trace = 0) :
    Z = 0 := by
  have haa : a * a.adjugate = 1 := by rw [mul_adjugate, ha, one_smul]
  have haa' : a.adjugate * a = 1 := by rw [adjugate_mul, ha, one_smul]
  obtain ⟨a', ha'⟩ : ∃ a', a.adjugate = a' := ⟨_, rfl⟩
  simp only [ha'] at hA haa haa'
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q * Z * p := ⟨_, rfl⟩
  -- the matrix equation
  have hN : cA • a' + Y * a + a * Y = 0 := by
    refine ext_iff_trace_mul_right.mpr fun V => ?_
    have T1 : (Z * (p * (a * V) * q)).trace = (Y * a * V).trace := by
      rw [show Z * (p * (a * V) * q) = (Z * p * a * V) * q by simp only [Matrix.mul_assoc],
        trace_mul_comm, hY]
      simp only [Matrix.mul_assoc]
    have T2 : (Z * (p * (V * a) * q)).trace = (a * Y * V).trace := by
      rw [show Z * (p * (V * a) * q) = (Z * p * V) * (a * q) by simp only [Matrix.mul_assoc],
        trace_mul_comm, hY]
      simp only [Matrix.mul_assoc]
    have hsplit : (Z * (p * (a * V + V * a) * q)).trace =
        (Z * (p * (a * V) * q)).trace + (Z * (p * (V * a) * q)).trace := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, trace_add]
    rw [Matrix.zero_mul, trace_zero, ← hA V, hsplit, T1, T2]
    simp only [Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  -- the matrix `T = a Y a`
  obtain ⟨T, hT⟩ : ∃ T, T = a * Y * a := ⟨_, rfl⟩
  have hstar : cA • a + T * a + a * T = 0 := by
    have h := congrArg (fun M => a * M * a) hN
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul,
      Matrix.smul_mul] at h
    rw [hT, ← h]
    simp only [Matrix.mul_assoc, haa', Matrix.mul_one]
  have htr2 : cA + T.trace = 0 := by
    have h := congrArg (fun M => (a * M).trace) hN
    simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.mul_smul, haa, trace_add, trace_smul,
      trace_one, trace_zero, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at h
    have e1 : (a * (Y * a)).trace = T.trace := by rw [hT, Matrix.mul_assoc]
    have e2 : (a * (a * Y)).trace = T.trace := by rw [hT, trace_mul_comm, Matrix.mul_assoc]
    rw [e1, e2] at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * (cA + T.trace) = 0)).resolve_left h2
  have e00 := congrFun (congrFun hstar 0) 0
  have e01 := congrFun (congrFun hstar 0) 1
  have e10 := congrFun (congrFun hstar 1) 0
  have e11 := congrFun (congrFun hstar 1) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul,
    Matrix.zero_apply] at e00 e01 e10 e11
  rw [trace_fin_two] at htr htr2
  have t01 : T 0 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination e01 - a 0 1 * htr2 :
      (a 0 0 + a 1 1) * T 0 1 = 0)).resolve_left htr
  have t10 : T 1 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination e10 - a 1 0 * htr2 :
      (a 0 0 + a 1 1) * T 1 0 = 0)).resolve_left htr
  have t11 : T 1 1 = T 0 0 := by
    have h := (mul_eq_zero.mp (by linear_combination e00 - e11 - (a 0 0 - a 1 1) * htr2 :
      (a 0 0 + a 1 1) * (T 0 0 - T 1 1) = 0)).resolve_left htr
    exact (sub_eq_zero.mp h).symm
  obtain ⟨t, ht⟩ : ∃ t, t = T 0 0 := ⟨_, rfl⟩
  have hscal : T = t • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t01, t10, t11, ht]
  have hZt : Z = t • (1 : Matrix (Fin 2) (Fin 2) K) := by
    calc Z = (p * (a * a) * q) * Z * (p * (a * a) * q) := by
          rw [hpq, Matrix.one_mul, Matrix.mul_one]
      _ = p * a * T * a * q := by
          simp only [hT, hY, Matrix.mul_assoc]
      _ = t • (p * (a * a) * q) := by
          rw [hscal]
          simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
      _ = t • 1 := by rw [hpq]
  have ht0 : t = 0 := by
    have h := congrFun (congrFun hZt 1) 1
    rw [hZ] at h
    simpa using h.symm
  rw [hZt, ht0, zero_smul]

end TwoByTwo

section Factor

variable {k : Type*} [CommRing k] {α : Type*}

/-- A factor of a quadratic word is *regular* at a point: the matrices of a commutator do not
commute, the matrix of a square has non-zero trace. -/
def QuadraticFactor.IsRegularAt (x : α × Fin 2 × Fin 2 → k) : QuadraticFactor α → Prop
  | .comm a b => pointMatrix x a * pointMatrix x b ≠ pointMatrix x b * pointMatrix x a
  | .sq c => (pointMatrix x c).trace ≠ 0

/-- The value at a point of the matrix of a commutator. -/
theorem QuadraticFactor.map_eval_matrix_comm (x : α × Fin 2 × Fin 2 → k) (a b : α) :
    ((QuadraticFactor.comm a b).matrix k).map (MvPolynomial.eval x) =
      pointMatrix x a * pointMatrix x b * (pointMatrix x a).adjugate *
        (pointMatrix x b).adjugate := by
  simp only [QuadraticFactor.matrix, Matrix.map_mul, map_eval_adjugate, map_eval_generatorMatrix]

/-- The value at a point of the matrix of a square. -/
theorem QuadraticFactor.map_eval_matrix_sq (x : α × Fin 2 × Fin 2 → k) (c : α) :
    ((QuadraticFactor.sq c).matrix k).map (MvPolynomial.eval x) =
      pointMatrix x c * pointMatrix x c := by
  simp only [QuadraticFactor.matrix, Matrix.map_mul, map_eval_generatorMatrix]

/-- At a point all of whose matrices have determinant `1`, the matrix of a factor has
determinant `1`. -/
theorem QuadraticFactor.det_map_eval_matrix {x : α × Fin 2 × Fin 2 → k}
    (hdet : ∀ a, (pointMatrix x a).det = 1) (f : QuadraticFactor α) :
    ((f.matrix k).map (MvPolynomial.eval x)).det = 1 := by
  cases f with
  | comm a b =>
    rw [QuadraticFactor.map_eval_matrix_comm]
    simp [det_mul, det_adjugate, hdet]
  | sq c =>
    rw [QuadraticFactor.map_eval_matrix_sq]
    simp [det_mul, hdet]

/-- At a point all of whose matrices have determinant `1`, the product of the matrices of the
factors of a quadratic word has determinant `1`. -/
theorem det_map_eval_quadraticMatrix {x : α × Fin 2 × Fin 2 → k}
    (hdet : ∀ a, (pointMatrix x a).det = 1) (fs : List (QuadraticFactor α)) :
    ((quadraticMatrix k fs).map (MvPolynomial.eval x)).det = 1 := by
  induction fs with
  | nil => simp [quadraticMatrix]
  | cons f fs ih =>
    have e : quadraticMatrix k (f :: fs) = f.matrix k * quadraticMatrix k fs := by
      rw [quadraticMatrix, List.map_cons, List.prod_cons, quadraticMatrix]
    rw [e, Matrix.map_mul, det_mul, QuadraticFactor.det_map_eval_matrix hdet, ih, one_mul]

variable [Fintype α]

/-- The derivative of the matrix of a commutator. -/
theorem QuadraticFactor.map_dirDeriv_matrix_comm (x v : α × Fin 2 × Fin 2 → k) (a b : α) :
    ((QuadraticFactor.comm a b).matrix k).map (dirDeriv x v) =
      pointMatrix v a * pointMatrix x b * (pointMatrix x a).adjugate *
          (pointMatrix x b).adjugate +
        pointMatrix x a * pointMatrix v b * (pointMatrix x a).adjugate *
          (pointMatrix x b).adjugate +
        pointMatrix x a * pointMatrix x b * (pointMatrix v a).adjugate *
          (pointMatrix x b).adjugate +
        pointMatrix x a * pointMatrix x b * (pointMatrix x a).adjugate *
          (pointMatrix v b).adjugate := by
  simp only [QuadraticFactor.matrix, map_dirDeriv_mul, Matrix.map_mul, map_eval_adjugate,
    map_dirDeriv_adjugate, map_eval_generatorMatrix, map_dirDeriv_generatorMatrix, Matrix.mul_add,
    Matrix.mul_assoc]
  abel

/-- The derivative of the matrix of a square. -/
theorem QuadraticFactor.map_dirDeriv_matrix_sq (x v : α × Fin 2 × Fin 2 → k) (c : α) :
    ((QuadraticFactor.sq c).matrix k).map (dirDeriv x v) =
      pointMatrix x c * pointMatrix v c + pointMatrix v c * pointMatrix x c := by
  simp only [QuadraticFactor.matrix, map_dirDeriv_mul, map_eval_generatorMatrix,
    map_dirDeriv_generatorMatrix]

/-- The derivative of the matrix of a factor vanishes in the directions which do not move the
generators of the factor. -/
theorem QuadraticFactor.map_dirDeriv_matrix_eq_zero (x v : α × Fin 2 × Fin 2 → k)
    (f : QuadraticFactor α) (hv : ∀ a ∈ f.support, pointMatrix v a = 0) :
    (f.matrix k).map (dirDeriv x v) = 0 := by
  cases f with
  | comm a b =>
    rw [QuadraticFactor.map_dirDeriv_matrix_comm, hv a (by simp [QuadraticFactor.support]),
      hv b (by simp [QuadraticFactor.support])]
    simp
  | sq c =>
    rw [QuadraticFactor.map_dirDeriv_matrix_sq, hv c (by simp [QuadraticFactor.support])]
    simp

end Factor

section Jacobian

variable {k : Type*} {α : Type*}

/-- In a list of factors no generator of which is used twice, the generators of a factor are not
used by the factors before it or after it. -/
theorem QuadraticFactor.notMem_support_of_nodup {L₁ L₂ : List (QuadraticFactor α)}
    {f₀ : QuadraticFactor α}
    (h : ((L₁ ++ f₀ :: L₂).flatMap QuadraticFactor.support).Nodup) {f : QuadraticFactor α}
    (hf : f ∈ L₁ ∨ f ∈ L₂) {a : α} (ha : a ∈ f.support) : a ∉ f₀.support := by
  rw [List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at h
  obtain ⟨-, ⟨-, -, h4⟩, h5⟩ := h
  intro ha0
  rcases hf with hf | hf
  · exact h5 a (List.mem_flatMap.2 ⟨f, hf, ha⟩) a (List.mem_append_left _ ha0) rfl
  · exact h4 a ha0 a (List.mem_flatMap.2 ⟨f, hf, ha⟩) rfl

/-- The rows of the Jacobian of the equations of a quadratic word at a zero with a regular factor
are linearly independent: a linear combination of the derivatives of the equations which vanishes
in all directions has zero coefficients. -/
theorem eq_zero_of_forall_sum_mul_dirDeriv_quadraticEquations [Field k] [Fintype α]
    (h2 : (2 : k) ≠ 0) {fs : List (QuadraticFactor α)}
    (hfs : (fs.flatMap QuadraticFactor.support).Nodup) (x : α × Fin 2 × Fin 2 → k)
    (hx : ∀ i, MvPolynomial.eval x (quadraticEquations k fs i) = 0)
    (hreg : ∃ f ∈ fs, f.IsRegularAt x) (c : α ⊕ Fin 3 → k)
    (h : ∀ v, ∑ i, c i * dirDeriv x v (quadraticEquations k fs i) = 0) : c = 0 := by
  classical
  -- the matrices of the point have determinant `1`
  have hdetE : ∀ a, MvPolynomial.eval x (generatorMatrix k a).det = 1 := by
    intro a
    have := hx (Sum.inl a)
    simpa only [quadraticEquations, Sum.elim_inl, map_sub, map_one, sub_eq_zero] using this
  have hdet : ∀ a, (pointMatrix x a).det = 1 := by
    intro a
    rw [← map_eval_generatorMatrix, ← hdetE a]
    exact ((MvPolynomial.eval x).map_det _).symm
  -- the product of the factors is the identity at the point
  have hW1 : (quadraticMatrix k fs).map (MvPolynomial.eval x) = 1 := by
    have hd := det_map_eval_quadraticMatrix hdet fs
    have h00 := hx (Sum.inr 0)
    have h01 := hx (Sum.inr 1)
    have h10 := hx (Sum.inr 2)
    simp [quadraticEquations, sub_eq_zero] at h00 h01 h10
    rw [det_fin_two] at hd
    simp only [map_apply, h00, h01, h10, one_mul, mul_zero, sub_zero] at hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, hd]
  -- the combination of the derivatives in terms of matrices
  have hsum : ∀ v, ∑ a, c (Sum.inl a) * ((pointMatrix x a).adjugate * pointMatrix v a).trace +
      (!![c (Sum.inr 0), c (Sum.inr 2); c (Sum.inr 1), 0] *
        (quadraticMatrix k fs).map (dirDeriv x v)).trace = 0 := by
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
    simp [quadraticEquations, dirDeriv_det_generatorMatrix_sub_one, dirDeriv_one]
  -- the regular factor splits the product
  obtain ⟨f₀, hf₀, hf₀reg⟩ := hreg
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hf₀
  obtain ⟨P, hP⟩ : ∃ P, P =
      (L₁.map (QuadraticFactor.matrix k)).prod.map (MvPolynomial.eval x) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q =
      (L₂.map (QuadraticFactor.matrix k)).prod.map (MvPolynomial.eval x) := ⟨_, rfl⟩
  have hW : quadraticMatrix k (L₁ ++ f₀ :: L₂) = (L₁.map (QuadraticFactor.matrix k) ++
      f₀.matrix k :: L₂.map (QuadraticFactor.matrix k)).prod := by
    rw [quadraticMatrix, List.map_append, List.map_cons]
  have hPQ : P * (f₀.matrix k).map (MvPolynomial.eval x) * Q = 1 := by
    rw [← hW1, hW, List.prod_append, List.prod_cons, Matrix.map_mul, Matrix.map_mul, hP, hQ,
      Matrix.mul_assoc]
  -- the derivative of the product in a direction which moves only the generators of `f₀`
  have hWd : ∀ v : α × Fin 2 × Fin 2 → k, (∀ a, a ∉ f₀.support → pointMatrix v a = 0) →
      (quadraticMatrix k (L₁ ++ f₀ :: L₂)).map (dirDeriv x v) =
        P * (f₀.matrix k).map (dirDeriv x v) * Q := by
    intro v hv
    rw [hW, map_dirDeriv_list_prod_append_cons, hP, hQ]
    · intro N hN
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hN
      exact QuadraticFactor.map_dirDeriv_matrix_eq_zero x v f fun a ha =>
        hv a (QuadraticFactor.notMem_support_of_nodup hfs (Or.inl hf) ha)
    · intro N hN
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hN
      exact QuadraticFactor.map_dirDeriv_matrix_eq_zero x v f fun a ha =>
        hv a (QuadraticFactor.notMem_support_of_nodup hfs (Or.inr hf) ha)
  -- the directions which move one generator
  obtain ⟨dir, hdir⟩ : ∃ dir : α → Matrix (Fin 2) (Fin 2) k → α × Fin 2 × Fin 2 → k,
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
        (quadraticMatrix k (L₁ ++ f₀ :: L₂)).map (dirDeriv x (dir a₀ V))).trace = 0 := by
    intro a₀ V
    have := hsum (dir a₀ V)
    rw [Finset.sum_eq_single a₀ (fun a _ ha => by rw [hdir_ne a₀ V a ha]; simp)
      (fun h => absurd (Finset.mem_univ _) h), hdir_same] at this
    exact this
  -- the coefficients of the entries of the relator vanish
  have hZ0 : !![c (Sum.inr 0), c (Sum.inr 2); c (Sum.inr 1), 0] =
      (0 : Matrix (Fin 2) (Fin 2) k) := by
    have hnd : f₀.support.Nodup := by
      rw [List.nodup_flatMap] at hfs
      exact hfs.1 f₀ hf₀
    cases f₀ with
    | comm a b =>
      have hab : a ≠ b := by
        intro hab
        simp [QuadraticFactor.support, hab] at hnd
      rw [QuadraticFactor.map_eval_matrix_comm] at hPQ
      refine eq_zero_of_forall_trace_commutator_derivative h2 (hdet a) (hdet b) hPQ hf₀reg
        (by simp) (c (Sum.inl a)) (c (Sum.inl b)) (fun V => ?_) (fun V => ?_)
      · have hv : ∀ a', a' ∉ (QuadraticFactor.comm a b).support →
            pointMatrix (dir a V) a' = 0 := fun a' ha' =>
          hdir_ne _ _ _ fun e => ha' (by simp [QuadraticFactor.support, e])
        have := hsum' a V
        rw [hWd _ hv, QuadraticFactor.map_dirDeriv_matrix_comm, hdir_same,
          hdir_ne _ _ b hab.symm] at this
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, adjugate_zero] at this
        exact this
      · have hv : ∀ a', a' ∉ (QuadraticFactor.comm a b).support →
            pointMatrix (dir b V) a' = 0 := fun a' ha' =>
          hdir_ne _ _ _ fun e => ha' (by simp [QuadraticFactor.support, e])
        have := hsum' b V
        rw [hWd _ hv, QuadraticFactor.map_dirDeriv_matrix_comm, hdir_same,
          hdir_ne _ _ a hab] at this
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, adjugate_zero] at this
        exact this
    | sq c₀ =>
      rw [QuadraticFactor.map_eval_matrix_sq] at hPQ
      refine eq_zero_of_forall_trace_square_derivative h2 (hdet c₀) hPQ hf₀reg (by simp)
        (c (Sum.inl c₀)) (fun V => ?_)
      have hv : ∀ a', a' ∉ (QuadraticFactor.sq c₀).support →
          pointMatrix (dir c₀ V) a' = 0 := fun a' ha' =>
        hdir_ne _ _ _ fun e => ha' (by simp [QuadraticFactor.support, e])
      have := hsum' c₀ V
      rw [hWd _ hv, QuadraticFactor.map_dirDeriv_matrix_sq, hdir_same] at this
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

/-- At a zero of the equations of a quadratic word at which some factor is regular, the Jacobian
of the equations is surjective. -/
theorem surjective_jacobian_quadraticEquations [Field k] [CharZero k] [Fintype α]
    {fs : List (QuadraticFactor α)} (hfs : (fs.flatMap QuadraticFactor.support).Nodup)
    (x : α × Fin 2 × Fin 2 → k)
    (hx : ∀ i, MvPolynomial.eval x (quadraticEquations k fs i) = 0)
    (hreg : ∃ f ∈ fs, f.IsRegularAt x) :
    Function.Surjective fun (v : α × Fin 2 × Fin 2 → k) (i : α ⊕ Fin 3) =>
      ∑ j, v j * MvPolynomial.eval x (MvPolynomial.pderiv j (quadraticEquations k fs i)) := by
  classical
  let J : (α × Fin 2 × Fin 2 → k) →ₗ[k] (α ⊕ Fin 3 → k) :=
    { toFun := fun v i =>
        ∑ j, v j * MvPolynomial.eval x (MvPolynomial.pderiv j (quadraticEquations k fs i))
      map_add' := fun v w => by
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext i
        simp [Finset.mul_sum, mul_assoc] }
  change Function.Surjective J
  refine LinearMap.dualMap_injective_iff.mp ((injective_iff_map_eq_zero _).mpr fun ψ hψ => ?_)
  have hc := eq_zero_of_forall_sum_mul_dirDeriv_quadraticEquations two_ne_zero hfs x hx hreg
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
