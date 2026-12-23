/-
Tests for the principal homomorphism.
-/
import Canon.FockGoncharov.HigherTeichmuller.PrincipalHom
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Nilpotent.Exp
import Canon.Lemmas.LinearAlgebra.PascalMinor
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity.Sanity

/-!
# Tests for the principal homomorphism

Besides the formulas, the defining property of the principal embedding is proved: the unipotent
generator goes, after a diagonal conjugation, to the exponential of the sum of the simple root
vectors, the image of `-1` is the element `s_G`, and total positivity is respected for every `m`.
-/

namespace FockGoncharov.PrincipalHomSanity

open scoped MatrixGroups
open MvPolynomial

variable {R : Type*} [CommRing R]

theorem principalHom_apply (m : ℕ) (g : GL (Fin 2) R) (i j : Fin m) :
    (principalHom m g : Matrix (Fin m) (Fin m) R) i j =
      coeff (formExponent i) ((C ((g : Matrix (Fin 2) (Fin 2) R) 0 0) * X 0 +
        C ((g : Matrix (Fin 2) (Fin 2) R) 1 0) * X 1) ^ (m - 1 - (j : ℕ)) *
        (C ((g : Matrix (Fin 2) (Fin 2) R) 0 1) * X 0 +
          C ((g : Matrix (Fin 2) (Fin 2) R) 1 1) * X 1) ^ (j : ℕ)) := by
  change coeff _ (linearSubst _ (monomial _ 1)) = _
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_one,
    one_mul, map_mul, map_pow, map_pow]
  simp [linearSubst, formExponent, Fin.sum_univ_two]

/-- For `m = 2` the homomorphism is the standard representation, and not its transpose. -/
theorem principalHom_two (g : GL (Fin 2) R) : principalHom 2 g = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [principalHom_apply]
  fin_cases i <;> fin_cases j <;>
    simp [formExponent, coeff_X, coeff_C_mul, Finsupp.single_eq_single_iff]

/-- For `m = 3` it is the second symmetric power, in the basis `X₀², X₀X₁, X₁²`. -/
theorem principalHom_three (g : GL (Fin 2) R) :
    (principalHom 3 g : Matrix (Fin 3) (Fin 3) R) =
      let a := (g : Matrix (Fin 2) (Fin 2) R) 0 0
      let b := (g : Matrix (Fin 2) (Fin 2) R) 0 1
      let c := (g : Matrix (Fin 2) (Fin 2) R) 1 0
      let d := (g : Matrix (Fin 2) (Fin 2) R) 1 1
      !![a * a, a * b, b * b; 2 * (a * c), a * d + b * c, 2 * (b * d); c * c, c * d, d * d] := by
  refine Matrix.ext fun i j => ?_
  rw [principalHom_apply]
  simp only [C_mul_X_eq_monomial]
  fin_cases i <;> fin_cases j <;>
    simp [formExponent, pow_two, mul_add, add_mul, monomial_mul, coeff_add, coeff_monomial,
      Finsupp.ext_iff, Fin.forall_fin_two] <;> ring

/-- Scalars go to scalars, with the power `m - 1`. -/
theorem principalHom_scalar (m : ℕ) (u : Rˣ) :
    principalHom m (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
      Matrix.GeneralLinearGroup.scalar (Fin m) (u ^ (m - 1)) :=
  Units.ext (by simpa [principalHom, Matrix.diagonal_pow, Pi.pow_def] using
    formMatrix_scalar m (u : R))

/-- The homomorphism of the projective groups is induced by the one of the linear groups. -/
theorem principalPGL_mk (m : ℕ) (g : GL (Fin 2) R) :
    principalPGL m (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk (principalHom m g) :=
  rfl

/-- For `m = 2` it is the identity of `PGL₂`. -/
theorem principalPGL_two : principalPGL (R := R) 2 = MonoidHom.id PGL(2, R) := by
  refine MonoidHom.ext fun x => ?_
  induction x using Matrix.ProjGenLinGroup.induction_on with
  | mk g => rw [principalPGL_mk, principalHom_two, MonoidHom.id_apply]

/-- A diagonal matrix `diag (a, b)` acts on the `i`-th monomial by `a ^ (m - 1 - i) b ^ i`, so
with `m` distinct weights. -/
theorem principalHom_diagonal (m : ℕ) (g : GL (Fin 2) R)
    (h01 : (g : Matrix (Fin 2) (Fin 2) R) 0 1 = 0) (h10 : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    (principalHom m g : Matrix (Fin m) (Fin m) R) =
      Matrix.diagonal fun i : Fin m => (g : Matrix (Fin 2) (Fin 2) R) 0 0 ^ (m - 1 - (i : ℕ)) *
        (g : Matrix (Fin 2) (Fin 2) R) 1 1 ^ (i : ℕ) := by
  refine Matrix.ext fun i j => ?_
  rw [principalHom_apply, h01, h10]
  simp only [map_zero, zero_mul, add_zero, zero_add, mul_pow, ← map_pow, X_pow_eq_monomial,
    C_mul_monomial, monomial_mul, coeff_monomial, mul_one, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp [formExponent]
  · rw [if_neg h, if_neg fun h' => h (formExponent_injective h'.symm)]

/-- For `m = 1` the homomorphism is trivial. -/
theorem principalPGL_one (x : PGL(2, R)) : principalPGL 1 x = 1 := by
  induction x using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
    rw [principalPGL_mk, show principalHom 1 g = 1 from Units.ext (Matrix.ext fun i j => ?_),
      Matrix.ProjGenLinGroup.mk_one]
    rw [principalHom_apply]
    fin_cases i; fin_cases j
    simp [formExponent]

/-- The unipotent `(1 1; 0 1)` goes, for every `m`, to the matrix of binomial coefficients. -/
theorem principalHom_unipotent (m : ℕ) (g : GL (Fin 2) R)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) = !![1, 1; 0, 1]) (i j : Fin m) :
    (principalHom m g : Matrix (Fin m) (Fin m) R) i j = Nat.choose j i := by
  rw [principalHom_apply, hg]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, map_one, map_zero, zero_mul, one_mul, add_zero]
  rw [add_comm (X 0) (X 1), add_pow, Finset.mul_sum, coeff_sum]
  rw [Finset.sum_eq_single (i : ℕ)]
  · rcases le_or_gt (i : ℕ) j with h | h
    · have he : Finsupp.single (0 : Fin 2) (m - 1 - (j : ℕ)) + (Finsupp.single 1 (i : ℕ) +
          Finsupp.single 0 ((j : ℕ) - i)) = formExponent i := by
        ext a
        fin_cases a <;> simp [formExponent]
        omega
      rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, ← map_natCast (C (σ := Fin 2)),
        mul_comm _ (C _), monomial_mul, mul_left_comm, coeff_C_mul, monomial_mul, coeff_monomial,
        if_pos he, one_mul, one_mul, mul_one]
    · simp [Nat.choose_eq_zero_of_lt h]
  · intro k _ hk
    rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul,
      ← map_natCast (C (σ := Fin 2) (R := R)), mul_comm _ (C _), mul_comm (monomial _ _),
      mul_assoc, coeff_C_mul, monomial_mul, coeff_monomial, if_neg, mul_zero]
    intro h
    have := DFunLike.congr_fun h (1 : Fin 2)
    simp [formExponent] at this
    exact hk this
  · intro h
    simp at h
    simp [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i by omega)]

/-- The homomorphism is not trivial: the unipotent `(1 1; 0 1)` goes to a matrix with entries
binomial coefficients, here for `m = 3`. -/
theorem principalHom_three_unipotent (g : GL (Fin 2) ℝ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1]) :
    (principalHom 3 g : Matrix (Fin 3) (Fin 3) ℝ) = !![1, 1, 1; 0, 1, 2; 0, 0, 1] := by
  rw [principalHom_three, hg]
  norm_num

/-- If the image of `g` is a scalar then every monomial is an eigenvector of the substitution. -/
theorem linearSubst_monomial_eq {m : ℕ} (g : GL (Fin 2) R) (u : R)
    (h : (principalHom m g : Matrix (Fin m) (Fin m) R) = Matrix.scalar (Fin m) u) (j : Fin m) :
    linearSubst (g : Matrix (Fin 2) (Fin 2) R) (monomial (formExponent j) 1) =
      monomial (formExponent j) u := by
  conv_lhs =>
    rw [eq_sum_formExponent j.pos (isHomogeneous_linearSubst _
      (isHomogeneous_monomial _ (degree_formExponent j)))]
  refine (Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)).trans ?_
  · rw [show coeff (formExponent k) (linearSubst (g : Matrix (Fin 2) (Fin 2) R)
      (monomial (formExponent j) 1)) = 0 from
      (congrFun (congrFun h k) j).trans (by simp [hk]), monomial_zero]
  · exact congrArg _ ((congrFun (congrFun h j) j).trans (by simp))

/-- The principal embedding: for `m ≥ 2` the homomorphism of the projective groups over a field is
injective, as only a scalar acts on binary forms of positive degree by a scalar. -/
theorem principalPGL_injective {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (principalPGL (R := K) m) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  induction x using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
    rw [principalPGL_mk] at hx
    have hc : principalHom m g ∈ Subgroup.center (GL (Fin m) K) := (QuotientGroup.eq_one_iff _).1 hx
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨u, hu⟩ := hc
    have h : (principalHom m g : Matrix (Fin m) (Fin m) K) = Matrix.scalar (Fin m) (u : K) := by
      rw [← hu]; rfl
    set A : Matrix (Fin 2) (Fin 2) K := (g : Matrix (Fin 2) (Fin 2) K) with hA
    have hj := fun (v : Fin 2 → K) (j : Fin m) =>
      congrArg (eval v) (linearSubst_monomial_eq g (u : K) h j)
    simp only [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      map_one, one_mul, map_mul, map_pow, linearSubst, aeval_X, eval_C, eval_X, ← hA,
      Fin.sum_univ_two, map_add] at hj
    have h10 : A 1 0 = 0 := by
      have := hj ![0, 1] ⟨0, by omega⟩
      simp [formExponent] at this
      simp [zero_pow (show m - 1 ≠ 0 by omega)] at this
      exact this.1
    have h01 : A 0 1 = 0 := by
      have := hj ![1, 0] ⟨m - 1, by omega⟩
      simp [formExponent] at this
      simp [zero_pow (show m - 1 ≠ 0 by omega)] at this
      exact this.1
    have hd : ∀ i : Fin m, A 0 0 ^ (m - 1 - (i : ℕ)) * A 1 1 ^ (i : ℕ) = u := fun i => by
      have := congrFun (congrFun ((principalHom_diagonal m g h01 h10).symm.trans h) i) i
      simpa using this
    have hne : A 0 0 ≠ 0 := fun h0 => g.det_ne_zero (by simp [Matrix.det_fin_two, ← hA, h0, h01])
    have e := (hd ⟨1, by omega⟩).trans (hd ⟨0, by omega⟩).symm
    obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 1 := ⟨m - 2, by omega⟩
    simp [hk, pow_succ] at e
    refine (QuotientGroup.eq_one_iff g).2 ?_
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    refine ⟨Units.mk0 (A 0 0) hne, Units.ext (Matrix.ext fun i j => ?_)⟩
    have e' : A 1 1 = A 0 0 := e.resolve_right (fun h => hne h.1)
    fin_cases i <;> fin_cases j <;> simp [← hA, h01, h10, e']

/-- The upper unipotent `(1 t; 0 1)` goes to the matrix `C(j, i) t ^ (j - i)`. -/
theorem principalHom_upper (m : ℕ) (g : GL (Fin 2) R) (t : R)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) = !![1, t; 0, 1]) (i j : Fin m) :
    (principalHom m g : Matrix (Fin m) (Fin m) R) i j = Nat.choose j i * t ^ ((j : ℕ) - i) := by
  rw [principalHom_apply, hg]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, map_one, map_zero, zero_mul, one_mul, add_zero]
  rw [add_comm (C t * X 0) (X 1), add_pow, Finset.mul_sum, coeff_sum,
    Finset.sum_eq_single (i : ℕ)]
  · rcases le_or_gt (i : ℕ) j with h | h
    · have he : Finsupp.single (0 : Fin 2) (m - 1 - (j : ℕ)) + (Finsupp.single 1 (i : ℕ) +
          Finsupp.single 0 ((j : ℕ) - i)) = formExponent i := by
        ext a
        fin_cases a <;> simp [formExponent]
        omega
      rw [mul_pow, ← map_pow, ← map_natCast (C (σ := Fin 2)), X_pow_eq_monomial,
        X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_comm _ (C _),
        C_mul_monomial, monomial_mul, coeff_monomial, if_pos he]
      ring
    · simp [Nat.choose_eq_zero_of_lt h]
  · intro k _ hk
    rw [mul_pow, ← map_pow, ← map_natCast (C (σ := Fin 2)), X_pow_eq_monomial, X_pow_eq_monomial,
      X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_comm _ (C _), C_mul_monomial,
      monomial_mul, coeff_monomial, if_neg]
    intro h
    have := DFunLike.congr_fun h (1 : Fin 2)
    simp [formExponent] at this
    exact hk this
  · intro h
    simp at h
    simp [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i by omega)]

/-- The sum of the simple root vectors: ones just above the diagonal. -/
def simpleRootSum (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then 1 else 0

/-- The powers of the sum of the simple root vectors. -/
theorem simpleRootSum_pow (m k : ℕ) (i j : Fin m) :
    (simpleRootSum m ^ k) i j = if (j : ℕ) = i + k then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases h : (i : ℕ) + 1 < m
    · rw [Finset.sum_eq_single ⟨i + 1, h⟩]
      · rw [ih]; simp [simpleRootSum, add_assoc, add_comm 1 k]
      · intro l _ hl
        simp [simpleRootSum, show (l : ℕ) ≠ i + 1 from fun h' => hl (Fin.ext h')]
      · simp
    · rw [Finset.sum_eq_zero fun l _ => by simp [simpleRootSum, show (l : ℕ) ≠ i + 1 by omega],
        if_neg (by omega)]

/-- The normalisation of the principal embedding: up to conjugation by a diagonal matrix the
unipotent `(1 1; 0 1)` goes to the exponential of the sum of the simple root vectors. -/
theorem principalHom_exp (m : ℕ) (g : GL (Fin 2) ℚ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1]) :
    Matrix.diagonal (fun i : Fin m => ((i : ℕ).factorial : ℚ)) *
        (principalHom m g : Matrix (Fin m) (Fin m) ℚ) =
      IsNilpotent.exp (simpleRootSum m) *
        Matrix.diagonal (fun i : Fin m => ((i : ℕ).factorial : ℚ)) := by
  have h0 : simpleRootSum m ^ m = 0 := by
    ext i j
    rw [simpleRootSum_pow, if_neg (by omega)]
    rfl
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, principalHom_upper m g 1 hg,
    IsNilpotent.exp_eq_sum h0, Matrix.sum_apply]
  simp only [Matrix.smul_apply, simpleRootSum_pow, one_pow, mul_one, smul_eq_mul]
  rcases le_or_gt (i : ℕ) j with h | h
  · rw [Finset.sum_eq_single ((j : ℕ) - i), if_pos (by omega), Nat.cast_choose ℚ h]
    · field_simp
    · intro k _ hk
      rw [if_neg (by omega), mul_zero]
    · intro hk
      exact absurd (Finset.mem_range.2 (by omega)) hk
  · rw [Nat.choose_eq_zero_of_lt h, Finset.sum_eq_zero fun k _ => by
      rw [if_neg (by omega), mul_zero]]
    simp

/-- The lower unipotent `(1 0; s 1)` goes to the reflection of the matrix of the upper one in the
antidiagonal, transposed. -/
theorem principalHom_lower (m : ℕ) (g : GL (Fin 2) R) (s : R)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) = !![1, 0; s, 1]) (i j : Fin m) :
    (principalHom m g : Matrix (Fin m) (Fin m) R) i j =
      Nat.choose j.rev i.rev * s ^ ((j.rev : ℕ) - i.rev) := by
  let w : GL (Fin 2) R :=
    { val := !![0, 1; 1, 0]
      inv := !![0, 1; 1, 0]
      val_inv := by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
      inv_val := by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply] }
  have hw : ∀ a b : Fin m,
      (principalHom m w : Matrix (Fin m) (Fin m) R) a b = if a = b.rev then 1 else 0 := by
    intro a b
    rw [principalHom_apply]
    simp only [w, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, map_one, map_zero, zero_mul, one_mul, add_zero,
      zero_add, X_pow_eq_monomial, monomial_mul, coeff_monomial]
    refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
    · have := DFunLike.congr_fun h (1 : Fin 2)
      simp [formExponent] at this
      exact Fin.ext (by rw [Fin.val_rev]; omega)
    · rintro rfl
      ext x
      fin_cases x <;> simp [formExponent, Fin.val_rev] <;> omega
  have hu : ((w * g * w : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, s; 0, 1] := by
    ext a b
    simp only [Units.val_mul, hg, w]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hww : w * w = 1 := Units.ext (w.val_inv)
  have e : g = w * (w * g * w) * w := by
    simp only [← mul_assoc, hww, one_mul]
    rw [mul_assoc, hww, mul_one]
  conv_lhs => rw [e, map_mul, map_mul, Units.val_mul, Units.val_mul]
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev (fun b _ hb => by rw [hw, if_neg hb, mul_zero])
    (by simp), hw, if_pos rfl, mul_one, Matrix.mul_apply,
    Finset.sum_eq_single i.rev (fun b _ hb => by
      rw [hw, if_neg (fun h => hb (by rw [h, Fin.rev_rev])), zero_mul]) (by simp),
    hw, if_pos (by rw [Fin.rev_rev]), one_mul, principalHom_upper m _ s hu]

/-- Proposition 5.7: the principal embedding respects total positivity.  For every `m` a matrix
with positive entries and positive determinant goes to `uᵀ h v` with `u`, `v` totally positive
upper unitriangular and `h` diagonal with positive entries. -/
theorem principalHom_positive (m : ℕ) (g : GL (Fin 2) ℝ)
    (hpos : ∀ a b, 0 < (g : Matrix (Fin 2) (Fin 2) ℝ) a b)
    (hdet : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) :
    ∃ (u v : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ),
      (∀ i, u i i = 1) ∧ u.IsTotallyPositiveUpperTriangular ∧
      (∀ i, v i i = 1) ∧ v.IsTotallyPositiveUpperTriangular ∧ (∀ i, 0 < d i) ∧
      (principalHom m g : Matrix (Fin m) (Fin m) ℝ) = u.transpose * Matrix.diagonal d * v := by
  set a := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with ha
  set b := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hb
  set c := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 with hc
  set e := (g : Matrix (Fin 2) (Fin 2) ℝ).det with he
  have a0 : 0 < a := hpos 0 0
  let L := Matrix.GeneralLinearGroup.mkOfDetNeZero (!![1, 0; c / a, 1] : Matrix (Fin 2) (Fin 2) ℝ)
    (by simp [Matrix.det_fin_two])
  let H := Matrix.GeneralLinearGroup.mkOfDetNeZero (!![a, 0; 0, e / a] : Matrix (Fin 2) (Fin 2) ℝ)
    (by simp [Matrix.det_fin_two, a0.ne', hdet.ne'])
  let U := Matrix.GeneralLinearGroup.mkOfDetNeZero (!![1, b / a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
    (by simp [Matrix.det_fin_two])
  have hg : g = L * H * U := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    simp only [Units.val_mul, L, H, U]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hb, ← hc,
        he, Matrix.det_fin_two] <;> field_simp
    ring
  refine ⟨((Matrix.pascalMatrix m (c / a)).submatrix Fin.rev Fin.rev).transpose,
    Matrix.pascalMatrix m (b / a), fun i => a ^ (m - 1 - (i : ℕ)) * (e / a) ^ (i : ℕ),
    fun i => by simp [Matrix.pascalMatrix],
    Matrix.isTotallyPositiveUpperTriangular_pascalMatrix_rev m (div_pos (hpos 1 0) a0),
    fun i => by simp [Matrix.pascalMatrix],
    Matrix.isTotallyPositiveUpperTriangular_pascalMatrix m (div_pos (hpos 0 1) a0),
    fun i => mul_pos (pow_pos a0 _) (pow_pos (div_pos hdet a0) _), ?_⟩
  rw [hg, map_mul, map_mul, Units.val_mul, Units.val_mul,
    show (principalHom m L : Matrix (Fin m) (Fin m) ℝ) =
      ((Matrix.pascalMatrix m (c / a)).submatrix Fin.rev Fin.rev) from
      Matrix.ext fun i j => principalHom_lower m L (c / a) rfl i j,
    show (principalHom m U : Matrix (Fin m) (Fin m) ℝ) = Matrix.pascalMatrix m (b / a) from
      Matrix.ext fun i j => principalHom_upper m U (b / a) rfl i j,
    principalHom_diagonal m H rfl rfl, Matrix.transpose_transpose]
  rfl

/-- The image of the upper unipotents with `t > 0` is totally positive. -/
theorem principalHom_unipotent_positive (m : ℕ) {t : ℝ} (ht : 0 < t) (g : GL (Fin 2) ℝ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1]) :
    (principalHom m g : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositiveUpperTriangular := by
  rw [show (principalHom m g : Matrix (Fin m) (Fin m) ℝ) = Matrix.pascalMatrix m t from
    Matrix.ext fun i j => principalHom_upper m g t hg i j]
  exact Matrix.isTotallyPositiveUpperTriangular_pascalMatrix m ht

/-- Lemma 2.2 for `SL₂` and `SL₃`: the image of `s_G` of `SL₂` is `s_G`. -/
theorem principalHom_sG (z : GL (Fin 2) ℤ)
    (hz : (z : Matrix (Fin 2) (Fin 2) ℤ) =
      ((Matrix.SpecialLinearGroup.sG : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ)) :
    (principalHom 2 z : Matrix (Fin 2) (Fin 2) ℤ) =
        ((Matrix.SpecialLinearGroup.sG : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) ∧
      (principalHom 3 z : Matrix (Fin 3) (Fin 3) ℤ) =
        ((Matrix.SpecialLinearGroup.sG : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ) := by
  refine ⟨by rw [principalHom_two, hz], ?_⟩
  rw [TotalPositivitySanity.sG_sl2] at hz
  rw [TotalPositivitySanity.sG_sl3, principalHom_three, hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Proposition 5.7 for the projective groups: the totally positive part of `PGL₂` goes into
that of `PGL_m`. -/
theorem principalPGL_positive (m : ℕ) (g : GL (Fin 2) ℝ)
    (hpos : ∀ a b, 0 < (g : Matrix (Fin 2) (Fin 2) ℝ) a b)
    (hdet : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) :
    ∃ (x : GL (Fin m) ℝ) (u v : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ),
      (∀ i, u i i = 1) ∧ u.IsTotallyPositiveUpperTriangular ∧
      (∀ i, v i i = 1) ∧ v.IsTotallyPositiveUpperTriangular ∧ (∀ i, 0 < d i) ∧
      (x : Matrix (Fin m) (Fin m) ℝ) = u.transpose * Matrix.diagonal d * v ∧
      principalPGL m (Matrix.ProjGenLinGroup.mk g) = Matrix.ProjGenLinGroup.mk x := by
  obtain ⟨u, v, d, h1, h2, h3, h4, h5, h6⟩ := principalHom_positive m g hpos hdet
  exact ⟨principalHom m g, u, v, d, h1, h2, h3, h4, h5, h6, principalPGL_mk m g⟩

end FockGoncharov.PrincipalHomSanity
