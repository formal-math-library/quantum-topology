import Canon.Aarhus.Proofs.GaussIdentity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The value of the Gaussian alone

With a circle counting `-2n` the negative-dimensional integral of the Gaussian of a symmetric
matrix `Λ` is `det(-Λ)^n`. Along the segment from the identity matrix to `Λ` both sides satisfy
the same differential equation, by integration by parts, and they agree at the identity.

## Main results

* `Canon.FiniteType.LeggedGraph.gaussScalar_eq_det`: the value of the Gaussian alone.
-/

noncomputable section

open Polynomial

namespace Canon.FiniteType.LeggedGraph

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Jacobi's formula for the derivative of the determinant of a matrix of polynomials. -/
theorem derivative_det (A : Matrix ι ι R[X]) :
    derivative A.det = ∑ a, ∑ b, derivative (A a b) * A.adjugate b a := by
  calc derivative A.det
      = ∑ b, (A.updateCol b fun a => derivative (A a b)).det := by
        simp only [Matrix.det_apply', map_sum, derivative_intCast_mul, derivative_prod_finset,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => congrArg _ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b), Matrix.updateCol_self, mul_comm]
        exact congrArg _ (Finset.prod_congr rfl fun i hi =>
          (Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)).symm)
    _ = ∑ b, ∑ a, derivative (A a b) * A.adjugate b a :=
        Finset.sum_congr rfl fun b _ => by
          rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    _ = _ := Finset.sum_comm

variable [Algebra ℚ R]

/-- A polynomial vanishes if it is zero at zero and satisfies `f' D = n f D'` for a polynomial
`D` that is one at zero. -/
theorem eq_zero_of_derivative_mul {f D : R[X]} (n : ℕ) (h0 : f.coeff 0 = 0) (hD : D.coeff 0 = 1)
    (h : derivative f * D = (n : R[X]) * f * derivative D) : f = 0 := by
  refine Polynomial.ext fun d => ?_
  rw [coeff_zero]
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | e
    · exact h0
    have h' := congrArg (fun p => coeff p e) h
    rw [mul_assoc, coeff_natCast_mul, coeff_mul, coeff_mul] at h'
    rw [Finset.sum_eq_zero (s := Finset.antidiagonal e)
      (f := fun p => f.coeff p.1 * (derivative D).coeff p.2) fun p hp => by
        rw [ih _ (Nat.lt_succ_of_le (Finset.mem_antidiagonal.1 hp ▸ Nat.le_add_right _ _)),
          zero_mul],
      mul_zero, Finset.sum_eq_single (e, 0) ?_
        fun hn => absurd (Finset.mem_antidiagonal.2 (add_zero e)) hn, hD, mul_one,
      coeff_derivative] at h'
    · have hu : (algebraMap ℚ R (e + 1)) * algebraMap ℚ R (1 / (e + 1)) = 1 := by
        rw [← map_mul, mul_one_div_cancel (Nat.cast_add_one_ne_zero e), map_one]
      rw [map_add, map_natCast, map_one] at hu
      rw [← mul_one (f.coeff _), ← hu, ← mul_assoc, h', zero_mul]
    · rintro ⟨i, j⟩ hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hi : i < e := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact absurd (by rw [← hp, add_zero]) hne
        · omega
      rw [coeff_derivative, ih _ (Nat.succ_lt_succ hi), zero_mul, zero_mul]

omit [DecidableEq ι] in
/-- The derivative of the value of the Gaussian alone is half the sum of the derivatives of the
entries times the values of one strut. -/
theorem derivative_gaussScalar (δ : R) (n : ℕ) (A : Matrix ι ι R[X]) :
    derivative (gaussScalar (C δ) n A) = C (algebraMap ℚ R (1 / 2)) * ∑ a, ∑ b,
      derivative (A a b) * gaussValue constantTerm (C δ) n A ![a, b] (cls R[X] strut) := by
  classical
  set N := n * Fintype.card ι + 1
  set B := fun m (q : ι × ι) =>
    gaussTerm constantTerm (C δ) n A m ![q.1, q.2] (cls R[X] strut)
  set T := fun m => ∑ p : Fin m → ι × ι, (∏ j, A (p j).1 (p j).2) *
    balancedSum constantTerm (C δ) n (strutColour p) (cls R[X] (struts m))
  have hconst : ∀ (m : ℕ) (p : Fin m → ι × ι),
      derivative (balancedSum constantTerm (C δ) n (strutColour p) (cls R[X] (struts m))) = 0 := by
    intro m p
    by_cases hp : IsBalanced n (strutColour p)
    · rw [balancedSum_of_isBalanced _ _ hp,
        show colourSum constantTerm (C δ) (strutColour p) (cls R[X] (struts m)) =
          C (strutsValue δ (strutColour p)) from (map_strutsValue C δ _).symm, derivative_C]
    · rw [balancedSum_of_not_isBalanced _ _ hp, map_zero]
  have hsplit : ∀ (m : ℕ) (j : Fin (m + 1)) (p : Fin (m + 1) → ι × ι),
      balancedSum constantTerm (C δ) n (strutColour p) (cls R[X] (struts (m + 1))) =
        balancedSum constantTerm (C δ) n
          (Sum.elim ![(p j).1, (p j).2] (strutColour fun i => p (j.succAbove i)))
          (unionCls R[X] (cls R[X] strut) (cls R[X] (struts m))) := by
    intro m j p
    rw [cls_struts_succ j, unionCls_comm (cls R[X] strut), mapLegsCls_trans]
    refine balancedSum_mapLegsCls _ _ _ _ ?_ _
    rintro (k | ⟨i, k⟩)
    · fin_cases k <;> simp [strutSplit, strutColour]
    · simp [strutSplit, strutColour]
  have hT : ∀ m, derivative (T (m + 1)) =
      (m + 1 : ℕ) * ∑ q : ι × ι, derivative (A q.1 q.2) * B m q := by
    intro m
    simp only [T, map_sum, derivative_mul, hconst, mul_zero, add_zero, derivative_prod_finset,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      ((Finset.sum_const _).trans (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [← (Fin.insertNthEquiv (fun _ => ι × ι) j).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [B, gaussTerm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsplit m j, Finset.prod_congr (s₂ := (Finset.univ : Finset (Fin m)).map
      (Fin.succAboveEmb j)) (by
        ext i
        induction i using Fin.succAboveCases j <;> simp [Fin.succAbove_ne]) fun i _ => rfl,
      Finset.prod_map]
    simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, Fin.coe_succAboveEmb, smul_eq_mul]
    ring
  have hcoeff : ∀ m : ℕ, gaussCoeff R[X] (m + 1) * (m + 1 : ℕ) =
      C (algebraMap ℚ R (1 / 2)) * gaussCoeff R[X] m := by
    intro m
    conv_rhs => rw [← gaussCoeff_succ]
    rw [show C (algebraMap ℚ R (1 / 2)) = algebraMap ℚ R[X] (1 / 2) from rfl]
    calc gaussCoeff R[X] (m + 1) * (m + 1 : ℕ)
        = algebraMap ℚ R[X] (1 / 2 * 2) * (gaussCoeff R[X] (m + 1) * (m + 1 : ℕ)) := by
          norm_num
      _ = _ := by rw [map_mul, map_ofNat]; ring
  have hc : ∀ m, derivative (gaussCoeff R[X] m) = 0 := fun m => by
    rw [← map_gaussCoeff (C : R →+* R[X]) m, derivative_C]
  rw [gaussScalar_eq_sum (C δ) n A (N := N + 1) (Nat.le_succ _), map_sum,
    Finset.sum_range_succ']
  have h0 : derivative (gaussCoeff R[X] 0 * T 0) = 0 := by
    simp [T, derivative_mul, hc, hconst]
  rw [h0, add_zero, Finset.sum_congr rfl fun m _ => by
    rw [derivative_mul, hc, zero_mul, zero_add, hT, ← mul_assoc, hcoeff, mul_assoc],
    ← Finset.mul_sum]
  refine congrArg _ ?_
  simp only [gaussValue, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _

omit [DecidableEq ι] in
/-- Integration by parts for one strut: its values times the matrix are a multiple of the value of
the Gaussian alone. -/
theorem mul_gaussValue_strut [DecidableEq ι] {δ : R} {n : ℕ}
    (hφ : ∀ (J : Type) [Fintype J], Fintype.card J = 2 * n + 2 →
      ∀ v : LeggedSpace R (J ⊕ Empty), constantTerm (joinAllPairings R J Empty δ v) = 0)
    {A : Matrix ι ι R} (hA : A.IsSymm) :
    A * Matrix.of (fun a b => gaussValue constantTerm δ n A ![a, b] (cls R strut)) =
      (-(δ * gaussScalar δ n A)) • (1 : Matrix ι ι R) := by
  refine Matrix.ext fun b a => ?_
  have h := gaussValue_by_parts hφ hA ![b, a] (0 : Fin 2) b (cls R strut)
  have hu : ∀ y, Function.update ![b, a] 0 y = ![y, a] := fun y => by
    funext k
    fin_cases k <;> simp
  simp only [hu, smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single (⟨1, Fin.zero_ne_one, rfl⟩ : {y : Fin 2 // (0 : Fin 2) ≠ y ∧
      ![a, a] y = a}) ?_ fun hn => absurd (Finset.mem_univ _) hn] at h
    · let f : Empty ≃ {k : Fin 2 // k ≠ 0 ∧ k ≠ 1} :=
        @Equiv.equivOfIsEmpty _ _ _
          ⟨fun k => (by decide : ∀ x : Fin 2, ¬ (x ≠ 0 ∧ x ≠ 1)) k.1 k.2⟩
      rw [← mapLegsCls_refl (cls R strut)] at h
      rw [joinPair_strut δ (Equiv.refl _) Fin.zero_ne_one f, map_smul,
        gaussValue_mapLegsCls n A f (c := Empty.elim) fun l => l.elim, smul_eq_mul,
        mapLegsCls_refl] at h
      rw [if_pos rfl, mul_one]
      exact eq_neg_of_add_eq_zero_left h
    · rintro ⟨y, hy, hy'⟩ - hne
      refine absurd (Subtype.ext ?_) hne
      exact (by decide : ∀ k : Fin 2, 0 ≠ k → k = 1) y hy
  · rw [Finset.sum_eq_zero (f := fun y : {y : Fin 2 // (0 : Fin 2) ≠ y ∧ ![b, a] y = b} => _)
      fun y _ => ?_, add_zero] at h
    · rw [if_neg (Ne.symm hab), mul_zero]
      exact h
    · obtain ⟨y, hy, hyb⟩ := y
      fin_cases y
      · exact absurd rfl hy
      · exact absurd hyb hab

/-- **The value of the Gaussian alone.** With a circle counting `-2n` it is `det(-Λ)^n`. -/
theorem gaussScalar_eq_det (n : ℕ) {Λ : Matrix ι ι R} (hΛ : Λ.IsSymm) :
    gaussScalar (-(2 * n : R)) n Λ = (-Λ).det ^ n := by
  set δ : R := -(2 * n : R)
  have hCδ : C δ = -(2 * n : R[X]) := by simp [δ, map_ofNat]
  set A : Matrix ι ι R[X] := (1 : Matrix ι ι R).map C + (X : R[X]) • (Λ - 1).map C
  have hsymm : A.IsSymm :=
    (Matrix.isSymm_one.map C).add (((hΛ.sub Matrix.isSymm_one).map C).smul _)
  set g := gaussScalar (C δ) n A
  set G : Matrix ι ι R[X] :=
    Matrix.of fun a b => gaussValue constantTerm (C δ) n A ![a, b] (cls R[X] strut)
  set D := A.det
  have hparts : A * G = (-(C δ * g)) • 1 :=
    mul_gaussValue_strut (fun J _ hJ v => by
      rw [hCδ]
      exact constantTerm_joinAllPairings n J hJ v) hsymm
  have hDG : ∀ a b, D * G a b = (2 * n : R[X]) * g * A.adjugate a b := by
    have h := congrArg (A.adjugate * ·) hparts
    simp only [← mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, mul_one, smul_mul_assoc,
      one_mul] at h
    intro a b
    have h' := congrFun (congrFun h a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at h'
    rw [h', hCδ]
    ring
  have hdA : ∀ a b, derivative (A b a) = derivative (A a b) := fun a b => by rw [hsymm.apply]
  have hg : derivative g * D = (n : R[X]) * g * derivative D := by
    rw [derivative_gaussScalar, derivative_det, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hdA a b]
    calc C (algebraMap ℚ R (1 / 2)) * (derivative (A a b) * G a b) * D
        = algebraMap ℚ R[X] (1 / 2) * derivative (A a b) * (D * G a b) := by
          rw [show C (algebraMap ℚ R (1 / 2)) = algebraMap ℚ R[X] (1 / 2) from rfl]
          ring
      _ = algebraMap ℚ R[X] (1 / 2 * 2) * ((n : R[X]) * g * (derivative (A a b) *
            A.adjugate a b)) := by
          rw [hDG, map_mul, map_ofNat]
          ring
      _ = _ := by norm_num
  have hh : derivative (D ^ n) * D = (n : R[X]) * D ^ n * derivative D := by
    rcases n with _ | k
    · simp
    · rw [derivative_pow_succ, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      ring
  have h₀ : A.map (evalRingHom 0) = 1 := Matrix.ext fun a b => by
    simp [A, Matrix.one_apply, apply_ite (eval (0 : R))]
  have h₁ : A.map (evalRingHom 1) = Λ := Matrix.ext fun a b => by
    simp [A, Matrix.one_apply, apply_ite (eval (1 : R))]
  have hg₀ : g.coeff 0 = (-1) ^ (n * Fintype.card ι) := by
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, map_gaussScalar, h₀, coe_evalRingHom, eval_C]
    exact gaussScalar_one n
  have hD₀ : D.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, h₀,
      Matrix.det_one]
  have key : g - C ((-1) ^ (n * Fintype.card ι)) * D ^ n = 0 := by
    refine eq_zero_of_derivative_mul n ?_ hD₀ ?_
    · rw [coeff_sub, coeff_C_mul, hg₀, coeff_zero_eq_eval_zero, eval_pow,
        ← coeff_zero_eq_eval_zero, hD₀, one_pow, mul_one, sub_self]
    · rw [map_sub, derivative_C_mul, sub_mul, mul_assoc, hg, hh]
      ring
  have h := congrArg (evalRingHom 1) (sub_eq_zero.1 key)
  have hD₁ : evalRingHom 1 D = Λ.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h₁]
  rw [map_gaussScalar, h₁, map_mul] at h
  simp only [map_pow, hD₁] at h
  simp only [coe_evalRingHom, eval_C] at h
  rw [h, Matrix.det_neg, mul_pow, ← pow_mul, mul_comm n]

end Canon.FiniteType.LeggedGraph

end
