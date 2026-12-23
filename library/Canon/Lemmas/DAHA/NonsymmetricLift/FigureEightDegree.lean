/-
The degree of the determinant which moves three generators of a lattice of figure-eight sequences
into the peripheral translates of the coloured Jones function.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightLattice
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# A bound on the degree of the change to the peripheral translates

The peripheral translates `u`, `(Y + Y⁻¹) u`, `(X Y + X⁻¹ Y⁻¹) u` of the coloured Jones function
have an antisymmetric determinant of degree six in the basis `p`, `u`, `v`. The matrix expressing
them by three generators over the polynomials in `X + X⁻¹` has a symmetric determinant, so the
generators carry an antisymmetric factor and at most degree five is left.

## Main results

* `DAHA.RankOne.FigureEight.IsLattice.natDegree_det_le_five`
-/

open scoped LaurentPolynomial
open LaurentPolynomial (C T)

noncomputable section

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The top coefficient of a product is the product of the top coefficients. -/
theorem coeff_mul_add_of_forall_lt {f g : R[T;T⁻¹]} {a b : ℤ} (hf : ∀ i, a < i → f.coeff i = 0)
    (hg : ∀ i, b < i → g.coeff i = 0) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b ∧ ∀ i, a + b < i → (f * g).coeff i = 0 := by
  classical
  have hfs : ∀ i ∈ f.coeff.support, i ≤ a := fun i hi =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hi (hf i h)
  have hgs : ∀ i ∈ g.coeff.support, i ≤ b := fun i hi =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hi (hg i h)
  refine ⟨?_, fun i hi => ?_⟩
  · simp_rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b, if_pos rfl]
    · exact fun j hj hne => if_neg fun h => hne (by omega)
    · intro h
      rw [if_pos rfl, Finsupp.notMem_support_iff.1 h, mul_zero]
    · exact fun j hj hne => Finset.sum_eq_zero fun k hk => if_neg fun h => hne (by
        have := hfs j hj
        have := hgs k hk
        omega)
    · exact fun h => Finset.sum_eq_zero fun k _ => by
        rw [Finsupp.notMem_support_iff.1 h, zero_mul, ite_self]
  · simp_rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    exact Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => if_neg fun h => by
      have := hfs j hj
      have := hgs k hk
      omega

/-- A monomial has no terms in other degrees. -/
theorem coeff_C_mul_T_of_ne (r : R) {m i : ℤ} (h : i ≠ m) : (C r * T m).coeff i = 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h]

end LaurentPolynomial

namespace DAHA.RankOne.FigureEight

/-- Above the degree a polynomial in `T + T⁻¹` has no terms and at the degree the leading one. -/
theorem coeff_inX (P : Polynomial ℂ[T;T⁻¹]) :
    (inX P).coeff P.natDegree = P.leadingCoeff ∧
      ∀ i, (P.natDegree : ℤ) < i → (inX P).coeff i = 0 := by
  have hpow : ∀ k : ℕ, ((T 1 + T (-1) : ℂ[T;T⁻¹][T;T⁻¹]) ^ k).coeff k = 1 ∧
      ∀ i, (k : ℤ) < i → ((T 1 + T (-1) : ℂ[T;T⁻¹][T;T⁻¹]) ^ k).coeff i = 0 := fun k => by
    induction k with
    | zero =>
      refine ⟨by simp, fun i hi => ?_⟩
      rw [pow_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (by omega)]
    | succ k ih =>
      have h1 : ∀ i : ℤ, 1 < i → (T 1 + T (-1) : ℂ[T;T⁻¹][T;T⁻¹]).coeff i = 0 := fun i hi => by
        simp [show (1:ℤ) ≠ i by omega, show (-1:ℤ) ≠ i by omega]
      obtain ⟨e1, e2⟩ := LaurentPolynomial.coeff_mul_add_of_forall_lt ih.2 h1
      rw [← pow_succ] at e1 e2
      refine ⟨?_, fun i hi => e2 i (by push_cast at hi; omega)⟩
      push_cast
      rw [e1, ih.1]
      simp
  have hcoeff : ∀ i : ℤ, (inX P).coeff i = ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * ((T 1 + T (-1) : ℂ[T;T⁻¹][T;T⁻¹]) ^ k).coeff i := fun i => by
    rw [inX, Polynomial.aeval_eq_sum_range]
    simp
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hcoeff, Finset.sum_range_succ, (hpow _).1, mul_one, Finset.sum_eq_zero, zero_add,
      Polynomial.coeff_natDegree]
    intro k hk
    rw [(hpow k).2 _ (by simpa using hk), mul_zero]
  · rw [hcoeff]
    exact Finset.sum_eq_zero fun k hk => by
      rw [(hpow k).2 _ (by have := Finset.mem_range.1 hk; omega), mul_zero]

/-- Polynomials in `T + T⁻¹` are fixed by inverting the variable. -/
theorem invert_inX (P : Polynomial ℂ[T;T⁻¹]) : LaurentPolynomial.invert (inX P) = inX P := by
  show (LaurentPolynomial.invert : ℂ[T;T⁻¹][T;T⁻¹] ≃ₐ[_] _).toAlgHom (inX P) = inX P
  rw [inX, ← Polynomial.aeval_algHom_apply]
  simp [add_comm]

variable {F : Type*} [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F]
  {t : ℂ[T;T⁻¹]ˣ} {L : Submodule ℂ[T;T⁻¹] (ℤ → F)} {l : Fin 3 → ℤ → F}

/-- The coefficients of the three translates in the basis `p`, `u`, `v`. -/
def translateMatrix (t : ℂ[T;T⁻¹]ˣ) : Matrix (Fin 3) (Fin 3) ℂ[T;T⁻¹][T;T⁻¹] :=
  let b := coeffB t
  let b' := LaurentPolynomial.invert (coeffB t)
  let a := coeffA t
  let a' := LaurentPolynomial.invert (coeffA t)
  !![0, 1, 0; -(T 1 * b) + T (-1) * b', a + a', b + b';
    -(T 2 * b) + T (-2) * b', T 1 * a + T (-1) * a', T 1 * b + T (-1) * b']

/-- The determinant of the translates. -/
theorem det_translateMatrix (t : ℂ[T;T⁻¹]ˣ) : (translateMatrix t).det =
    coeffB t * LaurentPolynomial.invert (coeffB t) * (T (-2) - T 2) := by
  have e : ∀ i j : ℤ, (T i : ℂ[T;T⁻¹][T;T⁻¹]) * T j = T (i + j) := fun i j =>
    (LaurentPolynomial.T_add i j).symm
  simp [translateMatrix, Matrix.det_fin_three]
  ring_nf
  simp only [sq, e, mul_assoc]
  norm_num

/-- **The degree bound.** -/
theorem IsLattice.natDegree_det_le_five (h : IsLattice t L l) (ht : (t : ℂ[T;T⁻¹]) = T 1)
    (c : Matrix (Fin 3) (Fin 3) (Polynomial ℂ[T;T⁻¹]))
    (hc : ∀ i, ![empty (param F t), (seqRep F t).symm 0 1 (empty (param F t)),
      (seqRep F t).symm 1 1 (empty (param F t))] i = ∑ j, seqEval F t (inX (c i j)) * l j) :
    c.det ≠ 0 ∧ c.det.natDegree ≤ 5 := by
  have hQ := param_zpow_ne_one (F := F) t ht
  obtain ⟨r, hr, hrL⟩ := h.exists_smul_mem_combination ht
  choose N hN using fun j => hrL _ ((seqRep F t).le_lift h.fixed h.symm_mem (h.gen_mem j))
  have hM : ∀ i, ![empty (param F t), (seqRep F t).symm 0 1 (empty (param F t)),
      (seqRep F t).symm 1 1 (empty (param F t))] i = combination F t (translateMatrix t i) := by
    have hX : ∀ i w, (seqRep F t).mono i 1 w = seqEval F t (T i) * (seqRep F t).mono 0 1 w :=
      fun i w => funext fun n => by simp [seqRep_mono_apply, seqEval_T]
    have hsymm : ∀ i, (seqRep F t).symm i 1 (empty (param F t)) =
        seqEval F t (T i) * (seqRep F t).mono 0 1 (empty (param F t)) +
          (seqRep F t).s (seqEval F t (T i) * (seqRep F t).mono 0 1 (empty (param F t))) :=
      fun i => by
        rw [← hX, ← TorusRep.e_mono_apply_of_fixed _ _ _ (s_empty t), TorusRep.e_apply]
    intro i
    fin_cases i
    · simp [translateMatrix, combination_apply]
    all_goals
      simp only [Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, hsymm, Y_empty_eq hQ,
        combination_apply, translateMatrix, Matrix.of_apply, mul_add, ← mul_assoc, ← map_mul]
      simp only [map_add (seqRep F t).s, seqRep_s_mul]
      simp only [map_mul, map_add, map_neg, s_unknot, s_empty, s_extra hQ,
        LaurentPolynomial.invert_T,
        show (T 2 : ℂ[T;T⁻¹][T;T⁻¹]) = T 1 * T 1 by rw [← LaurentPolynomial.T_add]; rfl,
        show (T (-2) : ℂ[T;T⁻¹][T;T⁻¹]) = T (-1) * T (-1) by
          rw [← LaurentPolynomial.T_add]; rfl]
      try simp only [neg_zero, LaurentPolynomial.T_zero, map_one]
      ring
  have heq : C r • translateMatrix t = c.map inX * Matrix.of N := by
    refine Matrix.ext fun i k => congrFun (combination_injective (F := F) t ht
      (a₁ := (C r • translateMatrix t) i) (a₂ := (c.map inX * Matrix.of N) i) ?_) k
    have e1 : combination F t ((C r • translateMatrix t) i) =
        r • combination F t (translateMatrix t i) := by
      rw [← seqEval_C_mul, seqEval_mul_combination]
      rfl
    have e2 : combination F t ((c.map inX * Matrix.of N) i) =
        ∑ j, seqEval F t (inX (c i j)) * combination F t (N j) := by
      simp only [seqEval_mul_combination, ← map_sum]
      congr 1
    rw [e1, e2, ← hM, hc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hN, mul_smul_comm]
  have hdet := congrArg Matrix.det heq
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin, det_translateMatrix,
    show (c.map inX).det = inX c.det from
      ((Polynomial.aeval (T 1 + T (-1) : ℂ[T;T⁻¹][T;T⁻¹])).map_det c).symm] at hdet
  set g := (Matrix.of N).det
  set D := C r ^ 3 * (coeffB t * LaurentPolynomial.invert (coeffB t) * (T (-2) - T 2)) with hD
  have hanti : LaurentPolynomial.invert D = -D := by
    simp only [hD, map_mul, map_sub, map_pow, LaurentPolynomial.invert_T,
      LaurentPolynomial.invert_C, LaurentPolynomial.involutive_invert _, neg_neg]
    ring
  have hb : coeffB t ≠ 0 := fun h0 => by
    have := eval_coeffB_ne_zero hQ 0
    rw [eval_coeffB_param, h0, map_zero] at this
    exact this rfl
  have hC : (C r : ℂ[T;T⁻¹][T;T⁻¹]) ≠ 0 := fun h0 => hr <| by
    have := congrArg (fun f : ℂ[T;T⁻¹][T;T⁻¹] => f.coeff 0) h0
    simpa using this
  have hT : (T (-2) - T 2 : ℂ[T;T⁻¹][T;T⁻¹]) ≠ 0 := fun h0 => by
    have := congrArg (fun f : ℂ[T;T⁻¹][T;T⁻¹] => f.coeff 2) h0
    simp at this
  have hD0 : D ≠ 0 := mul_ne_zero (pow_ne_zero 3 hC) (mul_ne_zero
    (mul_ne_zero hb fun h0 => hb (LaurentPolynomial.invert.injective
      (h0.trans (map_zero _).symm))) hT)
  have hP : inX c.det ≠ 0 := fun h0 => hD0 (by rw [hdet, h0, zero_mul])
  have hP0 : c.det ≠ 0 := fun h0 => hP (by rw [h0, inX, map_zero])
  refine ⟨hP0, ?_⟩
  have hg : LaurentPolynomial.invert g = -g := by
    refine mul_left_cancel₀ hP ?_
    have := hanti
    rw [hdet, map_mul, invert_inX] at this
    rw [this]; ring
  -- `g` has a term of positive degree
  obtain ⟨k, hk, hk0, hktop⟩ : ∃ k : ℤ, 0 < k ∧ g.coeff k ≠ 0 ∧ ∀ i, k < i → g.coeff i = 0 := by
    have hg0 : g ≠ 0 := fun h0 => hD0 (by rw [hdet, h0, mul_zero])
    have hne : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 =>
      hg0 (LaurentPolynomial.ext fun a => by simp [h0])
    refine ⟨g.coeff.support.max' hne, ?_, Finsupp.mem_support_iff.1 (Finset.max'_mem _ hne),
      fun i hi => Finsupp.notMem_support_iff.1 fun h' => (Finset.le_max' _ i h').not_gt hi⟩
    have hsymm : ∀ a, g.coeff (-a) = -g.coeff a := fun a => by
      have := congrArg (fun f : ℂ[T;T⁻¹][T;T⁻¹] => f.coeff a) hg
      simpa using this
    set a := g.coeff.support.max' hne with ha
    have ha0 : g.coeff a ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ hne)
    have hle : -a ≤ a := Finset.le_max' _ _ (Finsupp.mem_support_iff.2 (by
      rw [hsymm]; exact neg_ne_zero.2 ha0))
    refine lt_of_le_of_ne (by omega) fun h0 => ha0 ?_
    have := hsymm a
    rw [← h0, neg_zero, eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero] at this
    rw [← h0]
    refine this.resolve_left fun h2 => two_ne_zero (α := ℂ) ?_
    simpa [map_ofNat] using congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) h2
  by_contra hlt
  obtain ⟨e1, e2⟩ := coeff_inX c.det
  have htop := (LaurentPolynomial.coeff_mul_add_of_forall_lt e2 hktop).1
  rw [← hdet, e1] at htop
  have h0 : D.coeff ((c.det.natDegree : ℤ) + k) = 0 := by
    have hbound : ∀ i : ℤ, 6 < i → D.coeff i = 0 := by
      have hb1 : ∀ i : ℤ, 2 < i → (coeffB t).coeff i = 0 := fun i hi => by
        simp [coeffB, - map_pow, LaurentPolynomial.coeff_C_mul_T_of_ne, show i ≠ 2 by omega,
          show i ≠ -2 by omega]
      have hb2 : ∀ i : ℤ, 2 < i → (LaurentPolynomial.invert (coeffB t)).coeff i = 0 := fun i hi => by
        simp [coeffB, - map_pow, LaurentPolynomial.coeff_C_mul_T_of_ne, show i ≠ 2 by omega,
          show i ≠ -2 by omega]
      have hb3 : ∀ i : ℤ, 2 < i → (T (-2) - T 2 : ℂ[T;T⁻¹][T;T⁻¹]).coeff i = 0 := fun i hi => by
        simp [show (2:ℤ) ≠ i by omega, show (-2:ℤ) ≠ i by omega]
      have hb4 : ∀ i : ℤ, 0 < i → ((C r : ℂ[T;T⁻¹][T;T⁻¹]) ^ 3).coeff i = 0 := fun i hi => by
        rw [← map_pow, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (by omega)]
      have h12 := (LaurentPolynomial.coeff_mul_add_of_forall_lt hb1 hb2).2
      have h123 := (LaurentPolynomial.coeff_mul_add_of_forall_lt h12 hb3).2
      intro i hi
      exact (LaurentPolynomial.coeff_mul_add_of_forall_lt hb4 h123).2 i (by omega)
    exact hbound _ (by omega)
  rw [h0] at htop
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hP0) hk0 htop.symm

end DAHA.RankOne.FigureEight
