import Canon.FieldTheory.Finite.PolynomialFactorization
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace FiniteField

lemma two_eq_zero_zmodTwo : (2 : (ZMod 2)[X]) = 0 := by
  simpa using CharP.cast_eq_zero (ZMod 2)[X] 2

lemma natDegree_X_sq_add_X : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by compute_degree!

lemma monic_X_sq_add_X : (X ^ 2 + X : (ZMod 2)[X]).Monic :=
  monic_X_pow_add (by rw [degree_X]; norm_num)

lemma natDegree_X_sq_add_one : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!

lemma monic_X_sq_add_one : (X ^ 2 + 1 : (ZMod 2)[X]).Monic :=
  monic_X_pow_add (by rw [degree_one]; norm_num)

/-- Over `F_2`, `{X, X - 1}` solves the equal-degree instance `(X (X - 1), 1)`.
Catalogue: nt-def-equal-degree-factorization. -/
theorem isEqualDegreeFactorization_X_mul_X_sub_one :
    IsEqualDegreeFactorization 1 (X * (X - C 1) : (ZMod 2)[X]) {X, X - C 1} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]; norm_num
  · intro g hg
    rw [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact ⟨monic_X, irreducible_X, natDegree_X⟩
    · exact ⟨monic_X_sub_C 1, irreducible_X_sub_C 1, natDegree_X_sub_C 1⟩
  · rw [Finset.prod_insert, Finset.prod_singleton]
    rw [Finset.mem_singleton]
    intro h
    have := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
    simp at this

/-- Non-instance: the product `X (X - 1)` itself, of degree `2`, is not a solution of the instance
`(X (X - 1), 2)`, since it is reducible. Catalogue: nt-def-equal-degree-factorization. -/
theorem not_isEqualDegreeFactorization_reducible :
    ¬ IsEqualDegreeFactorization 2 (X * (X - C 1) : (ZMod 2)[X]) {X * (X - C 1)} := by
  rintro ⟨_, h, _⟩
  rcases (h _ (Finset.mem_singleton_self _)).2.1.isUnit_or_isUnit rfl with hu | hu
  · exact not_isUnit_X hu
  · exact not_isUnit_X_sub_C 1 hu

/-- Degenerate: the constant `1` (degree `0`) has no equal-degree factorization, not even the
empty one. Catalogue: nt-def-equal-degree-factorization. -/
theorem not_isEqualDegreeFactorization_one (k : ℕ) :
    ¬ IsEqualDegreeFactorization k (1 : (ZMod 2)[X]) ∅ := by
  rintro ⟨h, _, _⟩
  simp at h

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- For `q ^ k = 3` the odd-characteristic `M_k` is `X - 1`.
Catalogue: nt-not-the-polynomial-m-k-for-odd-characteristic. -/
theorem edfEulerPolynomial_zmod_three : edfEulerPolynomial (ZMod 3) 1 = X - 1 := by
  simp [edfEulerPolynomial]

/-- Over `F_5`, `M_1(2) = 2 ^ 2 - 1 = -2`: `2` is a non-square modulo `5`.
Catalogue: nt-not-the-polynomial-m-k-for-odd-characteristic. -/
theorem edfEulerPolynomial_zmod_five_eval_two :
    (edfEulerPolynomial (ZMod 5) 1).eval 2 = -2 := by
  simp only [edfEulerPolynomial, eval_sub, eval_pow, eval_X, eval_one, ZMod.card]
  decide

/-- For odd `q` and `α ∈ F` nonzero, `M_k(α) ∈ {0, -2}`.
Catalogue: nt-not-the-polynomial-m-k-for-odd-characteristic. -/
theorem edfEulerPolynomial_eval_of_ne_zero {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (k : ℕ) {α : F} (hα : α ≠ 0) :
    (edfEulerPolynomial F k).eval α = 0 ∨ (edfEulerPolynomial F k).eval α = -2 := by
  have h1 : α ^ (Fintype.card F ^ k - 1) = 1 := by
    have h := FiniteField.pow_card_pow k α
    have hpos : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow _ _ Fintype.card_pos
    rw [← Nat.sub_add_cancel hpos, pow_succ] at h
    exact mul_right_cancel₀ hα (h.trans (one_mul α).symm)
  obtain ⟨m, hm⟩ := Nat.Odd.sub_odd hq.pow odd_one (m := Fintype.card F ^ k)
  have hy : α ^ ((Fintype.card F ^ k - 1) / 2) * α ^ ((Fintype.card F ^ k - 1) / 2) = 1 := by
    rw [← pow_add, hm, show (m + m) / 2 + (m + m) / 2 = m + m by omega, ← hm, h1]
  simp only [edfEulerPolynomial, eval_sub, eval_pow, eval_X, eval_one]
  rcases mul_self_eq_one_iff.mp hy with h | h
  · left; rw [h, sub_self]
  · right; rw [h]; norm_num

/-- Over `F_2` with `k = 1` the trace polynomial is `X` (the trace of `F_2` over itself).
Catalogue: nt-not-trace-polynomial-m-k-for-characteristic-2-equal-degree-facto. -/
theorem edfTracePolynomial_zmod_two_one : edfTracePolynomial (ZMod 2) 1 = X := by
  rw [edfTracePolynomial, ZMod.card, Nat.log_pow (by norm_num)]
  simp

/-- Over `F_2` with `k = 2` the trace polynomial is `X + X ^ 2` (the trace of `F_4` over `F_2`).
Catalogue: nt-not-trace-polynomial-m-k-for-characteristic-2-equal-degree-facto. -/
theorem edfTracePolynomial_zmod_two_two : edfTracePolynomial (ZMod 2) 2 = X + X ^ 2 := by
  rw [edfTracePolynomial, ZMod.card, Nat.log_pow (by norm_num)]
  simp [Finset.sum_range_succ]

/-- Over `F_2`, the EDF split of `X ^ 2 + X` at `α = [X]` is `{X, X + 1}`.
Catalogue: nt-con-equal-degree-factorization. -/
theorem edfSplit_X_sq_add_X : edfSplit 1 (X ^ 2 + X : (ZMod 2)[X]) X = {X, X + 1} := by
  have hM : (if ringChar (ZMod 2) = 2 then edfTracePolynomial (ZMod 2) 1
      else edfEulerPolynomial (ZMod 2) 1) = X := by
    rw [ZMod.ringChar_zmod_n, if_pos rfl, edfTracePolynomial_zmod_two_one]
  have hmod : (X : (ZMod 2)[X]) %ₘ (X ^ 2 + X) = X := by
    rw [modByMonic_eq_self_iff monic_X_sq_add_X]
    exact degree_lt_degree (by rw [natDegree_X, natDegree_X_sq_add_X]; norm_num)
  have hgcd : EuclideanDomain.gcd (X : (ZMod 2)[X]) (X ^ 2 + X) = X :=
    EuclideanDomain.gcd_eq_left.mpr ⟨X + 1, by ring⟩
  have hne : ¬ ((X : (ZMod 2)[X]) = 1 ∨ (X : (ZMod 2)[X]) = X ^ 2 + X) := by
    rintro (h | h)
    · have := congrArg natDegree h; simp at this
    · have := congrArg natDegree h; rw [natDegree_X_sq_add_X, natDegree_X] at this; norm_num at this
  have hdiv : (X ^ 2 + X : (ZMod 2)[X]) /ₘ X = X + 1 := by
    rw [show (X ^ 2 + X : (ZMod 2)[X]) = X * (X + 1) by ring, mul_divByMonic_cancel_left _ monic_X]
  simp only [edfSplit, hM, X_comp, hmod, hgcd, monic_X.normalize_eq_self]
  rw [if_neg hne, hdiv]

/-- Over `F_2`, the EDF split of `X ^ 2 + X` at `α = [1]` fails: `gcd(M_1(1), h) = 1`.
Catalogue: nt-con-equal-degree-factorization. -/
theorem edfSplit_X_sq_add_X_one : edfSplit 1 (X ^ 2 + X : (ZMod 2)[X]) 1 = {X ^ 2 + X} := by
  have hM : (if ringChar (ZMod 2) = 2 then edfTracePolynomial (ZMod 2) 1
      else edfEulerPolynomial (ZMod 2) 1) = X := by
    rw [ZMod.ringChar_zmod_n, if_pos rfl, edfTracePolynomial_zmod_two_one]
  have hmod : (1 : (ZMod 2)[X]) %ₘ (X ^ 2 + X) = 1 := by
    rw [modByMonic_eq_self_iff monic_X_sq_add_X]
    exact degree_lt_degree (by rw [natDegree_one, natDegree_X_sq_add_X]; norm_num)
  simp only [edfSplit, hM, X_comp, hmod, EuclideanDomain.gcd_one_left, normalize_one]
  exact if_pos (Or.inl trivial)

/-- Over `F_2`, one round of Algorithm EDF on `(X ^ 2 + X, 1)` with `α = [X]` outputs the two
factors `{X, X + 1}`. Catalogue: nt-con-equal-degree-factorization. -/
theorem equalDegreeFactorization_X_sq_add_X :
    equalDegreeFactorization 1 (X ^ 2 + X : (ZMod 2)[X]) (fun _ _ => X) 1 = {X, X + 1} := by
  simp only [equalDegreeFactorization, Finset.card_singleton, natDegree_X_sq_add_X,
    Finset.singleton_biUnion]
  rw [if_neg (by norm_num), edfSplit_X_sq_add_X]

/-- The constants `F ⊆ E` lie in the Berlekamp subalgebra, for every `f`.
Catalogue: nt-def-berlekamp-subalgebra. -/
theorem algebraMap_mem_berlekampSubalgebra {F : Type*} [Field F] [Fintype F] (f : F[X]) (a : F) :
    algebraMap F (AdjoinRoot f) a ∈ berlekampSubalgebra F f := by
  rw [berlekampSubalgebra, AlgHom.mem_equalizer, coe_frobeniusAlgHom, AlgHom.id_apply]
  beta_reduce
  rw [← map_pow, FiniteField.pow_card]

/-- Test (`r = 2`): for `f = X (X + 1)` over `F_2`, the class `ξ` of `X` lies in `B`.
Catalogue: nt-def-berlekamp-subalgebra. -/
theorem root_mem_berlekampSubalgebra_X_sq_add_X :
    AdjoinRoot.root (X ^ 2 + X : (ZMod 2)[X]) ∈ berlekampSubalgebra (ZMod 2) (X ^ 2 + X) := by
  rw [berlekampSubalgebra, AlgHom.mem_equalizer, coe_frobeniusAlgHom, AlgHom.id_apply, ZMod.card]
  beta_reduce
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_mk]
  exact ⟨1, by linear_combination (-X) * two_eq_zero_zmodTwo⟩

/-- Test (`r = 1`, `B = F`): for `f = X ^ 2 + X + 1` irreducible over `F_2`, `E = F_4` and
`ξ ∉ B`. Catalogue: nt-def-berlekamp-subalgebra. -/
theorem root_not_mem_berlekampSubalgebra_X_sq_add_X_add_one :
    AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X]) ∉
      berlekampSubalgebra (ZMod 2) (X ^ 2 + X + 1) := by
  set f : (ZMod 2)[X] := X ^ 2 + X + 1 with hf
  rw [berlekampSubalgebra, AlgHom.mem_equalizer, coe_frobeniusAlgHom, AlgHom.id_apply, ZMod.card]
  beta_reduce
  intro h
  have h1 : AdjoinRoot.root f ^ 2 = AdjoinRoot.root f + 1 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk f), ← map_add, AdjoinRoot.mk_eq_mk]
    exact ⟨1, by rw [hf]; linear_combination (-(X + 1)) * two_eq_zero_zmodTwo⟩
  have h0 : (1 : AdjoinRoot f) = 0 := by linear_combination h - h1
  rw [← map_one (AdjoinRoot.mk f), AdjoinRoot.mk_eq_zero] at h0
  have hd := natDegree_le_of_dvd h0 one_ne_zero
  rw [natDegree_one, hf] at hd
  have : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  omega

/-- The kernel of `ρ = σ - id` is the Berlekamp subalgebra, for every `f`.
Catalogue: nt-con-the-f-linear-map-on-e. -/
theorem ker_berlekampMap {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    LinearMap.ker (berlekampMap F f) = Subalgebra.toSubmodule (berlekampSubalgebra F f) := by
  ext α
  simp [berlekampMap, berlekampSubalgebra, AlgHom.mem_equalizer, sub_eq_zero]

/-- For `f = X ^ 2` over `F_3`, `ρ(ξ) = ξ ^ 3 - ξ = -ξ`.
Catalogue: nt-con-the-f-linear-map-on-e. -/
theorem berlekampMap_root_X_sq_zmod_three :
    berlekampMap (ZMod 3) (X ^ 2) (AdjoinRoot.root (X ^ 2 : (ZMod 3)[X])) =
      -AdjoinRoot.root (X ^ 2 : (ZMod 3)[X]) := by
  have h2 : AdjoinRoot.root (X ^ 2 : (ZMod 3)[X]) ^ 2 = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have h3 : AdjoinRoot.root (X ^ 2 : (ZMod 3)[X]) ^ 3 = 0 := by
    calc AdjoinRoot.root (X ^ 2 : (ZMod 3)[X]) ^ 3
        = AdjoinRoot.root (X ^ 2 : (ZMod 3)[X]) ^ 2 * AdjoinRoot.root (X ^ 2 : (ZMod 3)[X]) := by
          ring
      _ = 0 := by rw [h2, zero_mul]
  simp [berlekampMap, h3]

/-- For `f = X ^ 2 + 1 = (X + 1) ^ 2` over `F_2`, `Q_{1,0} = 1`: row `1` is
`ρ(ξ) = ξ ^ 2 - ξ = 1 + ξ`.
Catalogue: nt-con-berlekamp-s-algorithm-stage-1-basis-for-the-berlekamp-subalg. -/
theorem berlekampMatrix_X_sq_add_one_one_zero :
    berlekampMatrix (X ^ 2 + 1 : (ZMod 2)[X]) ⟨1, by rw [natDegree_X_sq_add_one]; norm_num⟩
      ⟨0, by rw [natDegree_X_sq_add_one]; norm_num⟩ = 1 := by
  have hmod : (X ^ 2 : (ZMod 2)[X]) %ₘ (X ^ 2 + 1) = 1 :=
    (div_modByMonic_unique 1 1 monic_X_sq_add_one
      ⟨by linear_combination two_eq_zero_zmodTwo,
        degree_lt_degree (by rw [natDegree_one, natDegree_X_sq_add_one]; norm_num)⟩).2
  simp [berlekampMatrix, hmod]

/-- For `f = X ^ 2 + 1` over `F_2`, `Q_{1,1} = 1`: the coefficient of `ξ` in `ρ(ξ) = 1 + ξ`.
Catalogue: nt-con-berlekamp-s-algorithm-stage-1-basis-for-the-berlekamp-subalg. -/
theorem berlekampMatrix_X_sq_add_one_one_one :
    berlekampMatrix (X ^ 2 + 1 : (ZMod 2)[X]) ⟨1, by rw [natDegree_X_sq_add_one]; norm_num⟩
      ⟨1, by rw [natDegree_X_sq_add_one]; norm_num⟩ = 1 := by
  have hmod : (X ^ 2 : (ZMod 2)[X]) %ₘ (X ^ 2 + 1) = 1 :=
    (div_modByMonic_unique 1 1 monic_X_sq_add_one
      ⟨by linear_combination two_eq_zero_zmodTwo,
        degree_lt_degree (by rw [natDegree_one, natDegree_X_sq_add_one]; norm_num)⟩).2
  simp [berlekampMatrix, hmod, coeff_one]

/-- For every monic `f` of positive degree, `1` lies in the output space of Algorithm B1 (row `0`
of `Q` vanishes). Catalogue: nt-con-berlekamp-s-algorithm-stage-1-basis-for-the-berlekamp-subalg. -/
theorem one_mem_berlekampStageOne {F : Type*} [Field F] [Fintype F] {f : F[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) : (1 : AdjoinRoot f) ∈ berlekampStageOne f := by
  have hmod : (1 : F[X]) %ₘ f = 1 :=
    (modByMonic_eq_self_iff hf).mpr (degree_lt_degree (by rwa [natDegree_one]))
  refine ⟨Pi.single ⟨0, hd⟩ 1, ?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.single_vecMul]
    ext j
    simp only [berlekampMatrix, one_smul, Matrix.row, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply, zero_mul, pow_zero, hmod, coeff_one, Pi.zero_apply, Fin.ext_iff, eq_comm]
    split_ifs <;> simp
  · simp

/-- Test (`r = 2`): for `f = X (X + 1)` over `F_2`, `ξ` lies in the output space of B1 (row `1` of
`Q` vanishes). Catalogue: nt-con-berlekamp-s-algorithm-stage-1-basis-for-the-berlekamp-subalg. -/
theorem root_mem_berlekampStageOne_X_sq_add_X :
    AdjoinRoot.root (X ^ 2 + X : (ZMod 2)[X]) ∈ berlekampStageOne (X ^ 2 + X : (ZMod 2)[X]) := by
  have hmod : (X ^ 2 : (ZMod 2)[X]) %ₘ (X ^ 2 + X) = X :=
    (div_modByMonic_unique 1 X monic_X_sq_add_X
      ⟨by linear_combination X * two_eq_zero_zmodTwo,
        degree_lt_degree (by rw [natDegree_X, natDegree_X_sq_add_X]; norm_num)⟩).2
  refine ⟨Pi.single ⟨1, by rw [natDegree_X_sq_add_X]; norm_num⟩ 1, ?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.single_vecMul]
    ext j
    simp only [berlekampMatrix, one_smul, Matrix.row, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply, one_mul, ZMod.card, hmod, coeff_X, Pi.zero_apply, Fin.ext_iff, eq_comm]
    split_ifs <;> simp
  · simp

/-- Non-instance (`r = 1`): for `f = X ^ 2 + X + 1` irreducible over `F_2`, `ξ` does not lie in the
output space of B1 (column `0` of `Q` forces `v_1 = 0`, so the space is `F`).
Catalogue: nt-con-berlekamp-s-algorithm-stage-1-basis-for-the-berlekamp-subalg. -/
theorem root_not_mem_berlekampStageOne_X_sq_add_X_add_one :
    AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X]) ∉
      berlekampStageOne (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  set f : (ZMod 2)[X] := X ^ 2 + X + 1 with hf
  have hd : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hm : f.Monic := by rw [hf]; monicity!
  have hmod : (X ^ 2 : (ZMod 2)[X]) %ₘ f = X + 1 :=
    (div_modByMonic_unique 1 (X + 1) hm
      ⟨by rw [hf]; linear_combination (X + 1) * two_eq_zero_zmodTwo,
        degree_lt_degree (by
          rw [hd, show (X + 1 : (ZMod 2)[X]).natDegree = 1 by compute_degree!]; norm_num)⟩).2
  have hmod0 : (1 : (ZMod 2)[X]) %ₘ f = 1 :=
    (modByMonic_eq_self_iff hm).mpr (degree_lt_degree (by rw [hd, natDegree_one]; norm_num))
  rintro ⟨v, hv, hvξ⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hv
  let e : Fin 2 ≃ Fin f.natDegree := finCongr hd.symm
  have hv0 := congrFun hv (e 0)
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hv0
  rw [← Fintype.sum_equiv e (fun i => v (e i) * berlekampMatrix f (e i) (e 0))
    _ (fun _ => rfl), Fin.sum_univ_two] at hv0
  simp only [berlekampMatrix, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
    e, finCongr_apply, ZMod.card] at hv0
  simp only [Fin.val_cast, Fin.val_zero, Fin.val_one, zero_mul, one_mul, pow_zero, hmod0, hmod,
    coeff_one, coeff_add, coeff_X, if_true, sub_self, mul_zero, zero_add, Fin.ext_iff,
    Nat.one_ne_zero, if_false, sub_zero, mul_one] at hv0
  rw [Fintype.linearCombination_apply,
    ← Fintype.sum_equiv e (fun i => v (e i) • AdjoinRoot.root f ^ ((e i : Fin _) : ℕ)) _
      (fun _ => rfl), Fin.sum_univ_two] at hvξ
  simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    hv0, Algebra.smul_def, mul_one] at hvξ
  simp only [map_zero, zero_mul, add_zero] at hvξ
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_mk] at hvξ
  have hne : (C (v (Fin.cast hd.symm 0)) - X : (ZMod 2)[X]) ≠ 0 := fun h => by
    have := congrArg (coeff · 1) h; simp at this
  have := natDegree_le_of_dvd hvξ hne
  have h1 : (C (v (Fin.cast hd.symm 0)) - X : (ZMod 2)[X]).natDegree ≤ 1 := by compute_degree
  omega

/-- Over `F_2`, one round of Algorithm B2 on `X ^ 2 + X` with basis representatives `1, X` and
coins `(0, 1)` (so `g = X`) outputs the two factors `{X, X + 1}`.
Catalogue: nt-con-berlekamp-s-algorithm-stage-2-splitting-via-the-berlekamp-su. -/
theorem berlekampSplitting_X_sq_add_X :
    berlekampSplitting (X ^ 2 + X : (ZMod 2)[X]) ![1, X] (fun _ => ![0, 1]) 1 = {X, X + 1} := by
  simp only [berlekampSplitting, Finset.card_singleton, Finset.singleton_biUnion, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul, zero_add]
  rw [if_neg (by norm_num), edfSplit_X_sq_add_X]

/-- Over `F_2`, a round of Algorithm B2 on `X ^ 2 + X` with coins `(1, 0)` (so `g = 1`, a constant)
does not split. Catalogue: nt-con-berlekamp-s-algorithm-stage-2-splitting-via-the-berlekamp-su. -/
theorem berlekampSplitting_X_sq_add_X_const :
    berlekampSplitting (X ^ 2 + X : (ZMod 2)[X]) ![1, X] (fun _ => ![1, 0]) 1 = {X ^ 2 + X} := by
  simp only [berlekampSplitting, Finset.card_singleton, Finset.singleton_biUnion, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul, add_zero]
  rw [if_neg (by norm_num), edfSplit_X_sq_add_X_one]

end FiniteField
