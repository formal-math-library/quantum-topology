/-
The figure-eight sequences over the complex Laurent polynomials in the parameter.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightGeneration
import Canon.Lemmas.DAHA.NonsymmetricLift.LaurentDivisibility
import Canon.Lemmas.QHolonomic.FigureEightFirstOrder
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral

/-!
# The figure-eight sequences over `ℂ[t, t⁻¹]`

With coefficients in the complex Laurent polynomials in the parameter the three sequences `p`,
`u`, `v` are independent, and so are `u`, `(Y + Y⁻¹) u` and `(X Y + X⁻¹ Y⁻¹) u`.  Combinations
over the fraction field are integral up to a constant.

* `DAHA.RankOne.FigureEight.combination_injective`
* `DAHA.RankOne.FigureEight.eq_zero_of_symm_relation`
* `DAHA.RankOne.FigureEight.exists_smul_eq_combination`
-/

open scoped LaurentPolynomial
open LaurentPolynomial (C T)

namespace DAHA.RankOne.FigureEight

variable {F : Type*} [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F]
  (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1)

omit [IsFractionRing ℂ[T;T⁻¹] F] in
/-- The coloured Jones function commutes with ring maps. -/
theorem figureEightSeq_param (n : ℤ) :
    empty (param F t) n = algebraMap ℂ[T;T⁻¹] F (QHolonomic.figureEightSeq t n) := by
  simp only [empty, QHolonomic.figureEightSeq, map_mul, map_sum, map_prod, map_sub, map_add,
    map_intCast, param, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]

include ht

/-- The parameter is no root of unity in the fraction field. -/
theorem param_zpow_ne_one (m : ℤ) (hm : m ≠ 0) : param F t ^ m ≠ 1 := fun h => by
  refine hm (QHolonomic.laurent_zpow_eq_one t ht (Units.ext
    (IsFractionRing.injective ℂ[T;T⁻¹] F ?_)))
  rw [← map_zpow] at h
  rw [Units.val_one, map_one]
  exact congrArg Units.val h

omit [IsFractionRing ℂ[T;T⁻¹] F] ht in
/-- The values of a Laurent polynomial in `X` lie in the ground ring. -/
theorem seqEval_eq_algebraMap (f : ℂ[T;T⁻¹][T;T⁻¹]) (n : ℤ) :
    seqEval F t f n = algebraMap ℂ[T;T⁻¹] F
      (LaurentPolynomial.eval₂ (RingHom.id _) (-t ^ (2 * n)) f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | C_mul_T i r =>
    simp only [map_mul, Pi.mul_apply, seqEval_C, seqEval_T, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, RingHom.id_apply]
    congr 1
    rw [seqPoint, ← map_zpow,
      show -(Units.map (algebraMap ℂ[T;T⁻¹] F : ℂ[T;T⁻¹] →* F) (t ^ (2 * n))) =
        Units.map (algebraMap ℂ[T;T⁻¹] F : ℂ[T;T⁻¹] →* F) (-t ^ (2 * n)) from Units.ext (by simp),
      ← map_zpow]
    rfl

/-- **Independence** of `p`, `u`, `v` over the Laurent polynomials in `X`. -/
theorem combination_injective : Function.Injective (combination F t) := by
  have hQ := param_zpow_ne_one (F := F) t ht
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  -- after multiplication by `b (t⁴ - 1)` only two consecutive values of `u` occur
  let c₀ := C ((t : ℂ[T;T⁻¹]) ^ 4 - 1) * (g 1 * coeffB t - g 2 * coeffA t)
  let c₁ := -(C ((t : ℂ[T;T⁻¹]) ^ 4 - 1) * g 2)
  let d := -(C ((t : ℂ[T;T⁻¹]) ^ 2) * (g 0 + T 1 * g 2) * coeffB t)
  have hrel : ∀ n, seqEval F t c₀ n * empty (param F t) n +
      seqEval F t c₁ n * empty (param F t) (n - 1) = seqEval F t d n := fun n => by
    have h := congrFun hg n
    rw [combination_apply] at h
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, extra, eval_coeffA_param,
      eval_coeffB_param, seqPoint_param, unknot_apply] at h
    have hb := eval_coeffB_ne_zero hQ n
    rw [eval_coeffB_param] at hb
    have hk := pow_four_sub_one_ne_zero hQ
    have hp : ((param F t : Fˣ) : F) = algebraMap ℂ[T;T⁻¹] F (t : ℂ[T;T⁻¹]) := rfl
    simp only [c₀, c₁, d, map_mul, map_neg, map_sub, map_add, Pi.mul_apply, Pi.neg_apply,
      Pi.sub_apply, Pi.add_apply, seqEval_T, map_pow, map_one, zpow_one, hp] at h hk ⊢
    simp only [Pi.pow_apply, Pi.one_apply, seqEval_C]
    field_simp at h
    linear_combination h
  have hrel' : ∀ n : ℤ, LaurentPolynomial.eval₂ (RingHom.id _) (-t ^ (2 * n))
        (seqScaleVar (t ^ (-2 * (-1 : ℤ))) c₀) * QHolonomic.figureEightSeq t (n + 1) +
      LaurentPolynomial.eval₂ (RingHom.id _) (-t ^ (2 * n))
        (seqScaleVar (t ^ (-2 * (-1 : ℤ))) c₁) * QHolonomic.figureEightSeq t n =
      LaurentPolynomial.eval₂ (RingHom.id _) (-t ^ (2 * n))
        (seqScaleVar (t ^ (-2 * (-1 : ℤ))) d) := fun n => by
    refine IsFractionRing.injective ℂ[T;T⁻¹] F ?_
    have h := hrel (n + 1)
    rw [add_sub_cancel_right] at h
    simp only [map_add, map_mul, ← seqEval_eq_algebraMap t, seqEval_seqScaleVar, sub_neg_eq_add,
      ← figureEightSeq_param]
    exact h
  obtain ⟨h0, h1, h2⟩ := QHolonomic.figureEightSeq_eq_zero_of_laurent_firstOrder t ht hrel'
  have hval : ∀ {f : ℂ[T;T⁻¹][T;T⁻¹]}, seqScaleVar (t ^ (-2 * (-1 : ℤ))) f = 0 →
      f = 0 := fun {f} h => by
    have hinj : ∀ a : ℂ[T;T⁻¹][T;T⁻¹], seqScaleVar (t ^ (-2 * (1 : ℤ)))
        (seqScaleVar (t ^ (-2 * (-1 : ℤ))) a) = a := fun a => by
      induction a using LaurentPolynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | C_mul_T i r =>
        rw [seqScaleVar_C_mul_T, seqScaleVar_C_mul_T, mul_assoc r, ← Units.val_mul, ← zpow_mul,
          ← zpow_mul, ← zpow_add, show -2 * -1 * i + -2 * 1 * i = 0 by ring, zpow_zero,
          Units.val_one, mul_one]
    rw [← hinj f, h, map_zero]
  have e4 : (C ((t : ℂ[T;T⁻¹]) ^ 4 - 1) : ℂ[T;T⁻¹][T;T⁻¹]) ≠ 0 := fun h => by
    have h4 := congrFun (congrArg (seqEval F t) h) 0
    rw [seqEval_C, map_zero, Pi.zero_apply, map_sub, map_pow, map_one] at h4
    exact pow_four_sub_one_ne_zero hQ h4
  have eB : coeffB t ≠ 0 := fun h => by
    have h5 := eval_coeffB_ne_zero hQ 0
    rw [eval_coeffB_param, h, map_zero] at h5
    exact h5 rfl
  have g2 : g 2 = 0 := by
    exact (mul_eq_zero.1 (neg_eq_zero.1 (hval h1))).resolve_left e4
  have g1 : g 1 = 0 := by
    have h3 := (mul_eq_zero.1 (hval h0)).resolve_left e4
    rw [g2, zero_mul, sub_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right eB
  have g0 : g 0 = 0 := by
    have ht2 : (C ((t : ℂ[T;T⁻¹]) ^ 2) : ℂ[T;T⁻¹][T;T⁻¹]) ≠ 0 :=
      ((Units.isUnit t).pow 2 |>.map C).ne_zero
    have h3 := (mul_eq_zero.1 (neg_eq_zero.1 (hval h2))).resolve_right eB
    rw [g2, mul_zero, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left ht2
  funext j
  fin_cases j <;> assumption

/-- `u`, `(Y + Y⁻¹) u` and `(X Y + X⁻¹ Y⁻¹) u` are independent. -/
theorem eq_zero_of_symm_relation {z : Fin 3 → ℂ[T;T⁻¹][T;T⁻¹]}
    (h : seqEval F t (z 0) * empty (param F t) +
      seqEval F t (z 1) * (seqRep F t).symm 0 1 (empty (param F t)) +
      seqEval F t (z 2) * (seqRep F t).symm 1 1 (empty (param F t)) = 0) : z = 0 := by
  have hQ := param_zpow_ne_one (F := F) t ht
  let b := coeffB t
  let b' := LaurentPolynomial.invert (coeffB t)
  let a := coeffA t
  let a' := LaurentPolynomial.invert (coeffA t)
  have h' : combination F t
      ![z 1 * (-(T 1 * b) + T (-1) * b') + z 2 * (-(T 1 * T 1 * b) + T (-1) * T (-1) * b'),
        z 0 + z 1 * (a + a') + z 2 * (T 1 * a + T (-1) * a'),
        z 1 * (b + b') + z 2 * (T 1 * b + T (-1) * b')] = 0 := by
    have hX : ∀ i w, (seqRep F t).mono i 1 w = seqEval F t (T i) * (seqRep F t).mono 0 1 w :=
      fun i w => funext fun n => by simp [seqRep_mono_apply, seqEval_T]
    rw [← h, ← TorusRep.e_mono_apply_of_fixed _ _ _ (s_empty t),
      ← TorusRep.e_mono_apply_of_fixed _ _ _ (s_empty t), TorusRep.e_apply, TorusRep.e_apply,
      hX 1, seqRep_s_mul, Y_empty_eq hQ, combination_apply, combination_apply]
    simp only [Matrix.cons_val, map_add (seqRep F t).s, seqRep_s_mul, b, b', a, a']
    simp only [map_neg, map_add, map_mul, s_unknot, s_empty, s_extra hQ,
      LaurentPolynomial.invert_T]
    ring
  have hz := (injective_iff_map_eq_zero _).1 (combination_injective t ht) _ h'
  have e0 := congrFun hz 0
  have e1 := congrFun hz 1
  have e2 := congrFun hz 2
  simp only [Matrix.cons_val, Pi.zero_apply] at e0 e1 e2
  have hT : (T 1 : ℂ[T;T⁻¹][T;T⁻¹]) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]
    simp
  have hb : b' ≠ 0 ∧ b ≠ 0 := by
    have h5 := eval_coeffB_ne_zero hQ 0
    rw [eval_coeffB_param] at h5
    refine ⟨fun h => h5 ?_, fun h => h5 ?_⟩
    · have := congrFun (congrArg (seqEval F t) h) 0
      simpa [b', seqEval_invert] using this
    · have := congrFun (congrArg (seqEval F t) h) 0
      simpa [b] using this
  have hd : (T 1 + T (-1) : ℂ[T;T⁻¹][T;T⁻¹]) ≠ 0 ∧ (T 1 - T (-1) : ℂ[T;T⁻¹][T;T⁻¹]) ≠ 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    · have h5 := congrArg (fun f : ℂ[T;T⁻¹][T;T⁻¹] => f.coeff 1) h
      simp at h5
  have k : (T 1 + T (-1)) * b' * (z 1 + z 2 * T (-1)) = 0 := by
    linear_combination e0 + T 1 * e2
  have k1 : z 1 + z 2 * T (-1) = 0 :=
    (mul_eq_zero.1 k).resolve_left (mul_ne_zero hd.1 hb.1)
  have k2 : z 2 = 0 := by
    refine (mul_eq_zero.1 (show z 2 * (b * (T 1 - T (-1))) = 0 from ?_)).resolve_right
      (mul_ne_zero hb.2 hd.2)
    linear_combination e2 - (b + b') * k1
  have k3 : z 1 = 0 := by simpa [k2] using k1
  have k4 : z 0 = 0 := by simpa [k2, k3] using e1
  funext j
  fin_cases j <;> assumption

omit ht in
/-- Combinations over the fraction field are integral up to a constant. -/
theorem exists_smul_eq_combination {w : ℤ → F}
    (hw : w ∈ LinearMap.range (combination F (param F t))) :
    ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧ r • w ∈ LinearMap.range (combination F t) := by
  obtain ⟨g, rfl⟩ := hw
  have hp : param F (param F t) = param F t := param_self
  have hb : ∀ j, basisSeq F (param F t) j = basisSeq F t j := fun j => by
    simp only [basisSeq, hp]
  show ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧
    r • (∑ j, seqEval F (param F t) (g j) * basisSeq F (param F t) j) ∈ _
  have key : ∀ (f : F[T;T⁻¹]) (w : ℤ → F), w ∈ LinearMap.range (combination F t) →
      ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧
        r • (seqEval F (param F t) f * w) ∈ LinearMap.range (combination F t) := by
    intro f w hw
    induction f using LaurentPolynomial.induction_on' with
    | add f f' hf hf' =>
      obtain ⟨r, hr, h⟩ := hf
      obtain ⟨r', hr', h'⟩ := hf'
      refine ⟨r * r', mul_ne_zero hr hr', ?_⟩
      rw [map_add, add_mul, smul_add]
      refine add_mem ?_ ?_
      · rw [mul_comm r, mul_smul]
        exact Submodule.smul_mem _ _ h
      · rw [mul_smul]
        exact Submodule.smul_mem _ _ h'
    | C_mul_T i x =>
      obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[T;T⁻¹]) x
      refine ⟨b, nonZeroDivisors.ne_zero hb0, ?_⟩
      have e : (b : ℂ[T;T⁻¹]) • (seqEval F (param F t)
          (C (algebraMap ℂ[T;T⁻¹] F a / algebraMap ℂ[T;T⁻¹] F b) * T i) * w) =
          seqEval F t (C a * T i) * w := by
        have hb1 : algebraMap ℂ[T;T⁻¹] F b ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective ℂ[T;T⁻¹] F)).2 (nonZeroDivisors.ne_zero hb0)
        funext n
        simp only [Pi.smul_apply, Pi.mul_apply, map_mul, seqEval_C, seqEval_T, seqPoint_param,
          Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
        field_simp
      rw [e]
      exact mul_mem_range t _ hw
  classical
  refine Finset.induction_on (motive := fun s => ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧
    r • (∑ j ∈ s, seqEval F (param F t) (g j) * basisSeq F (param F t) j) ∈
      LinearMap.range (combination F t)) Finset.univ ⟨1, one_ne_zero, by simp⟩ ?_
  intro j s hj ih
  obtain ⟨r, hr, h⟩ := ih
  obtain ⟨r', hr', h'⟩ := key (g j) _ (basisSeq_mem t j)
  refine ⟨r * r', mul_ne_zero hr hr', ?_⟩
  rw [Finset.sum_insert hj, hb, smul_add]
  refine add_mem ?_ ?_
  · rw [mul_smul]
    exact Submodule.smul_mem _ _ h'
  · rw [mul_comm r, mul_smul]
    exact Submodule.smul_mem _ _ h

end DAHA.RankOne.FigureEight
