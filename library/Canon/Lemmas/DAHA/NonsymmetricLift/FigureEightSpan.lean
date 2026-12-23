/-
The module spanned by the three sequences of the figure-eight knot.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightModel

/-!
# The span of the figure-eight sequences

The combinations of `p`, `u`, `v` with Laurent polynomial coefficients in `X` form a module
over the crossed quantum torus on which `(1 - q² X²)⁻¹ (1 - s Y)` is defined.

* `DAHA.RankOne.FigureEight.combination`: the combinations.
* `DAHA.RankOne.FigureEight.exists_one_sub_sY`: the divisibility.
-/

open scoped LaurentPolynomial
open LaurentPolynomial (C T)

namespace DAHA.RankOne.FigureEight

variable {R : Type*} [CommRing R] {F : Type*} [Field F] [Algebra R F] (q : Rˣ)

/-- The image of the parameter in the field. -/
abbrev param (F : Type*) [Field F] [Algebra R F] (q : Rˣ) : Fˣ :=
  Units.map (algebraMap R F : R →* F) q

/-- The three sequences. -/
noncomputable def basisSeq (F : Type*) [Field F] [Algebra R F] (q : Rˣ) : Fin 3 → ℤ → F :=
  ![unknot (param F q), empty (param F q), extra (param F q)]

/-- The combinations of the three sequences with Laurent polynomial coefficients in `X`. -/
noncomputable def combination (F : Type*) [Field F] [Algebra R F] (q : Rˣ) :
    (Fin 3 → R[T;T⁻¹]) →ₗ[R] (ℤ → F) where
  toFun g := ∑ j, seqEval F q (g j) * basisSeq F q j
  map_add' g h := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r g := by
    funext n
    simp [Algebra.smul_def, LaurentPolynomial.algebraMap_apply, seqEval_C, Finset.mul_sum,
      mul_assoc]

/-- A combination is the sum of the three sequences times the evaluated coefficients. -/
theorem combination_apply (g : Fin 3 → R[T;T⁻¹]) :
    combination F q g = seqEval F q (g 0) * unknot (param F q) +
      seqEval F q (g 1) * empty (param F q) + seqEval F q (g 2) * extra (param F q) :=
  (Fin.sum_univ_three fun j => seqEval F q (g j) * basisSeq F q j)

/-- Multiplying a combination by a Laurent polynomial multiplies its coefficients. -/
theorem seqEval_mul_combination (f : R[T;T⁻¹]) (g : Fin 3 → R[T;T⁻¹]) :
    seqEval F q f * combination F q g = combination F q fun j => f * g j := by
  simp only [combination_apply, map_mul]
  ring

/-- The combinations are closed under multiplication by Laurent polynomials in `X`. -/
theorem mul_mem_range (f : R[T;T⁻¹]) {w : ℤ → F} (hw : w ∈ LinearMap.range (combination F q)) :
    seqEval F q f * w ∈ LinearMap.range (combination F q) := by
  obtain ⟨g, rfl⟩ := hw
  exact ⟨_, (seqEval_mul_combination q f g).symm⟩

/-- The three sequences are combinations. -/
theorem basisSeq_mem (j : Fin 3) : basisSeq F q j ∈ LinearMap.range (combination F q) :=
  ⟨Pi.single j 1, by
    show ∑ i, seqEval F q ((Pi.single j 1 : Fin 3 → R[T;T⁻¹]) i) * basisSeq F q i = _
    rw [Finset.sum_eq_single j (fun i _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
    simp⟩

/-- The involution negates `p`. -/
theorem s_unknot : (seqRep F q).s (unknot (param F q)) = -unknot (param F q) :=
  rfl

/-- The involution fixes `u`. -/
theorem s_empty : (seqRep F q).s (empty (param F q)) = empty (param F q) :=
  funext fun n => by simp [seqRep_s_apply, empty, QHolonomic.figureEightSeq_neg]

/-- The shift `Y` negates `p`. -/
theorem Y_unknot : (seqRep F q).mono 0 1 (unknot (param F q)) = -unknot (param F q) := by
  rw [TorusRep.mono_zero_one]
  rfl

/-- The points of the image parameter are those of the parameter. -/
theorem seqPoint_param (n : ℤ) : seqPoint F (param F q) n = seqPoint F q n := by
  simp [seqPoint, param]

/-- The values of `a` are unchanged by passing to the image parameter. -/
theorem eval_coeffA_param (n : ℤ) :
    seqEval F (param F q) (coeffA (param F q)) n = seqEval F q (coeffA q) n := by
  simp [coeffA, seqEval_C, seqEval_T, seqPoint_param, param]

/-- The values of `a'` are unchanged by passing to the image parameter. -/
theorem eval_coeffA'_param (n : ℤ) :
    seqEval F (param F q) (coeffA' (param F q)) n = seqEval F q (coeffA' q) n := by
  simp [coeffA', seqEval_C, seqEval_T, seqPoint_param, param]

/-- The values of `b` are unchanged by passing to the image parameter. -/
theorem eval_coeffB_param (n : ℤ) :
    seqEval F (param F q) (coeffB (param F q)) n = seqEval F q (coeffB q) n := by
  simp [coeffB, seqEval_C, seqEval_T, seqPoint_param, param]

variable {q} (hQ : ∀ m : ℤ, m ≠ 0 → param F q ^ m ≠ 1)
include hQ

/-- The involution fixes `v`. -/
theorem s_extra : (seqRep F q).s (extra (param F q)) = extra (param F q) :=
  funext fun n => by rw [seqRep_s_apply, extra_neg hQ, neg_neg]

/-- The shift of `u` as a combination of the three sequences. -/
theorem Y_empty_eq : (seqRep F q).mono 0 1 (empty (param F q)) =
    combination F q ![-(T 1 * coeffB q), coeffA q, coeffB q] := by
  funext n
  rw [TorusRep.mono_zero_one, seqRep_Y_apply, Y_empty hQ, combination_apply, eval_coeffA_param,
    eval_coeffB_param, seqPoint_param]
  simp [seqEval_T]
  left
  ring

/-- The shift of `v` as a combination of the three sequences. -/
theorem Y_extra_eq : (seqRep F q).mono 0 1 (extra (param F q)) =
    combination F q ![C ((q : R) ^ 4) * T (-1) * coeffB q, -(C ((q : R) ^ 4) * coeffB q),
      coeffA' q] := by
  funext n
  rw [TorusRep.mono_zero_one, seqRep_Y_apply, Y_extra hQ, combination_apply, eval_coeffA'_param,
    eval_coeffB_param, seqPoint_param]
  simp [seqEval_T, seqEval_C, param, div_eq_mul_inv]
  ring

/-- The combinations are stable under the involution. -/
theorem s_mem_range {w : ℤ → F} (hw : w ∈ LinearMap.range (combination F q)) :
    (seqRep F q).s w ∈ LinearMap.range (combination F q) := by
  obtain ⟨g, rfl⟩ := hw
  refine ⟨![-LaurentPolynomial.invert (g 0), LaurentPolynomial.invert (g 1),
    LaurentPolynomial.invert (g 2)], ?_⟩
  rw [combination_apply q g]
  simp only [map_add, seqRep_s_mul, s_unknot, s_empty, s_extra hQ, combination_apply]
  simp

/-- The combinations are stable under the shift. -/
theorem Y_mem_range {w : ℤ → F} (hw : w ∈ LinearMap.range (combination F q)) :
    (seqRep F q).mono 0 1 w ∈ LinearMap.range (combination F q) := by
  obtain ⟨g, rfl⟩ := hw
  rw [combination_apply q g, map_add, map_add, seqRep_mono_mul, seqRep_mono_mul, seqRep_mono_mul]
  refine add_mem (add_mem (mul_mem_range q _ ?_) (mul_mem_range q _ ?_)) (mul_mem_range q _ ?_)
  · rw [Y_unknot]
    exact neg_mem (basisSeq_mem q 0)
  · exact ⟨_, (Y_empty_eq hQ).symm⟩
  · exact ⟨_, (Y_extra_eq hQ).symm⟩

/-- The combinations are stable under all monomials. -/
theorem mono_mem_range (i k : ℤ) {w : ℤ → F} (hw : w ∈ LinearMap.range (combination F q)) :
    (seqRep F q).mono i k w ∈ LinearMap.range (combination F q) := by
  have hX : ∀ w ∈ LinearMap.range (combination F q),
      (seqRep F q).mono i 0 w ∈ LinearMap.range (combination F q) := fun w hw => by
    have h : (seqRep F q).mono i 0 w = seqEval F q (T i) * w := funext fun n => by
      simp [seqRep_mono_apply, seqEval_T]
    rw [h]
    exact mul_mem_range q _ hw
  have hYi : ∀ w ∈ LinearMap.range (combination F q),
      (seqRep F q).mono 0 (-1) w ∈ LinearMap.range (combination F q) := fun w hw => by
    rw [show (seqRep F q).mono 0 (-1) w =
        (seqRep F q).s ((seqRep F q).mono 0 1 ((seqRep F q).s w)) by
      simp [TorusRep.s_mono_apply, TorusRep.s_s_apply]]
    exact s_mem_range hQ (Y_mem_range hQ (s_mem_range hQ hw))
  induction k generalizing w with
  | zero => exact hX w hw
  | succ k ih =>
    have h := ih (Y_mem_range hQ hw)
    simpa [TorusRep.mono_mono_apply] using h
  | pred k ih =>
    have h := ih (hYi w hw)
    simpa [TorusRep.mono_mono_apply, sub_eq_add_neg] using h

omit hQ in
/-- `1 - u` divides `1 - u ^ i` for a unit `u`. -/
theorem dvd_one_sub_zpow {S : Type*} [CommRing S] (u : Sˣ) (i : ℤ) :
    (1 : S) - (u : S) ∣ 1 - ((u ^ i : Sˣ) : S) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul,
      show ∀ a : S, (1 : S) - a * u = (1 - a) + a * (1 - u) from fun a => by ring]
    exact dvd_add ih (dvd_mul_left _ _)
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, show ∀ a : S, (1 : S) - a * ↑u⁻¹ =
      (1 - a) - a * ↑u⁻¹ * (1 - u) from fun a => by linear_combination (-a) * Units.inv_mul u]
    exact dvd_sub ih (dvd_mul_left _ _)

/-- `1 - s Y` maps the combinations into their multiples by `1 - q² X²`. -/
theorem exists_one_sub_sY (g : Fin 3 → R[T;T⁻¹]) :
    ∃ d, seqEval F q (1 - C ((q : R) ^ 2) * T 2) * combination F q d =
      combination F q g - (seqRep F q).s ((seqRep F q).mono 0 1 (combination F q g)) := by
  let m : R[T;T⁻¹] := 1 - C ((q : R) ^ 2) * T 2
  let τ : R[T;T⁻¹] → R[T;T⁻¹] := fun f =>
    LaurentPolynomial.invert (seqScaleVar (q ^ (-2 * (1 : ℤ))) f)
  have hdvd : ∀ f, m ∣ f - τ f := fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add f f' hf hf' =>
      simp only [τ, map_add] at hf hf' ⊢
      rw [add_sub_add_comm]
      exact dvd_add hf hf'
    | C_mul_T i r =>
      let u : (R[T;T⁻¹])ˣ := Units.map (C : R →+* R[T;T⁻¹]).toMonoidHom (q ^ (2 : ℤ)) *
        (LaurentPolynomial.isUnit_T (R := R) 1).unit ^ (2 : ℤ)
      have hu : ((u ^ i : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = C ((q ^ (2 * i) : Rˣ) : R) * T (2 * i) := by
        rw [mul_zpow, ← map_zpow, ← zpow_mul, ← zpow_mul, Units.val_mul, val_unit_T_zpow]
        rfl
      have hm : m = 1 - (u : R[T;T⁻¹]) := by
        show _ = 1 - ((Units.map _ _ * _ : (R[T;T⁻¹])ˣ) : R[T;T⁻¹])
        rw [Units.val_mul, val_unit_T_zpow, zpow_ofNat, Units.coe_map]
        simp [m]
      have hC : (C ((q ^ (2 * i) : Rˣ) : R) : R[T;T⁻¹]) * C ((q ^ (-2 * i) : Rˣ) : R) = 1 := by
        rw [← map_mul, ← Units.val_mul, ← zpow_add]
        simp
      have hT : (T (-i) : R[T;T⁻¹]) * T (2 * i) = T i := by
        rw [← LaurentPolynomial.T_add]
        congr 1
        ring
      have hτ : τ (C r * T i) = C r * C ((q ^ (-2 * i) : Rˣ) : R) * T (-i) := by
        simp only [τ, seqScaleVar_C_mul_T, ← zpow_mul, mul_one]
        simp [mul_assoc]
      rw [hτ, show C r * T i - C r * C ((q ^ (-2 * i) : Rˣ) : R) * T (-i) =
        -(C r * C ((q ^ (-2 * i) : Rˣ) : R) * T (-i)) *
          (1 - C ((q ^ (2 * i) : Rˣ) : R) * T (2 * i)) by
          linear_combination -(C r * T i) * hC -
            (C r * C ((q ^ (-2 * i) : Rˣ) : R) * C ((q ^ (2 * i) : Rˣ) : R)) * hT,
        ← hu, hm]
      exact dvd_mul_of_dvd_right (dvd_one_sub_zpow u i) _
  choose D hD using hdvd
  have hb : LaurentPolynomial.invert (coeffB q) =
      m * (-(C (((q ^ 2)⁻¹ : Rˣ) : R) * T (-2)) * (1 + C ((q : R) ^ 2) * T 2)) := by
    have hT : (T (-2) : R[T;T⁻¹]) * T 2 = 1 := by rw [← LaurentPolynomial.T_add]; simp
    have hC : C (((q ^ 2)⁻¹ : Rˣ) : R) * C ((q : R) ^ 2) = 1 := by
      rw [← map_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul, map_one]
    simp only [coeffB, map_add, map_neg, map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, m, neg_neg]
    linear_combination -(C ((q : R) ^ 2) * T 2 * T (-2) * T 2) * hC - C ((q : R) ^ 2) * T 2 * hT
  have ha : 1 - LaurentPolynomial.invert (coeffA q) =
      m * (C (((q ^ 2)⁻¹ : Rˣ) : R) * T (-4) * (1 + C ((q : R) ^ 2 - 1) * T 2)) := by
    have hT' : (T (-4) : R[T;T⁻¹]) * T 2 = T (-2) := by rw [← LaurentPolynomial.T_add]; rfl
    have hT : (T (-4) : R[T;T⁻¹]) * T 2 * T 2 = 1 := by
      rw [hT', ← LaurentPolynomial.T_add]
      exact LaurentPolynomial.T_zero
    have hC : C (((q ^ 2)⁻¹ : Rˣ) : R) * C ((q : R) ^ 2) = 1 := by
      rw [← map_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul, map_one]
    simp only [coeffA, map_add, map_neg, map_mul, map_sub, map_one, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, m]
    linear_combination (-(T (-4) * T 2 * T 2) + C ((q : R) ^ 2) * T (-4) * T 2 * T 2) * hC +
      (C ((q : R) ^ 2) - 1) * hT + C (((q ^ 2)⁻¹ : Rˣ) : R) * hT'
  have ha' : 1 - LaurentPolynomial.invert (coeffA' q) =
      m * (1 - C ((q : R) ^ 2) - C ((q : R) ^ 2) * C ((q : R) ^ 2) * T 2) := by
    simp only [coeffA', map_add, map_neg, map_mul, map_pow, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, m, neg_neg]
    rw [show (T 4 : R[T;T⁻¹]) = T 2 * T 2 by rw [← LaurentPolynomial.T_add]; rfl]
    ring
  let β := -(C (((q ^ 2)⁻¹ : Rˣ) : R) * T (-2)) * (1 + C ((q : R) ^ 2) * T 2)
  refine ⟨![D (g 0) - τ (g 1) * (T (-1) * β) + τ (g 2) * (C ((q : R) ^ 4) * T 1 * β),
    D (g 1) + τ (g 1) * (C (((q ^ 2)⁻¹ : Rˣ) : R) * T (-4) * (1 + C ((q : R) ^ 2 - 1) * T 2)) +
      τ (g 2) * (C ((q : R) ^ 4) * β),
    D (g 2) - τ (g 1) * β +
      τ (g 2) * (1 - C ((q : R) ^ 2) - C ((q : R) ^ 2) * C ((q : R) ^ 2) * T 2)], ?_⟩
  rw [combination_apply q g, map_add ((seqRep F q).mono 0 1), map_add ((seqRep F q).mono 0 1),
    seqRep_mono_mul, seqRep_mono_mul, seqRep_mono_mul, Y_unknot, Y_empty_eq hQ, Y_extra_eq hQ]
  simp only [combination_apply, Matrix.cons_val, map_add, seqRep_s_mul]
  simp only [map_neg, s_unknot, s_empty, s_extra hQ, neg_neg]
  have e : ∀ {a b : R[T;T⁻¹]}, a = b → seqEval F q a = seqEval F q b := fun h => congrArg _ h
  have h0 := e (hD (g 0))
  have h1 := e (hD (g 1))
  have h2 := e (hD (g 2))
  have hb' := e hb
  have ha1 := e ha
  have ha2 := e ha'
  simp only [map_mul, map_neg, map_sub, map_one, LaurentPolynomial.invert_C,
    LaurentPolynomial.invert_T, neg_neg, τ, m, β] at h0 h1 h2 hb' ha1 ha2 ⊢
  funext n
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, map_add, map_mul,
    map_sub, map_one, Pi.one_apply] at h0 h1 h2 hb' ha1 ha2 ⊢
  replace h0 := congrFun h0 n
  replace h1 := congrFun h1 n
  replace h2 := congrFun h2 n
  replace hb' := congrFun hb' n
  replace ha1 := congrFun ha1 n
  replace ha2 := congrFun ha2 n
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.one_apply]
    at h0 h1 h2 hb' ha1 ha2
  simp only [mul_one] at h0 h1 h2 ⊢
  generalize seqEval F q (LaurentPolynomial.invert (seqScaleVar (q ^ (-2 : ℤ)) (g 0))) n = τ0 at *
  generalize seqEval F q (LaurentPolynomial.invert (seqScaleVar (q ^ (-2 : ℤ)) (g 1))) n = τ1 at *
  generalize seqEval F q (LaurentPolynomial.invert (seqScaleVar (q ^ (-2 : ℤ)) (g 2))) n = τ2 at *
  linear_combination (-unknot (param F q) n) * h0 - empty (param F q) n * h1 -
    extra (param F q) n * h2 +
    ((τ1 * seqEval F q (T (-1)) n - τ2 * seqEval F q (C ((q : R) ^ 4)) n * seqEval F q (T 1) n) *
      unknot (param F q) n - τ2 * seqEval F q (C ((q : R) ^ 4)) n * empty (param F q) n +
      τ1 * extra (param F q) n) * hb' -
    τ1 * empty (param F q) n * ha1 - τ2 * extra (param F q) n * ha2

end DAHA.RankOne.FigureEight
