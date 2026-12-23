/-
The part with one loop of a presentation by an equivariant linking matrix.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.Denominator
import Canon.Lemmas.SkeinStructure.LoopExpansion.TraceLog

/-!
# The closed chains of an equivariant linking matrix

Let `W` be a Hermitian matrix of Laurent polynomials, invertible at `1`, and `A` minus the
inverse of `W (1)`.  If the part with one loop of `log χ⁻¹ I^fr(K)` consists of the wheels of the
unknot and of half the closed chains of the struts `A` and `D = W (e ^ x) - W (1)`, then `det W`
is `det W (1)` times the Alexander polynomial, and it is the denominator of the higher loop
parts.

## Main results

* `SkeinStructure.LoopExpansion.rescale_laurentExp`: inverting `t` changes `x` into `-x`.
* `SkeinStructure.LoopExpansion.coeff_trace_chain_of_odd`: closed chains are even.
* `SkeinStructure.LoopExpansion.exists_rational_of_linkingMatrix`: rationality from a matrix.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich Jacobi Matrix
open scoped Manifold

/-- Inverting `t` changes `x` into `-x`. -/
theorem rescale_laurentExp (p : LaurentPolynomial ℚ) :
    PowerSeries.rescale (-1 : ℂ) (laurentExp p) = laurentExp (LaurentPolynomial.invert p) := by
  have hu : Units.map (PowerSeries.rescale (-1 : ℂ)).toMonoidHom (PowerSeries.isUnit_exp ℂ).unit =
      (PowerSeries.isUnit_exp ℂ).unit⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
    rw [Units.val_mul, Units.coe_map, Units.val_one, IsUnit.unit_spec]
    change PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) * PowerSeries.exp ℂ = 1
    conv_lhs => arg 2; rw [← RingHom.id_apply (PowerSeries.exp ℂ), ← PowerSeries.rescale_one]
    rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T j c =>
    simp only [laurentExp, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, _root_.zpow_neg]
    rw [← _root_.inv_zpow, ← hu, ← map_zpow]
    congr 1
    ext d
    rw [PowerSeries.coeff_rescale, IsScalarTower.algebraMap_apply ℚ ℂ (PowerSeries ℂ),
      PowerSeries.algebraMap_eq, PowerSeries.coeff_C]
    split_ifs with h <;> simp [h]

/-- The constant term of `p (e ^ x)` is `p (1)`. -/
theorem constantCoeff_laurentExp (p : LaurentPolynomial ℚ) :
    PowerSeries.constantCoeff (laurentExp p) =
      ((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 p : ℚ) : ℂ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Rat.cast_add]
  | C_mul_T j c =>
    have h : PowerSeries.constantCoeff
        (((PowerSeries.isUnit_exp ℂ).unit ^ j : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
      have hu : Units.map PowerSeries.constantCoeff.toMonoidHom (PowerSeries.isUnit_exp ℂ).unit =
          (1 : ℂˣ) := Units.ext (by simp)
      have h := congrArg Units.val (map_zpow (Units.map PowerSeries.constantCoeff.toMonoidHom)
        (PowerSeries.isUnit_exp ℂ).unit j)
      rwa [hu, _root_.one_zpow, Units.val_one, Units.coe_map] at h
    simp only [laurentExp, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, h,
      mul_one, _root_.one_zpow, RingHom.id_apply]
    simp [IsScalarTower.algebraMap_apply ℚ ℂ (PowerSeries ℂ)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The traces of the closed chains of a Hermitian matrix are even series. -/
theorem coeff_trace_chain_of_odd {A : Matrix ι ι ℂ} (hA : A.transpose = A)
    {D : Matrix ι ι (PowerSeries ℂ)} (hD : ∀ i j, PowerSeries.rescale (-1 : ℂ) (D i j) = D j i)
    (n : ℕ) {d : ℕ} (hd : Odd d) :
    PowerSeries.coeff d ((A.map PowerSeries.C * D) ^ n).trace = 0 := by
  set P : Matrix ι ι (PowerSeries ℂ) := A.map PowerSeries.C
  have hP : P.transpose = P := by rw [← Matrix.transpose_map, hA]
  have hPr : (PowerSeries.rescale (-1 : ℂ)).mapMatrix P = P := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, P, PowerSeries.coeff_rescale,
      PowerSeries.coeff_C]
    split_ifs with h <;> simp [h]
  have hDr : (PowerSeries.rescale (-1 : ℂ)).mapMatrix D = D.transpose := Matrix.ext fun i j =>
    hD i j
  have hcomm : ((D * P) ^ n).trace = ((P * D) ^ n).trace := by
    cases n with
    | zero => simp
    | succ m =>
      have h : SemiconjBy P (D * P) (P * D) := by simp [SemiconjBy, Matrix.mul_assoc]
      rw [pow_succ (P * D) m, ← Matrix.mul_assoc, ← (h.pow_right m).eq, Matrix.trace_mul_cycle,
        ← pow_succ']
  have h : PowerSeries.rescale (-1 : ℂ) ((P * D) ^ n).trace = ((P * D) ^ n).trace := calc
    _ = ((PowerSeries.rescale (-1 : ℂ)).mapMatrix ((P * D) ^ n)).trace := by
      simp [Matrix.trace, map_sum]
    _ = ((D * P) ^ n).transpose.trace := by
      rw [map_pow, map_mul, hPr, hDr, Matrix.transpose_pow, Matrix.transpose_mul, hP]
    _ = _ := by rw [Matrix.trace_transpose, hcomm]
  have h1 := congrArg (PowerSeries.coeff d) h
  rw [PowerSeries.coeff_rescale, hd.neg_one_pow, neg_one_mul] at h1
  linear_combination (-1 / 2 : ℂ) * h1

/-- **Rationality from an equivariant linking matrix.** -/
theorem exists_rational_of_linkingMatrix
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    {Δ : LaurentPolynomial ℤ}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement Δ)
    {W : Matrix ι ι (LaurentPolynomial ℚ)} (hW : ∀ i j, LaurentPolynomial.invert (W i j) = W j i)
    {A : Matrix ι ι ℂ}
    (hA : A * W.map (fun p => ((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 p : ℚ) : ℂ)) = -1)
    {D : Matrix ι ι (PowerSeries ℂ)}
    (hD : ∀ i j, D i j = laurentExp (W i j) -
      PowerSeries.C ((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (W i j) : ℚ) : ℂ))
    (hwheels : ∀ d, GradedCompletion.component _ d
      (loopPart ℂ 1 (GradedCompletion.log (openIntegral K))) =
        (((modifiedBernoulli d : ℚ) : ℂ) + 1 / 2 * ∑ j ∈ Finset.range d,
          1 / ((j : ℂ) + 1) * PowerSeries.coeff d ((A.map PowerSeries.C * D) ^ (j + 1)).trace) •
          wheel ℂ d)
    {n : ℕ} (hn : (fun d => GradedCompletion.component _ d
        (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) ∈
      loopGraphSpan n (fractionMarks (laurentExp W.det))) :
    ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
      (∀ i, (M i).IsLoopGraph n) ∧
      (∀ i e, ∃ p : LaurentPolynomial ℚ,
        (M i).series e * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit Δ =
          LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit p) ∧
      ∀ d, GradedCompletion.component _ d
          (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
        ∑ i, ((M i).expand.1 d : OpenSpace ℂ) := by
  set e₁ : LaurentPolynomial ℚ →+* ℂ :=
    (Rat.castHom ℂ).comp (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1)
  set W₀ : Matrix ι ι ℂ := W.map e₁
  have hA₀ : A * W₀ = -1 := hA
  have hW₀ : W₀.transpose = W₀ := by
    ext i j
    simp only [W₀, Matrix.transpose_apply, Matrix.map_apply, ← hW i j, e₁, RingHom.comp_apply]
    congr 1
    induction W i j using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T k c => simp
  have hAinv : W₀⁻¹ = -A := Matrix.inv_eq_left_inv (by rw [Matrix.neg_mul, hA₀, neg_neg])
  have hAsymm : A.transpose = A := by
    rw [← neg_neg A, ← hAinv, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hW₀]
  have hDe : D = W.map laurentExp - W₀.map PowerSeries.C := by
    ext i j : 1
    exact hD i j
  have hDr : ∀ i j, PowerSeries.rescale (-1 : ℂ) (D i j) = D j i := fun i j => by
    rw [hD, hD, map_sub, rescale_laurentExp, hW]
    congr 1
    ext d
    have h := congrFun (congrFun hW₀ i) j
    simp only [W₀, Matrix.transpose_apply, Matrix.map_apply, e₁, RingHom.comp_apply,
      Rat.coe_castHom] at h
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C, PowerSeries.coeff_C, h]
    split_ifs with hd <;> simp [hd]
  set M : Matrix ι ι (PowerSeries ℂ) := -(A.map PowerSeries.C * D)
  have hM : ∀ i j, PowerSeries.constantCoeff (M i j) = 0 := fun i j => by
    simp [M, Matrix.mul_apply, hD, constantCoeff_laurentExp]
  set L : PowerSeries ℂ := PowerSeries.mk fun d => -∑ j ∈ Finset.range d,
    1 / ((j : ℂ) + 1) * PowerSeries.coeff d ((A.map PowerSeries.C * D) ^ (j + 1)).trace
  have hdet : (PowerSeries.exp ℂ).subst L = (1 + M).det := by
    refine exp_subst_eq_det_one_add hM fun d => ?_
    rw [PowerSeries.coeff_mk, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show M = (-1 : ℂ) • (A.map PowerSeries.C * D) from (neg_one_smul ℂ _).symm, smul_pow,
      Matrix.trace_smul, PowerSeries.coeff_smul, smul_eq_mul, pow_succ (-1 : ℂ)]
    rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> ring
  have hprod : (1 + M).det * PowerSeries.C W₀.det = laurentExp W.det := by
    have h1 : 1 + M = -(A.map PowerSeries.C) * W.map laurentExp := by
      have h2 : A.map PowerSeries.C * W₀.map PowerSeries.C =
          (-1 : Matrix ι ι (PowerSeries ℂ)) := by
        rw [← Matrix.map_mul, hA₀]
        exact map_neg (PowerSeries.C.mapMatrix) 1 |>.trans (by rw [map_one])
      simp only [M, hDe, Matrix.mul_sub, h2, Matrix.neg_mul]
      abel
    have h3 : (-(A.map PowerSeries.C)).det * PowerSeries.C W₀.det = 1 := by
      rw [RingHom.map_det, ← Matrix.det_mul, RingHom.mapMatrix_apply, Matrix.neg_mul,
        ← Matrix.map_mul, hA₀, ← RingHom.mapMatrix_apply, map_neg, map_one, neg_neg,
        Matrix.det_one]
    rw [h1, Matrix.det_mul, mul_right_comm, h3, one_mul, RingHom.map_det, RingHom.mapMatrix_apply]
  have hdet₀ : W₀.det = e₁ W.det := (RingHom.map_det e₁ W).symm
  have hne : W₀.det ≠ 0 := fun h => by
    have h' := congrArg Matrix.det hA₀
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_neg, Matrix.det_one, mul_one] at h'
    exact pow_ne_zero _ (by norm_num) h'.symm
  refine exists_rational_of_denominator hK hΔ
    (a := fun d => ((modifiedBernoulli d : ℚ) : ℂ) + 1 / 2 * ∑ j ∈ Finset.range d,
      1 / ((j : ℂ) + 1) * PowerSeries.coeff d ((A.map PowerSeries.C * D) ^ (j + 1)).trace)
    (by simp [modifiedBernoulli_zero]) (fun d hd => ?_) hwheels (q := W.det)
    (fun h => hne (by rw [hdet₀]; simp [e₁, h])) ?_ hn
  · simp [modifiedBernoulli_of_odd hd, coeff_trace_chain_of_odd hAsymm hDr _ hd]
  · have hsum : (PowerSeries.mk fun d => -2 * (((modifiedBernoulli d : ℚ) : ℂ) +
        1 / 2 * ∑ j ∈ Finset.range d,
          1 / ((j : ℂ) + 1) * PowerSeries.coeff d ((A.map PowerSeries.C * D) ^ (j + 1)).trace)) =
        (PowerSeries.mk fun d => -2 * ((modifiedBernoulli d : ℚ) : ℂ)) + L := by
      ext d
      simp only [L, map_add, PowerSeries.coeff_mk]
      ring
    rw [hsum, KnotsQuivers.exp_subst_add
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
          modifiedBernoulli_zero, Rat.cast_zero, mul_zero])
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
          Finset.range_zero, Finset.sum_empty, neg_zero]),
      Kontsevich.LoopExpansion.exp_subst_unknotWheels, hdet, ← hprod, hdet₀,
      PowerSeries.smul_eq_C_mul]
    simp only [e₁, RingHom.comp_apply, Rat.coe_castHom]
    ring

end SkeinStructure.LoopExpansion
