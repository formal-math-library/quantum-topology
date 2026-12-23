/-
The mean of vector-valued Sobolev functions and the pairing of orders `s` and `t`.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Valued

/-!
# The mean, and pairings of Sobolev functions

The mean of a distribution with values in `V` is its coefficient of degree zero.  Followed by a
product it pairs the functions of order `s > 1/2` with those of order `t`, `|t| ≤ s`: for an
anisotropic bilinear form this is the pairing of a loop algebra with connections, whose values on
functions are integrals over the circle and whose only null vector on the right is zero.

## Main definitions

* `SobolevCircle.Vec.mean`: the mean.

## Main results

* `SobolevCircle.Vec.mean_eq_integral`, `SobolevCircle.Vec.mean_bilin_eq_integral`: the mean of a
  function and of a product of two functions.
* `SobolevCircle.Vec.eq_zero_of_forall_mean_bilin`: the pairing is nondegenerate.
-/

open Filter Function Topology Module MeasureTheory AddCircle
open scoped ComplexConjugate

noncomputable section

namespace SobolevCircle

namespace Space

variable {T : ℝ} [hT : Fact (0 < T)] {s t : ℝ}

/-- The mean of a function is its integral over a period. -/
theorem constCoeff_eq_integral (hs : 1 / 2 < s) (a : Space s) :
    constCoeff a = T⁻¹ * ∫ y in (0 : ℝ)..T, toFun (T := T) hs a (y : AddCircle T) := by
  refine Complex.ofReal_injective ?_
  rw [ofReal_constCoeff, ← fourierCoeff_toComplexFun (T := T) hs a 0,
    fourierCoeff_eq_intervalIntegral _ 0 0, zero_add, Complex.ofReal_mul,
    ← intervalIntegral.integral_ofReal, one_div, Complex.real_smul]
  refine congrArg _ (intervalIntegral.integral_congr fun y _ => ?_)
  simp [ofReal_toFun]

/-- The mean of a product with a truncation of one factor. -/
theorem constCoeff_mul_truncate_eq_zero (hs : 1 / 2 < s) (ht : |t| ≤ s) (b : Space t)
    (h : ∀ N : ℕ, constCoeff (mul hs ht (truncate N b : Space s) b) = 0) : b = 0 := by
  refine coeff_injective (funext fun n => ?_)
  have key : ((constCoeff (mul hs ht (truncate n.natAbs b : Space s) b) : ℝ) : ℂ) =
      ((∑ k ∈ Finset.Icc (-(n.natAbs : ℤ)) n.natAbs, Complex.normSq (coeff b k) : ℝ) : ℂ) := by
    rw [ofReal_constCoeff, coeff_mul, tsum_eq_sum (s := Finset.Icc (-(n.natAbs : ℤ)) n.natAbs)
      fun k hk => ?_, Complex.ofReal_sum]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [coeff_truncate, if_pos (by omega), zero_sub, ← conj_coeff, Complex.mul_conj]
    · rw [Finset.mem_Icc] at hk
      rw [coeff_truncate, if_neg (by omega), zero_mul]
  rw [h, Complex.ofReal_zero, eq_comm, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _] at key
  rw [coeff_zero]
  exact Complex.normSq_eq_zero.1 (key n (Finset.mem_Icc.2 (by omega)))

end Space

namespace Vec

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ U] {r s t : ℝ}

/-- The mean. -/
def mean : Vec V t →L[ℝ] V :=
  (coordEquiv V).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Space.constCoeff.comp (ContinuousLinearMap.proj i))

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
/-- The coordinates of the mean. -/
@[simp] theorem coord_mean (a : Vec V t) (i : Fin (finrank ℝ V)) :
    coordEquiv V (mean a) i = Space.constCoeff (a i) := by
  simp [mean]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
/-- The mean in a lower order. -/
@[simp] theorem mean_incl (h : t ≤ r) (a : Vec V r) : mean (incl h a) = mean a :=
  (coordEquiv V).injective (funext fun i => Complex.ofReal_injective (by
    simp [Space.ofReal_constCoeff]))

/-- The pairing in lower orders. -/
theorem mean_bilin_incl (B : V →L[ℝ] W →L[ℝ] U) {s' t' : ℝ} (hs : 1 / 2 < s) (hs' : 1 / 2 < s')
    (ht : |t| ≤ s) (ht' : |t'| ≤ s') (hts : |t'| ≤ s) (h : s' ≤ s) (h' : t' ≤ t) (a : Vec V s)
    (c : Vec W t) :
    mean (bilin B hs' ht' (incl h a) (incl h' c)) = mean (bilin B hs ht a c) := by
  rw [bilin_incl B hs hs' hts ht' h, ← incl_bilin B hs hts ht h', mean_incl]

variable (T : ℝ) [hT : Fact (0 < T)]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
/-- The mean of a function is its integral over a period. -/
theorem mean_eq_integral (hs : 1 / 2 < s) (a : Vec V s) :
    mean a = T⁻¹ • ∫ y in (0 : ℝ)..T, vals hs a (y : AddCircle T) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  refine (coordEquiv V).injective (funext fun i => ?_)
  let π : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (coordEquiv V).toContinuousLinearMap
  have hi : IntervalIntegrable (fun y : ℝ => vals (T := T) hs a (y : AddCircle T)) volume 0 T :=
    ((map_continuous _).comp (AddCircle.continuous_mk' T)).intervalIntegrable _ _
  show _ = π (T⁻¹ • ∫ y in (0 : ℝ)..T, vals hs a (y : AddCircle T))
  rw [map_smul, ← π.intervalIntegral_comp_comm hi, coord_mean,
    Space.constCoeff_eq_integral (T := T) hs, smul_eq_mul]
  exact congrArg _ (intervalIntegral.integral_congr fun y _ => (coord_vals hs a _ i).symm)

/-- The pairing of two functions is the integral of the product of their values. -/
theorem mean_bilin_eq_integral (B : V →L[ℝ] W →L[ℝ] U) (hs : 1 / 2 < s) (hr : 1 / 2 < r)
    (hsr : |r| ≤ s) (a : Vec V s) (c : Vec W r) :
    mean (bilin B hs hsr a c) =
      T⁻¹ • ∫ y in (0 : ℝ)..T, B (vals hs a (y : AddCircle T)) (vals hr c (y : AddCircle T)) := by
  rw [mean_eq_integral T hr]
  exact congrArg _ (intervalIntegral.integral_congr fun y _ => vals_bilin B hs hsr hr a c _)

/-- **Nondegeneracy.** If the only vector killed by every `B v` is zero, then so is the only
function of order `t` whose pairing with every function of order `s` has mean zero. -/
theorem eq_zero_of_forall_mean_bilin (B : V →L[ℝ] W →L[ℝ] U) (hs : 1 / 2 < s) (ht : |t| ≤ s)
    (hB : ∀ w, (∀ v, B v w = 0) → w = 0) (c : Vec W t)
    (h : ∀ a : Vec V s, mean (bilin B hs ht a c) = 0) : c = 0 := by
  funext j
  refine Space.constCoeff_mul_truncate_eq_zero hs ht (c j) fun N => ?_
  let e : Space s := Space.truncate N (c j)
  let w : W := (coordEquiv W).symm fun k => Space.constCoeff (Space.mul hs ht e (c k))
  have hw : w = 0 := hB w fun v => by
    refine (coordEquiv U).injective (funext fun l => ?_)
    have e₁ := congrFun (congrArg (coordEquiv U) (h fun i => coordEquiv V v i • e)) l
    rw [coord_mean, bilin_apply] at e₁
    simp only [map_zero, Pi.zero_apply, map_sum, map_smul, smul_apply, smul_eq_mul] at e₁ ⊢
    have hexp : coordEquiv U (B v w) l = ∑ i, ∑ k, coordEquiv V v i *
        (coordEquiv W w k * coordEquiv U (B (finBasis ℝ V i) (finBasis ℝ W k)) l) := by
      conv_lhs => rw [← sum_coord_smul v, ← sum_coord_smul w]
      simp only [map_sum, map_smul, Finset.sum_apply, sum_apply, smul_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hexp, ← e₁]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [w, ContinuousLinearEquiv.apply_symm_apply]
    ring
  have := congrArg (fun x => coordEquiv W x j) hw
  simpa [w, e] using this

end Vec

end SobolevCircle
