/-
The identity of Parseval and the norm of multiplication operators on coefficient families.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Canon.Lemmas.Analysis.EllipticTorus.PeriodicSeries
import Canon.Lemmas.Analysis.EllipticTorus.Estimate

/-!
# Parseval on the unit cube

For a square integrable function on the cube with values in a finite-dimensional inner product
space, `sobNorm 0` of the coefficients is the `L²` norm.  Hence convolution with the coefficients
of a smooth periodic family of operators of norm at most `ε` is bounded by `ε` on square
summable families.

## Main results

* `EllipticTorus.sobNorm_zero_coeff`: the identity of Parseval.
* `EllipticTorus.sobNorm_zero_conv_coeff_le`: a small family gives a small convolution operator.
-/

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

/-- The representative map pushes the measure of the torus to that of the cube. -/
theorem measurePreserving_cubePoint :
    MeasurePreserving (cubePoint : UnitAddTorus ι → (ι → ℝ)) volume
      (volume.restrict (unitCube ι)) := by
  have hm : MeasurableSet {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} := by
    convert measurableSet_unitCube (ι := ι) using 1
    ext x; simp [unitCube]
  have h := (measurePreserving_subtype_coe hm (μa := (volume : Measure (ι → ℝ)))).comp
    (UnitAddTorus.measurePreserving_equivPiIoc (0 : ι → ℝ))
  convert h using 2
  · rfl
  · ext x; simp [unitCube]

/-- Parseval for a square integrable scalar function. -/
theorem hasSum_sq_norm_coeff {f : (ι → ℝ) → ℂ}
    (hf : MemLp f 2 (volume.restrict (unitCube ι))) :
    HasSum (fun n => ‖coeff f n‖ ^ 2) (∫ x in unitCube ι, ‖f x‖ ^ 2) := by
  have hd : MemLp (descend f) 2 volume := hf.comp_measurePreserving measurePreserving_cubePoint
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (hd.toLp _)
  have e1 : ∫ q, ‖(hd.toLp _ : UnitAddTorus ι → ℂ) q‖ ^ 2 = ∫ x in unitCube ι, ‖f x‖ ^ 2 := by
    rw [← integral_descend fun x => ‖f x‖ ^ 2]
    exact integral_congr_ae (hd.coeFn_toLp.mono fun q hq => by simp only [hq, descend])
  have e2 : ∀ n, UnitAddTorus.mFourierCoeff (hd.toLp _) n = coeff f n := fun n => by
    rw [coeff_eq_mFourierCoeff]
    exact integral_congr_ae (hd.coeFn_toLp.mono fun q hq => by simp only [hq])
  rw [e1] at h
  simpa only [e2] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Parseval for a square integrable function with values in a finite-dimensional inner product
space. -/
theorem hasSum_sq_norm_coeff_vector {f : (ι → ℝ) → E}
    (hf : MemLp f 2 (volume.restrict (unitCube ι))) :
    HasSum (fun n => ‖coeff f n‖ ^ 2) (∫ x in unitCube ι, ‖f x‖ ^ 2) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : IsFiniteMeasure (volume.restrict (unitCube ι)) :=
    ⟨by simp [volume_unitCube]⟩
  set b := stdOrthonormalBasis ℂ E
  have hj : ∀ j, MemLp (fun x => inner ℂ (b j) (f x)) 2 (volume.restrict (unitCube ι)) :=
    fun j => (innerSL ℂ (b j)).comp_memLp' hf
  have h := hasSum_sum (s := Finset.univ) fun j _ => hasSum_sq_norm_coeff (hj j)
  have e : ∀ n j, coeff (fun x => inner ℂ (b j) (f x)) n = inner ℂ (b j) (coeff f n) := fun n j =>
    coeff_clm_comp (innerSL ℂ (b j)) (hf.integrable one_le_two) n
  simp only [e, b.sum_sq_norm_inner_right] at h
  have e' : ∫ x in unitCube ι, ‖f x‖ ^ 2 =
      ∑ j, ∫ x in unitCube ι, ‖inner ℂ (b j) (f x)‖ ^ 2 := by
    rw [← integral_finsetSum _ fun j _ => (hj j).integrable_norm_pow two_ne_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (b.sum_sq_norm_inner_right (f x)).symm)
  rw [e']
  exact h

/-- The identity of Parseval: the norm of order zero of the coefficients is the `L²` norm. -/
theorem sobNorm_zero_coeff {f : (ι → ℝ) → E}
    (hf : MemLp f 2 (volume.restrict (unitCube ι))) :
    sobNorm 0 (coeff f) = ENNReal.ofReal (Real.sqrt (∫ x in unitCube ι, ‖f x‖ ^ 2)) := by
  have h := hasSum_sq_norm_coeff_vector hf
  have e : ∀ n, (ENNReal.ofReal (weight n ^ (0 : ℤ)) * ‖coeff f n‖ₑ) ^ (2 : ℝ) =
      ENNReal.ofReal (‖coeff f n‖ ^ 2) := fun n => by
    rw [ENNReal.rpow_two, zpow_zero, ENNReal.ofReal_one, one_mul, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  rw [sobNorm, ellTwo, tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _)
    h.summable, h.tsum_eq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => sq_nonneg _)
    (by norm_num), Real.sqrt_eq_rpow]

/-- A continuous function is square integrable on the cube. -/
theorem memLp_two_of_continuous {X : Type*} [NormedAddCommGroup X] {f : (ι → ℝ) → X}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (unitCube ι)) := by
  have : IsFiniteMeasure (volume.restrict (unitCube ι)) :=
    ⟨by simp [volume_unitCube]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_unitCube).mono fun x hx => hM x (unitCube_subset_Icc hx))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Multiplication by a smooth periodic family of norm at most `ε` is bounded by `ε` on
coefficient families. -/
theorem sobNorm_zero_conv_coeff_le {b : (ι → ℝ) → E →L[ℂ] F} (hb : IsPeriodic b)
    (hbd : ContDiff ℝ ∞ b) {ε : ℝ≥0} (hε : ∀ x ∈ unitCube ι, ‖b x‖ ≤ ε) (w : (ι → ℤ) → E) :
    sobNorm 0 (conv (coeff b) w) ≤ ε * sobNorm 0 w := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have hk : kerNorm (0 : ℤ).natAbs (coeff b) ≠ ⊤ := kerNorm_coeff_ne_top _ hb hbd
  have hfin : ∀ S : Finset (ι → ℤ), sobNorm 0 (fun n => ∑ m ∈ S, coeff b (n - m) (w m)) ≤
      ε * sobNorm 0 w := by
    intro S
    set u : (ι → ℤ) → E := fun m => if m ∈ S then w m else 0 with hu
    set f : (ι → ℝ) → E := fun x => ∑ m ∈ S, character m x • w m with hf
    have hfc : Continuous f := continuous_finsetSum _ fun m _ =>
      ((contDiff_character m (k := 0)).continuous).smul continuous_const
    have hcf : coeff f = u := by
      have hsum := coeff_sum S (f := fun m x => character m x • w m) fun m _ =>
        integrableOn_unitCube (((contDiff_character m (k := 0)).continuous).smul continuous_const)
      have e : f = ∑ m ∈ S, fun x => character m x • w m := by
        funext x; simp [hf, Finset.sum_apply]
      rw [e, hsum]
      funext n
      simp only [Finset.sum_apply, coeff_character, Finset.sum_ite_eq, hu]
    have hconv : conv (coeff b) u = fun n => ∑ m ∈ S, coeff b (n - m) (w m) := funext fun n => by
      rw [conv, tsum_eq_sum (s := S) fun m hm => by simp [hu, hm]]
      exact Finset.sum_congr rfl fun m hm => by simp [hu, hm]
    have hbf : Continuous fun x => b x (f x) := hbd.continuous.clm_apply hfc
    rw [← hconv, ← hcf, ← coeff_clm_apply hb hbd (integrableOn_unitCube hfc),
      sobNorm_zero_coeff (memLp_two_of_continuous hbf)]
    refine le_trans ?_ (mul_le_mul' le_rfl
      (show sobNorm 0 (coeff f) ≤ sobNorm 0 w from ?_))
    · rw [sobNorm_zero_coeff (memLp_two_of_continuous hfc), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul ε.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Real.sqrt (∫ x in unitCube ι, ‖b x (f x)‖ ^ 2)
          ≤ Real.sqrt ((ε : ℝ) ^ 2 * ∫ x in unitCube ι, ‖f x‖ ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            rw [← integral_const_mul]
            refine setIntegral_mono_on ((memLp_two_of_continuous hbf).integrable_norm_pow two_ne_zero)
              (((memLp_two_of_continuous hfc).integrable_norm_pow two_ne_zero).const_mul _)
              measurableSet_unitCube fun x hx => ?_
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (((b x).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hε x hx) (norm_nonneg _))) 2
        _ = ε * Real.sqrt (∫ x in unitCube ι, ‖f x‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ε.coe_nonneg]
    · rw [hcf]
      refine ellTwo_mono fun m => mul_le_mul' le_rfl ?_
      by_cases hm : m ∈ S <;> simp [hu, hm]
  by_cases hw : sobNorm 0 w = ⊤
  · rcases eq_or_ne ε 0 with rfl | hε0
    · have hb0 : coeff b = 0 := by
        rw [← coeff_zero (ι := ι) (E := E →L[ℂ] F)]
        refine coeff_congr ((ae_restrict_mem measurableSet_unitCube).mono fun x hx => ?_)
        exact norm_le_zero_iff.1 (by simpa using hε x hx)
      have hc0 : conv (0 : (ι → ℤ) → E →L[ℂ] F) w = 0 := funext fun n => by simp [conv]
      simp [hb0, hc0]
    · rw [hw, ENNReal.mul_top (by simpa using hε0)]
      exact le_top
  have hlim : ∀ n, Filter.Tendsto (fun S : Finset (ι → ℤ) => ∑ m ∈ S, coeff b (n - m) (w m))
      Filter.atTop (nhds (conv (coeff b) w n)) := fun n => (summable_conv hk hw n).hasSum
  have hnorm : ∀ c : (ι → ℤ) → F, sobNorm 0 c = (∑' n, ‖c n‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    fun c => by simp [sobNorm, ellTwo]
  rw [hnorm, ← ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => le_of_tendsto (tendsto_finsetSum T fun n _ =>
    ((ENNReal.continuous_rpow_const.tendsto _).comp
      ((hlim n).enorm))) (Filter.Eventually.of_forall fun S => ?_)
  rw [ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 1 / 2)]
  refine le_trans ?_ (hfin S)
  rw [hnorm]
  exact ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum T) (by norm_num)

end EllipticTorus
