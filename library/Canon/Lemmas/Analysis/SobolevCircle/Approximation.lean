/-
Symmetric Fourier partial sums and semicontinuity of the Sobolev energy.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Convolution
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth approximation in the Sobolev energy

A continuous function of finite energy of order `s > 1/2` is the uniform limit of its symmetric
Fourier partial sums, which are smooth, have at most its energy and are real when it is real.
Conversely the energy of a uniform limit is at most a common bound of the energies.

## Main definitions

* `SobolevCircle.partialSum f N`: the sum of the terms of degree at most `N`.

## Main results

* `SobolevCircle.energy_le_of_tendsto`: lower semicontinuity of the energy.
* `SobolevCircle.tendsto_partialSum`: uniform convergence of the partial sums.
* `SobolevCircle.energy_partialSum_le`: partial sums have at most the energy of the function.
* `SobolevCircle.conj_partialSum`: partial sums of real functions are real.
-/

open MeasureTheory AddCircle Filter ComplexConjugate
open scoped ENNReal Topology ContDiff

noncomputable section

namespace SobolevCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- A Fourier coefficient of a continuous function is bounded by the supremum norm. -/
theorem norm_fourierCoeff_le (f : C(AddCircle T, ℂ)) (n : ℤ) : ‖fourierCoeff f n‖ ≤ ‖f‖ := by
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖) (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact f.norm_coe_le_norm x
  · simp

/-- The Fourier coefficients of a difference of continuous functions. -/
theorem fourierCoeff_sub (f g : C(AddCircle T, ℂ)) (n : ℤ) :
    fourierCoeff (f - g : C(AddCircle T, ℂ)) n = fourierCoeff f n - fourierCoeff g n := by
  have hi : ∀ φ : C(AddCircle T, ℂ), Integrable φ haarAddCircle := fun φ =>
    (map_continuous φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [eq_sub_iff_add_eq, ← Pi.add_apply (fourierCoeff _), ← fourierCoeff.add (hi _) (hi _)]
  simp

/-- Fourier coefficients are continuous for uniform convergence. -/
theorem tendsto_fourierCoeff {ι : Type*} {l : Filter ι} {g : ι → C(AddCircle T, ℂ)}
    {f : C(AddCircle T, ℂ)} (h : Tendsto g l (𝓝 f)) (n : ℤ) :
    Tendsto (fun i => fourierCoeff (g i) n) l (𝓝 (fourierCoeff f n)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) h
  rw [← fourierCoeff_sub]
  exact norm_fourierCoeff_le _ _

/-- **Lower semicontinuity of the energy.** -/
theorem energy_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {g : ι → C(AddCircle T, ℂ)}
    {f : C(AddCircle T, ℂ)} (h : Tendsto g l (𝓝 f)) {s : ℝ} {C : ℝ≥0∞}
    (hC : ∀ i, energy s (g i) ≤ C) : energy s f ≤ C := by
  rw [energy, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  refine le_of_tendsto (x := l) (f := fun i => ∑ n ∈ S, ENNReal.ofReal (weight s n) *
    ‖fourierCoeff (g i) n‖ₑ ^ 2) (tendsto_finsetSum S fun n _ => ?_)
    (Eventually.of_forall fun i => (ENNReal.sum_le_tsum S).trans (hC i))
  exact ENNReal.Tendsto.const_mul
    (((ENNReal.continuous_pow 2).tendsto _).comp ((tendsto_fourierCoeff h n).enorm))
    (Or.inr ENNReal.ofReal_ne_top)

/-- The energy of a sum. -/
theorem energy_sum_le {κ : Type*} (S : Finset κ) (s : ℝ) (f : κ → C(AddCircle T, ℂ)) :
    energy s (∑ i ∈ S, f i : C(AddCircle T, ℂ)) ≤ S.card * ∑ i ∈ S, energy s (f i) := by
  have hi : ∀ φ : C(AddCircle T, ℂ), Integrable φ haarAddCircle := fun φ =>
    (map_continuous φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [energy]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← Finset.mul_sum, mul_left_comm, ContinuousMap.coe_sum, fourierCoeff.sum _ _ fun i _ => hi _,
    Finset.sum_apply]
  gcongr
  calc
    ‖∑ i ∈ S, fourierCoeff (f i) n‖ₑ ^ 2
        = ENNReal.ofReal (‖∑ i ∈ S, fourierCoeff (f i) n‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal (S.card * ∑ i ∈ S, ‖fourierCoeff (f i) n‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        sq_sum_le_card_mul_sum_sq)
    _ = S.card * ∑ i ∈ S, ‖fourierCoeff (f i) n‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      simp [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The energy of order zero is at most the square of the supremum norm. -/
theorem energy_zero_le (f : C(AddCircle T, ℂ)) : energy 0 f ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [energy_zero]
  refine (lintegral_mono fun x => show ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (‖f‖ ^ 2) from ?_).trans_eq
    (by simp)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2)

/-- The sum of the absolute values of the coefficients is controlled by the energy. -/
theorem sq_tsum_enorm_fourierCoeff_le (s : ℝ) (f : AddCircle T → ℂ) :
    (∑' n, ‖fourierCoeff f n‖ₑ) ^ 2 ≤
      (∑' n, ENNReal.ofReal (weight (-s) n)) * energy s f :=
  sq_tsum_le s _

/-- The coefficients of a function of finite energy of order more than one half are absolutely
summable. -/
theorem summable_fourierCoeff {s : ℝ} (hs : 1 / 2 < s) {f : AddCircle T → ℂ}
    (hf : energy s f ≠ ⊤) : Summable (fourierCoeff f) := by
  refine Summable.of_norm ?_
  have h : ∑' n, ‖fourierCoeff f n‖ₑ ≠ ⊤ := fun h => ENNReal.mul_ne_top
    (tsum_weight_neg_ne_top hs) hf (top_le_iff.1
      ((sq_tsum_enorm_fourierCoeff_le s f).trans' (by simp [h])))
  simpa using ENNReal.summable_toReal h

/-- The supremum of a continuous function of finite energy of order more than one half is
controlled by the energy. -/
theorem enorm_sq_le_energy {s : ℝ} (hs : 1 / 2 < s) {f : C(AddCircle T, ℂ)}
    (hf : energy s f ≠ ⊤) (x : AddCircle T) :
    ‖f x‖ₑ ^ 2 ≤ (∑' n, ENNReal.ofReal (weight (-s) n)) * energy s f := by
  refine (pow_le_pow_left' ?_ 2).trans (sq_tsum_enorm_fourierCoeff_le s f)
  rw [← (has_pointwise_sum_fourier_series_of_summable (summable_fourierCoeff hs hf) x).tsum_eq]
  refine enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun n => ?_))
  rw [enorm_smul, fourier_apply, ← ofReal_norm (toCircle (n • x) : ℂ), Circle.norm_coe,
    ENNReal.ofReal_one, mul_one]

/-- The symmetric partial sum of degree `N` of the Fourier series. -/
def partialSum (f : AddCircle T → ℂ) (N : ℕ) : C(AddCircle T, ℂ) :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff f n • fourier n

/-- The values of a partial sum. -/
theorem partialSum_apply (f : AddCircle T → ℂ) (N : ℕ) (x : AddCircle T) :
    partialSum f N x = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff f n * fourier n x := by
  simp [partialSum]

/-- The coefficients of a partial sum. -/
theorem fourierCoeff_partialSum (f : AddCircle T → ℂ) (N : ℕ) (m : ℤ) :
    fourierCoeff (partialSum f N) m =
      if m ∈ Finset.Icc (-(N : ℤ)) N then fourierCoeff f m else 0 := by
  classical
  have hi : ∀ φ : C(AddCircle T, ℂ), Integrable φ haarAddCircle := fun φ =>
    (map_continuous φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [partialSum, ContinuousMap.coe_sum, fourierCoeff.sum _ _ fun n _ => hi _, Finset.sum_apply]
  simp [fourierCoeff.const_smul, fourierCoeff_fourier, Pi.single_apply]

/-- A partial sum has at most the energy of the function. -/
theorem energy_partialSum_le (s : ℝ) (f : AddCircle T → ℂ) (N : ℕ) :
    energy s (partialSum f N) ≤ energy s f :=
  ENNReal.tsum_le_tsum fun n => by
    rw [fourierCoeff_partialSum]
    split_ifs <;> simp

/-- **Uniform convergence of the partial sums** of a continuous function of finite energy of
order more than one half. -/
theorem tendsto_partialSum {s : ℝ} (hs : 1 / 2 < s) {f : C(AddCircle T, ℂ)}
    (hf : energy s f ≠ ⊤) : Tendsto (partialSum f) atTop (𝓝 f) :=
  (hasSum_fourier_series_of_summable (summable_fourierCoeff hs hf)).comp
    (Finset.tendsto_Icc_neg_atTop_atTop.comp tendsto_natCast_atTop_atTop)

/-- The partial sums of a real function are real. -/
theorem conj_partialSum {f : AddCircle T → ℂ} (hf : ∀ x, conj (f x) = f x) (N : ℕ)
    (x : AddCircle T) : conj (partialSum f N x) = partialSum f N x := by
  have hc : ∀ n, conj (fourierCoeff f n) = fourierCoeff f (-n) := fun n => by
    rw [fourierCoeff, fourierCoeff, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [smul_eq_mul, map_mul, hf, ← fourier_neg, neg_neg])
  rw [partialSum_apply, map_sum]
  refine Finset.sum_nbij' (fun n => -n) (fun n => -n) ?_ ?_ (fun n _ => neg_neg n)
    (fun n _ => neg_neg n) fun n _ => by rw [map_mul, hc, ← fourier_neg]
  all_goals intro n hn
  all_goals simp only [Finset.mem_Icc] at hn ⊢; omega

/-- The partial sums are smooth. -/
theorem contDiff_partialSum (f : AddCircle T → ℂ) (N : ℕ) :
    ContDiff ℝ ∞ fun y : ℝ => partialSum f N (y : AddCircle T) := by
  simp only [partialSum_apply, fourier_coe_apply]
  exact ContDiff.sum fun n _ => contDiff_const.mul
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _).cexp

end SobolevCircle
