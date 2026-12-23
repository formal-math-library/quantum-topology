/-
Fourier series of smooth periodic functions and the coefficients of products.
-/
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Canon.Lemmas.Analysis.EllipticTorus.Periodic
import Canon.Lemmas.Analysis.EllipticTorus.SummableWeight

/-!
# Smooth periodic functions and products

The coefficients of a smooth periodic function decay faster than every power of the weight and
sum to the function; multiplying by a smooth periodic family of operators convolves coefficients.

## Main results

* `EllipticTorus.kerNorm_coeff_ne_top`, `EllipticTorus.sobNorm_coeff_ne_top`: rapid decay.
* `EllipticTorus.tsum_character_smul_coeff`: the Fourier series.
* `EllipticTorus.coeff_clm_apply`: the coefficients of a product.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [Fintype ι] [CompleteSpace E] in
/-- Directional derivatives of a periodic function are periodic. -/
theorem IsPeriodic.fderiv_apply [Finite ι] {f : (ι → ℝ) → E} (hf : IsPeriodic f) (v : ι → ℝ) :
    IsPeriodic fun x => fderiv ℝ f x v := fun x n => by
  cases nonempty_fintype ι
  have h : (fun y => f (y + fun i => (n i : ℝ))) = f := funext fun y => hf y n
  show fderiv ℝ f (x + _) v = fderiv ℝ f x v
  rw [← fderiv_comp_add_right, h]

omit [CompleteSpace E] in
/-- Directional derivatives of a smooth function are smooth. -/
theorem contDiff_fderiv_apply {f : (ι → ℝ) → E} (hd : ContDiff ℝ ∞ f) (v : ι → ℝ) :
    ContDiff ℝ ∞ fun x => fderiv ℝ f x v :=
  (hd.fderiv_right (by simp)).clm_apply contDiff_const

omit [CompleteSpace E] in
/-- The coefficients of a smooth periodic function decay faster than every power of the weight. -/
theorem exists_weight_pow_mul_norm_coeff_le (r : ℕ) {f : (ι → ℝ) → E} (hf : IsPeriodic f)
    (hd : ContDiff ℝ ∞ f) : ∃ C, ∀ n, weight n ^ r * ‖coeff f n‖ ≤ C := by
  classical
  induction r generalizing f with
  | zero =>
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    exact ⟨M, fun n => by simpa using norm_coeff_le (fun x hx => hM x (unitCube_subset_Icc hx)) n⟩
  | succ r ih =>
    obtain ⟨C, hC⟩ := ih hf hd
    choose D hD using fun i : ι => ih (hf.fderiv_apply (Pi.single i 1))
      (contDiff_fderiv_apply hd (Pi.single i 1))
    refine ⟨C + ∑ i, D i, fun n => ?_⟩
    have hi : ∀ i, |(n i : ℝ)| * (weight n ^ r * ‖coeff f n‖) ≤ D i := fun i => by
      have h := hD i n
      rw [coeff_fderiv_apply hf (hd.of_le (by simp)), norm_smul] at h
      simp only [Pi.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
      refine le_trans ?_ h
      have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have h0 : 0 ≤ |(n i : ℝ)| * (weight n ^ r * ‖coeff f n‖) :=
        mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (weight_pos n).le _) (norm_nonneg _))
      calc |(n i : ℝ)| * (weight n ^ r * ‖coeff f n‖)
          ≤ 2 * Real.pi * (|(n i : ℝ)| * (weight n ^ r * ‖coeff f n‖)) :=
            le_mul_of_one_le_left h0 h2
        _ = _ := by ring
    calc weight n ^ (r + 1) * ‖coeff f n‖
        = weight n ^ r * ‖coeff f n‖ + ∑ i, |(n i : ℝ)| * (weight n ^ r * ‖coeff f n‖) := by
          rw [← Finset.sum_mul, pow_succ, weight]; ring
      _ ≤ C + ∑ i, D i := add_le_add (hC n) (Finset.sum_le_sum fun i _ => hi i)

omit [CompleteSpace E] in
/-- The coefficients of a smooth periodic function have finite weighted absolute sums. -/
theorem kerNorm_coeff_ne_top (r : ℕ) {f : (ι → ℝ) → E} (hf : IsPeriodic f)
    (hd : ContDiff ℝ ∞ f) : kerNorm r (coeff f) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := exists_weight_pow_mul_norm_coeff_le (r + 2 * Fintype.card ι) hf hd
  exact kerNorm_ne_top_of_bound le_rfl hC

omit [CompleteSpace E] in
/-- A square sum is at most the absolute sum. -/
theorem ellTwo_le_tsum {α : Type*} (f : α → ℝ≥0∞) : ellTwo f ≤ ∑' a, f a := by
  refine (ENNReal.rpow_le_rpow (z := 1 / 2) (?_ : ∑' a, f a ^ (2 : ℝ) ≤ (∑' a, f a) ^ (2 : ℝ))
    (by norm_num)).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num)
  rw [ENNReal.rpow_two, sq, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [ENNReal.rpow_two, sq]
  exact mul_le_mul' le_rfl (ENNReal.le_tsum a)

omit [CompleteSpace E] in
/-- The coefficients of a smooth periodic function have finite norms of every order. -/
theorem sobNorm_coeff_ne_top (s : ℤ) {f : (ι → ℝ) → E} (hf : IsPeriodic f)
    (hd : ContDiff ℝ ∞ f) : sobNorm s (coeff f) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (kerNorm_coeff_ne_top s.toNat hf hd)
    ((sobNorm_mono (Int.self_le_toNat s) _).trans ?_)
  simp only [sobNorm, kerNorm, zpow_natCast]
  exact ellTwo_le_tsum _

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- A finite absolute sum gives summable norms. -/
theorem summable_norm_of_kerNorm {b : (ι → ℤ) → E} (hb : kerNorm 0 b ≠ ⊤) :
    Summable fun n => ‖b n‖ := by
  have h : ∑' n, ENNReal.ofReal ‖b n‖ ≠ ⊤ := by simpa [kerNorm, ofReal_norm] using hb
  exact (ENNReal.summable_toReal h).congr fun n => ENNReal.toReal_ofReal (norm_nonneg _)

/-- A continuous periodic function with summable coefficients is the sum of its series. -/
theorem tsum_character_smul_coeff {f : (ι → ℝ) → E} (hf : IsPeriodic f) (hc : Continuous f)
    (hs : Summable fun n => ‖coeff f n‖) (x : ι → ℝ) :
    ∑' n, character n x • coeff f n = f x := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ => ?_
  have hterm : Summable fun n => character n x • coeff f n :=
    Summable.of_norm (hs.congr fun n => by simp [norm_smul])
  rw [φ.map_tsum hterm]
  let F : C(UnitAddTorus ι, ℂ) :=
    ⟨descend fun y => φ (f y), continuous_descend (hf.comp φ) (φ.continuous.comp hc)⟩
  have hF : ∀ n, UnitAddTorus.mFourierCoeff F n = φ (coeff f n) := fun n =>
    (coeff_eq_mFourierCoeff (fun y => φ (f y)) n).symm.trans
      (coeff_clm_comp φ (integrableOn_unitCube hc) n)
  have hsF : Summable (UnitAddTorus.mFourierCoeff F) :=
    Summable.of_norm_bounded (hs.mul_left ‖φ‖) fun n => by rw [hF]; exact φ.le_opNorm _
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsF (proj x)
  simp only [hF, mFourier_proj] at h
  rw [show F (proj x) = φ (f x) from descend_proj (hf.comp φ) x] at h
  rw [← h.tsum_eq]
  exact tsum_congr fun n => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The coefficients of a product by a smooth periodic family of operators are the convolution of
the coefficients; the second factor need only be integrable on the cube. -/
theorem coeff_clm_apply {b : (ι → ℝ) → E →L[ℂ] F} (hb : IsPeriodic b) (hbd : ContDiff ℝ ∞ b)
    {f : (ι → ℝ) → E} (hf : IntegrableOn f (unitCube ι)) :
    coeff (fun x => b x (f x)) = conv (coeff b) (coeff f) := by
  have hs := summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0 hb hbd)
  funext n
  have hg : ∀ k, Integrable (fun x => character (-n + k) x • coeff b k (f x))
      (volume.restrict (unitCube ι)) := fun k =>
    integrable_character_smul ((coeff b k).integrable_comp hf) _
  have hbound : ∀ k, ∫ x in unitCube ι, ‖character (-n + k) x • coeff b k (f x)‖ ≤
      ‖coeff b k‖ * ∫ x in unitCube ι, ‖f x‖ := fun k => by
    rw [← integral_const_mul]
    refine integral_mono (hg k).norm (hf.norm.const_mul _) fun x => ?_
    simpa [norm_smul] using (coeff b k).le_opNorm (f x)
  have hsum : Summable fun k => ∫ x in unitCube ι, ‖character (-n + k) x • coeff b k (f x)‖ :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) hbound
      (hs.mul_right _)
  have hpt : ∀ x, character (-n) x • b x (f x) =
      ∑' k, character (-n + k) x • coeff b k (f x) := fun x => by
    have hterm : Summable fun k => character k x • coeff b k :=
      Summable.of_norm (hs.congr fun k => by rw [norm_smul, norm_character, one_mul])
    have h := (ContinuousLinearMap.apply ℂ F (f x)).map_tsum hterm
    rw [tsum_character_smul_coeff hb hbd.continuous hs x] at h
    simp only [ContinuousLinearMap.apply_apply] at h
    rw [h, ← tsum_const_smul'']
    exact tsum_congr fun k => by rw [smul_apply, smul_smul, ← character_add]
  calc coeff (fun x => b x (f x)) n
      = ∫ x in unitCube ι, ∑' k, character (-n + k) x • coeff b k (f x) := by
        rw [coeff]
        exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∑' k, ∫ x in unitCube ι, character (-n + k) x • coeff b k (f x) :=
        (integral_tsum_of_summable_integral_norm hg hsum).symm
    _ = ∑' k, coeff b k (coeff f (n - k)) := tsum_congr fun k => by
        rw [← coeff_clm_comp (coeff b k) hf]
        show _ = ∫ x in unitCube ι, character (-(n - k)) x • coeff b k (f x)
        rw [neg_sub, sub_eq_add_neg k n, add_comm k]
    _ = conv (coeff b) (coeff f) n := by
        rw [conv, ← (Equiv.subLeft n).tsum_eq]
        simp

end EllipticTorus
