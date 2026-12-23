/-
The Sobolev energy of order between zero and one by translations.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The translation seminorm

For `0 < s < 1` the energy of order `s` of a continuous function is comparable with the sum of
its energy of order zero and the integral of `|f (x + h) - f x|² / h^(1 + 2 s)`.  In particular
the energy of a function is controlled by those of functions that dominate its increments.

## Main definitions

* `SobolevCircle.translationEnergy s f`: the integral of `|f (x + h) - f x|² / h^(1 + 2 s)`.

## Main results

* `SobolevCircle.exists_translationEnergy_le`, `SobolevCircle.exists_energy_le_translationEnergy`:
  the two comparisons.
* `SobolevCircle.exists_energy_le_of_norm_sub_le`: the energy of a function whose increments are
  dominated by those of finitely many others.
-/

open MeasureTheory AddCircle Set
open scoped ENNReal NNReal Real ComplexConjugate

noncomputable section

namespace SobolevCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The coefficients of a translate. -/
theorem fourierCoeff_comp_add_right (f : AddCircle T → ℂ) (h : AddCircle T) (n : ℤ) :
    fourierCoeff (fun x => f (x + h)) n = fourier n h * fourierCoeff f n := by
  rw [fourierCoeff, fourierCoeff, ← integral_const_mul]
  have e : ∀ x, fourier n h * fourier (-n) (x + h) = fourier (-n) x := fun x => by
    simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul, neg_smul]
    rw [mul_left_comm, ← Circle.coe_mul (toCircle (n • h)), ← toCircle_add, add_neg_cancel,
      toCircle_zero, Circle.coe_one, mul_one]
  conv_rhs => rw [← integral_add_right_eq_self (fun x => fourier n h * fourier (-n) x • f x) h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [smul_eq_mul, ← mul_assoc, e])

/-- The integral of `|f (x + h) - f x|² / h^(1 + 2 s)` over `x` in the circle and `0 < h ≤ T`. -/
def translationEnergy (s : ℝ) (f : AddCircle T → ℂ) : ℝ≥0∞ :=
  ∫⁻ h in Ioc (0 : ℝ) T, ENNReal.ofReal (h ^ (-(1 + 2 * s))) *
    ∫⁻ x, ‖f (x + (h : AddCircle T)) - f x‖ₑ ^ 2 ∂haarAddCircle

/-- The translation energy in Fourier coefficients. -/
theorem translationEnergy_eq_tsum (s : ℝ) (f : C(AddCircle T, ℂ)) :
    translationEnergy s f = ∑' n : ℤ, (∫⁻ h in Ioc (0 : ℝ) T,
      ENNReal.ofReal (h ^ (-(1 + 2 * s))) * ‖fourier n (h : AddCircle T) - 1‖ₑ ^ 2) *
        ‖fourierCoeff (⇑f) n‖ₑ ^ 2 := by
  have hm : ∀ n : ℤ, Measurable fun h : ℝ =>
      ENNReal.ofReal (h ^ (-(1 + 2 * s))) * ‖fourier n (h : AddCircle T) - 1‖ₑ ^ 2 := fun n =>
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (((((fourier n).continuous.comp (AddCircle.continuous_mk' T)).sub
        continuous_const).measurable.enorm).pow_const 2)
  conv_rhs => enter [1, n]; rw [← lintegral_mul_const _ (hm n)]
  rw [← lintegral_tsum fun n => ((hm n).mul_const _).aemeasurable, translationEnergy]
  refine lintegral_congr fun h => ?_
  simp only [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  have hd : Integrable (fun x => f (x + (h : AddCircle T))) haarAddCircle :=
    ((map_continuous f).comp (continuous_add_const _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf : Integrable f haarAddCircle :=
    (map_continuous f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let d : C(AddCircle T, ℂ) := ⟨fun x => f (x + (h : AddCircle T)) - f x, by fun_prop⟩
  show ∫⁻ x, ‖d x‖ₑ ^ 2 ∂haarAddCircle = _
  rw [← energy_zero d, energy]
  refine tsum_congr fun n => ?_
  have hc : fourierCoeff (⇑d) n = (fourier n (h : AddCircle T) - 1) * fourierCoeff (⇑f) n := by
    rw [sub_one_mul, ← fourierCoeff_comp_add_right]
    simp only [fourierCoeff]
    rw [← integral_sub (hd.fourier_smul _) (hf.fourier_smul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => smul_sub _ _ _)
  rw [weight_zero, ENNReal.ofReal_one, one_mul, hc, enorm_mul, mul_pow]

/-- For `0 < s < 1` the translation energy of the monomial of degree `n ≠ 0` is comparable with
`|n|^(2 s)`. -/
theorem exists_bounds_lintegral_rpow_mul_fourier {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ∃ a b : ℝ≥0, a ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 →
      a * ENNReal.ofReal (((n : ℝ) ^ 2) ^ s) ≤ (∫⁻ h in Ioc (0 : ℝ) T,
        ENNReal.ofReal (h ^ (-(1 + 2 * s))) * ‖fourier n (h : AddCircle T) - 1‖ₑ ^ 2) ∧
      (∫⁻ h in Ioc (0 : ℝ) T, ENNReal.ofReal (h ^ (-(1 + 2 * s))) *
        ‖fourier n (h : AddCircle T) - 1‖ₑ ^ 2) ≤ b * ENNReal.ofReal (((n : ℝ) ^ 2) ^ s) := by
  have hT0 : 0 < T := hT.out
  set g : ℝ → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (u ^ (-(1 + 2 * s))) * ‖fourier 1 (u : AddCircle T) - 1‖ₑ ^ 2 with hg
  have hgm : Measurable g := (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
    (((((fourier 1).continuous.comp (AddCircle.continuous_mk' T)).sub
      continuous_const).measurable.enorm).pow_const 2)
  have hfin : ∫⁻ u in Ioi (0 : ℝ), g u ≠ ∞ := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top
      (b := ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal ((2 * π / T) ^ 2 * u ^ (1 - 2 * s))) ?_ ?_,
      ne_top_of_le_ne_top
      (b := ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (4 * u ^ (-(1 + 2 * s)))) ?_ ?_⟩
    · exact (IntegrableOn.setLIntegral_lt_top
        (((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1).const_mul _)).ne
    · refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
      have hu' : ‖fourier 1 (u : AddCircle T) - 1‖ ≤ 2 * π / T * u := by
        rw [fourier_coe_apply, show (2 * π * Complex.I * ((1 : ℤ) : ℂ) * u / T : ℂ) =
          Complex.I * ((2 * π / T * u : ℝ) : ℂ) by push_cast; ring]
        refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
        rw [Real.norm_of_nonneg]
        exact mul_nonneg (by positivity) hu.1.le
      simp only [g]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.1.le _)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hu' 2) (Real.rpow_nonneg hu.1.le _)).trans (le_of_eq ?_))
      rw [mul_pow, mul_left_comm, ← Real.rpow_two u, ← Real.rpow_add hu.1]
      ring_nf
    · exact (IntegrableOn.setLIntegral_lt_top
        ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _)).ne
    · refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
      have hu0 : (0 : ℝ) < u := one_pos.trans hu
      have hu' : ‖fourier 1 (u : AddCircle T) - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [fourier_apply, Circle.norm_coe, norm_one]
        norm_num
      simp only [g]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hu' 2) (Real.rpow_nonneg hu0.le _)).trans (le_of_eq ?_))
      ring
  have hpos : 0 < ∫⁻ u in Ioc (0 : ℝ) T, g u := by
    rw [setLIntegral_pos_iff hgm]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) T) fun u hu => ?_)
    · simpa using hT0
    · refine ⟨mul_ne_zero ?_ (pow_ne_zero 2 ?_), hu.1, hu.2.le⟩
      · exact ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos hu.1 _)
      · rw [ne_eq, enorm_eq_zero, sub_eq_zero, fourier_one, Circle.coe_eq_one, ← toCircle_zero,
          (injective_toCircle hT0.ne').eq_iff, AddCircle.coe_eq_zero_iff_of_mem_Ico
            (p := T) ⟨hu.1.le, hu.2⟩]
        exact hu.1.ne'
  have key : ∀ N : ℕ, 0 < N → (∫⁻ h in Ioc (0 : ℝ) T,
      ENNReal.ofReal (h ^ (-(1 + 2 * s))) * ‖fourier (N : ℤ) (h : AddCircle T) - 1‖ₑ ^ 2) =
        ENNReal.ofReal (((N : ℝ) ^ 2) ^ s) * ∫⁻ u in Ioc (0 : ℝ) (N * T), g u := fun N hN => by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hmap := Real.map_volume_mul_left hN'.ne'
    have hsub := setLIntegral_map (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0 : ℝ))
      (b := N * T)) hgm (measurable_const_mul (N : ℝ))
    rw [hmap, setLIntegral_smul_measure, Set.preimage_const_mul_Ioc₀ _ _ hN', zero_div,
      mul_div_cancel_left₀ _ hN'.ne', abs_of_pos (inv_pos.2 hN'), smul_eq_mul] at hsub
    have e : ∫⁻ u in Ioc (0 : ℝ) (N * T), g u =
        ENNReal.ofReal N * ∫⁻ h in Ioc (0 : ℝ) T, g (N * h) := by
      rw [← hsub, ← mul_assoc, ← ENNReal.ofReal_mul hN'.le, mul_inv_cancel₀ hN'.ne',
        ENNReal.ofReal_one, one_mul]
    rw [e, ← mul_assoc, ← lintegral_const_mul _ (by fun_prop : Measurable fun h : ℝ => g (N * h))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun h hh => ?_
    simp only [g]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hN'.le hh.1.le, show ((N : ℝ) ^ 2) ^ s = (N : ℝ) ^ (2 * s) by
        rw [Real.rpow_mul hN'.le, Real.rpow_two], ← mul_assoc,
      show (N : ℝ) ^ (2 * s) * N * (N : ℝ) ^ (-(1 + 2 * s)) = 1 by
        rw [← Real.rpow_add_one hN'.ne', ← Real.rpow_add hN']
        rw [show 2 * s + 1 + -(1 + 2 * s) = 0 by ring, Real.rpow_zero], one_mul]
    congr 3
    rw [fourier_coe_apply, fourier_coe_apply]
    push_cast
    ring_nf
  have hconj : ∀ (n : ℤ) (x : AddCircle T),
      ‖fourier n x - 1‖ₑ = ‖fourier (n.natAbs : ℤ) x - 1‖ₑ := fun n x => by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h, fourier_neg, ← map_one (starRingEnd ℂ), ← map_sub]
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  refine ⟨(∫⁻ u in Ioc (0 : ℝ) T, g u).toNNReal, (∫⁻ u in Ioi (0 : ℝ), g u).toNNReal, ?_,
    fun n hn => ?_⟩
  · have htop : ∫⁻ u in Ioc (0 : ℝ) T, g u ≠ ∞ :=
      ne_top_of_le_ne_top hfin (lintegral_mono_set Ioc_subset_Ioi_self)
    exact fun h => hpos.ne' (((ENNReal.toNNReal_eq_zero_iff _).1 h).resolve_right htop)
  have hN : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have hsq : (n : ℝ) ^ 2 = ((n.natAbs : ℕ) : ℝ) ^ 2 := by
    rw [show ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| by rw [Nat.cast_natAbs, Int.cast_abs], sq_abs]
  have hNT : T ≤ (n.natAbs : ℝ) * T :=
    le_mul_of_one_le_left hT0.le (by exact_mod_cast hN)
  simp only [hconj n]
  rw [key _ hN, hsq, mul_comm _ (∫⁻ u in Ioc (0 : ℝ) _, g u),
    ENNReal.coe_toNNReal hfin,
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top hfin (lintegral_mono_set Ioc_subset_Ioi_self))]
  exact ⟨mul_le_mul' (lintegral_mono_set (Ioc_subset_Ioc_right hNT)) le_rfl,
    mul_le_mul' (lintegral_mono_set Ioc_subset_Ioi_self) le_rfl⟩

/-- For `0 < s < 1` the translation energy is at most a constant times the energy. -/
theorem exists_translationEnergy_le {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ∃ C : ℝ≥0, ∀ f : C(AddCircle T, ℂ), translationEnergy s f ≤ C * energy s f := by
  obtain ⟨a, b, -, hab⟩ := exists_bounds_lintegral_rpow_mul_fourier (T := T) h0 h1
  refine ⟨b, fun f => ?_⟩
  rw [translationEnergy_eq_tsum, energy, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine (hab n hn).2.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) h0.le

/-- For `0 < s < 1` the energy is at most a constant times the sum of the energy of order zero
and the translation energy. -/
theorem exists_energy_le_translationEnergy {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ∃ C : ℝ≥0, ∀ f : C(AddCircle T, ℂ), energy s f ≤ C * (energy 0 f + translationEnergy s f) := by
  obtain ⟨a, b, ha, hab⟩ := exists_bounds_lintegral_rpow_mul_fourier (T := T) h0 h1
  refine ⟨(2 ^ s : ℝ).toNNReal * (1 + a⁻¹), fun f => ?_⟩
  rw [translationEnergy_eq_tsum, energy, energy, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← add_mul, ← mul_assoc, weight_zero, ENNReal.ofReal_one]
  refine mul_le_mul' ?_ le_rfl
  have h2 : (2 ^ s : ℝ).toNNReal ≥ 1 := by
    rw [ge_iff_le, Real.one_le_toNNReal]
    exact Real.one_le_rpow one_le_two h0.le
  rcases eq_or_ne n 0 with rfl | hn
  · rw [show ENNReal.ofReal (weight s 0) = 1 by simp [weight]]
    refine le_trans ?_ (mul_le_mul' le_rfl le_self_add)
    rw [mul_one]
    exact_mod_cast one_le_mul h2 le_self_add
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [one_le_sq_iff_one_le_abs]
    exact_mod_cast Int.one_le_abs hn
  calc ENNReal.ofReal (weight s n)
      ≤ ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (((n : ℝ) ^ 2) ^ s) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow zero_le_two (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith) h0.le)
    _ = ENNReal.ofReal (2 ^ s) * (a⁻¹ : ℝ≥0) * (a * ENNReal.ofReal (((n : ℝ) ^ 2) ^ s)) := by
        rw [mul_assoc, ← mul_assoc ((a⁻¹ : ℝ≥0) : ℝ≥0∞), ← ENNReal.coe_mul, inv_mul_cancel₀ ha,
          ENNReal.coe_one, one_mul]
    _ ≤ _ := by
        refine mul_le_mul' ?_ ((hab n hn).1.trans le_add_self)
        rw [ENNReal.ofReal, ← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.2 (mul_le_mul' le_rfl le_add_self)

/-- **Domination of increments.** For `0 < s < 1` the energy of order `s` of a function whose
increments are at most `L` times the sum of those of `u i` is controlled by its energy of order
zero and the energies of order `s` of the `u i`. -/
theorem exists_energy_le_of_norm_sub_le {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (ι : Type*) [Fintype ι] :
    ∃ C : ℝ≥0, ∀ (g : C(AddCircle T, ℂ)) (u : ι → C(AddCircle T, ℂ)) (L : ℝ≥0),
      (∀ x y, ‖g x - g y‖ ≤ L * ∑ i, ‖u i x - u i y‖) →
        energy s g ≤ C * (energy 0 g + (L : ℝ≥0∞) ^ 2 * ∑ i, energy s (u i)) := by
  obtain ⟨A, hA⟩ := exists_translationEnergy_le (T := T) h0 h1
  obtain ⟨B, hB⟩ := exists_energy_le_translationEnergy (T := T) h0 h1
  refine ⟨B * (1 + Fintype.card ι * A), fun g u L hg => (hB g).trans ?_⟩
  have hpt : ∀ x y, ‖g x - g y‖ₑ ^ 2 ≤
      (L : ℝ≥0∞) ^ 2 * Fintype.card ι * ∑ i, ‖u i x - u i y‖ₑ ^ 2 := fun x y => by
    have h : ‖g x - g y‖ₑ ≤ L * ∑ i, ‖u i x - u i y‖ₑ := by
      simp only [← ofReal_norm, ← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hg x y)
    refine (pow_le_pow_left' h 2).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hcs := sq_tsum_mul_le (fun i => ‖u i x - u i y‖ₑ) fun _ => 1
    simp only [tsum_fintype, mul_one, one_pow, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] at hcs
    exact hcs.trans (le_of_eq (mul_comm _ _))
  have hm : ∀ i (h : ℝ), Measurable fun x => ‖u i (x + (h : AddCircle T)) - u i x‖ₑ ^ 2 :=
    fun i h => (((map_continuous (u i)).comp (continuous_add_const _)).sub
      (map_continuous (u i))).measurable.enorm.pow_const 2
  have htr : translationEnergy s g ≤
      (L : ℝ≥0∞) ^ 2 * Fintype.card ι * ∑ i, translationEnergy s (u i) := by
    refine (lintegral_mono fun h => mul_le_mul' le_rfl (lintegral_mono fun x => hpt _ x)).trans
      (le_of_eq ?_)
    simp only [translationEnergy]
    have e : ∀ h : ℝ, ENNReal.ofReal (h ^ (-(1 + 2 * s))) *
        ∫⁻ x, (L : ℝ≥0∞) ^ 2 * Fintype.card ι * ∑ i, ‖u i (x + (h : AddCircle T)) - u i x‖ₑ ^ 2
          ∂haarAddCircle = (L : ℝ≥0∞) ^ 2 * Fintype.card ι * ∑ i, ENNReal.ofReal
            (h ^ (-(1 + 2 * s))) * ∫⁻ x, ‖u i (x + (h : AddCircle T)) - u i x‖ₑ ^ 2
              ∂haarAddCircle := fun h => by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i h),
        lintegral_finsetSum _ fun i _ => hm i h, ← Finset.mul_sum]
      ring
    simp only [e]
    have hmh : ∀ i, Measurable fun h : ℝ => ENNReal.ofReal (h ^ (-(1 + 2 * s))) *
        ∫⁻ x, ‖u i (x + (h : AddCircle T)) - u i x‖ₑ ^ 2 ∂haarAddCircle := fun i => by
      refine (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (Measurable.lintegral_prod_right ?_)
      exact ((((map_continuous (u i)).comp (continuous_snd.add
        ((AddCircle.continuous_mk' T).comp continuous_fst))).sub
          ((map_continuous (u i)).comp continuous_snd)).measurable.enorm).pow_const 2
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmh i),
      lintegral_finsetSum _ fun i _ => hmh i]
  refine (mul_le_mul' le_rfl (add_le_add le_rfl (htr.trans
    (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hA (u i)))))).trans ?_
  rw [← Finset.mul_sum]
  push_cast
  rw [mul_assoc (B : ℝ≥0∞)]
  refine mul_le_mul' le_rfl ?_
  rw [mul_add, add_mul, add_mul, one_mul, one_mul]
  exact add_le_add le_self_add ((le_of_eq (by ring)).trans le_add_self)

end SobolevCircle
