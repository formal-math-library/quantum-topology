/-
An operator on coefficient families mode by mode, and the kernel of a smoothing operator.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Lemmas.Analysis.EllipticTorus.CubeNorm
import Canon.Lemmas.Analysis.EllipticTorus.OperatorOrder
import Canon.Lemmas.Analysis.EllipticTorus.ModeMap.Core

/-!
# Operators mode by mode

The series of the image of a mode is a smooth map to the linear maps of the values whose
derivatives grow at most polynomially in the mode, and the series of the image of a family is the
sum over its modes.  For a smoothing operator they decrease rapidly and sum to a smooth kernel.

## Main definitions

* `EllipticTorus.modeMap`: the series of the image of a mode.
* `EllipticTorus.smoothingKernel`: the kernel.

## Main results

* `EllipticTorus.IsOfOrder.hasSum_modeMap`: the sum over the modes.
* `EllipticTorus.IsOfOrder.exists_norm_iteratedFDeriv_character_modeMap_le`: the growth.
* `EllipticTorus.IsSmoothing.contDiff_smoothingKernel`: the kernel is smooth.
* `EllipticTorus.IsSmoothing.fourierSeries_eq_integral`: the operator is that of the kernel.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- The derivatives of a Fourier series are bounded by the weighted sums. -/
theorem norm_iteratedFDeriv_fourierSeries_le {c : (ι → ℤ) → W} (hc : ∀ r, kerNorm r c ≠ ⊤)
    (j : ℕ) (x : ι → ℝ) :
    ‖iteratedFDeriv ℝ j (fourierSeries c) x‖ ≤ (2 * Real.pi) ^ j * (kerNorm j c).toReal := by
  have hv : ∀ k : ℕ, Summable fun n => (2 * Real.pi) ^ k * (weight n ^ k * ‖c n‖) := fun k =>
    (summable_weight_pow_mul_norm (hc k)).mul_left _
  have hb : ∀ (k : ℕ) (n : ι → ℤ) (y : ι → ℝ),
      ‖iteratedFDeriv ℝ k (fun z => character n z • c n) y‖ ≤
        (2 * Real.pi) ^ k * (weight n ^ k * ‖c n‖) := fun k n y => by
    refine (norm_iteratedFDeriv_character_smul_le k n (c n) y).trans_eq ?_
    rw [mul_pow, mul_assoc]
  have hterm : ∀ n : ι → ℤ, ContDiff ℝ ∞ fun y => character n y • c n := fun n =>
    (contDiff_character n).smul contDiff_const
  rw [show fourierSeries c = fun y => ∑' n, character n y • c n from rfl,
    iteratedFDeriv_tsum (N := (⊤ : ℕ∞)) hterm
      (fun k _ => hv k) (fun k n y _ => hb k n y) le_top]
  dsimp only
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => hb j n x) (hv j))).trans ?_
  refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb j n x) (hv j)).tsum_le_tsum
    (fun n => hb j n x) (hv j)).trans_eq ?_
  rw [tsum_mul_left, kerNorm, ENNReal.tsum_toReal_eq fun n =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top]
  refine congrArg _ (tsum_congr fun n => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (weight_pos n).le _), toReal_enorm]

variable [DecidableEq ι]

/-- The series of the image of the mode `n`, as a linear map of the value at the mode. -/
def modeMap (G : ((ι → ℤ) → V) → (ι → ℤ) → W) (n : ι → ℤ) (x : ι → ℝ) : V →L[ℂ] W :=
  ∑ i, (innerSL ℂ (stdOrthonormalBasis ℂ V i)).smulRight
    (fourierSeries (G (Pi.single n (stdOrthonormalBasis ℂ V i))) x)

variable {G : ((ι → ℤ) → V) → (ι → ℤ) → W} {d : ℤ}

namespace IsOfOrder

omit [FiniteDimensional ℂ V] [CompleteSpace W] [DecidableEq ι] in
/-- The image of a rapidly decreasing family has all weighted sums finite. -/
theorem kerNorm_ne_top (hG : IsOfOrder d G) {c : (ι → ℤ) → V} (hc : ∀ s, sobNorm s c ≠ ⊤)
    (r : ℕ) : kerNorm r (G c) ≠ ⊤ :=
  kerNorm_ne_top_of_sobNorm (hG.sobNorm_ne_top (hc _))

/-- The value of the map of a mode. -/
theorem modeMap_apply (hG : IsOfOrder d G) (n : ι → ℤ) (x : ι → ℝ) (v : V) :
    modeMap G n x v = fourierSeries (G (Pi.single n v)) x := by
  set e := stdOrthonormalBasis ℂ V
  have hexp : G (Pi.single n v) = ∑ i, inner ℂ (e i) v • G (Pi.single n (e i)) := by
    calc G (Pi.single n v) = G (∑ i, inner ℂ (e i) v • Pi.single n (e i)) := by
          refine congrArg G (funext fun m => ?_)
          rcases eq_or_ne m n with rfl | hm
          · simp [Finset.sum_apply, e.sum_repr']
          · simp [Finset.sum_apply, hm]
      _ = _ := by
          rw [hG.map_sum fun i _ => (hasFiniteOrder_single n (e i)).const_smul _]
          exact Finset.sum_congr rfl fun i _ => hG.map_smul _ _ (hasFiniteOrder_single _ _)
  have hsum : ∀ i, Summable fun m => inner ℂ (e i) v •
      (character m x • G (Pi.single n (e i)) m) := fun i =>
    (summable_character_smul (hG.kerNorm_ne_top (fun s => sobNorm_single_ne_top s _ _) 0)
      x).const_smul _
  rw [modeMap, hexp, sum_apply]
  simp only [fourierSeries, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum,
    smul_comm (character _ x), ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [Summable.tsum_finsetSum fun i _ => hsum i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Summable.tsum_const_smul _ (summable_character_smul
    (hG.kerNorm_ne_top (fun s => sobNorm_single_ne_top s _ _) 0) x)]

/-- **The series of an image is the sum over the modes** of the family. -/
theorem hasSum_modeMap (hG : IsOfOrder d G) {c : (ι → ℤ) → V}
    (hc : sobNorm (Fintype.card ι + d) c ≠ ⊤) (x : ι → ℝ) :
    HasSum (fun n => modeMap G n x (c n)) (fourierSeries (G c) x) := by
  obtain ⟨C, hC, hbd⟩ := hG.exists_bound (Fintype.card ι)
  obtain ⟨C', hC', hker⟩ := exists_kerNorm_le_sobNorm (ι := ι) W 0
  simp only [CharP.cast_eq_zero, zero_add] at hker
  rw [HasSum, SummationFilter.unconditional_filter]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (g := fun F =>
    (C' * (C * sobNorm (Fintype.card ι + d) (c - ∑ p ∈ F, Pi.single p (c p)))).toReal)
    (fun F => ?_) ?_)
  · set cF := ∑ p ∈ F, Pi.single p (c p)
    have hF : ∀ s, sobNorm s cF ≠ ⊤ := fun s => ne_top_of_le_ne_top
      (ENNReal.sum_ne_top.2 fun p _ => sobNorm_single_ne_top s p _) (sobNorm_sum_le F s _)
    have hd : sobNorm (Fintype.card ι + d) (c - cF) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hc, hF _⟩) (sobNorm_sub_le _ _ _)
    have hk : ∀ {b}, sobNorm (Fintype.card ι + d) b ≠ ⊤ → kerNorm 0 (G b) ≠ ⊤ := fun hb =>
      kerNorm_ne_top_of_sobNorm (by simpa using hG.sobNorm_ne_top hb)
    have e : ∑ p ∈ F, modeMap G p x (c p) - fourierSeries (G c) x =
        -fourierSeries (G (c - cF)) x := by
      have h1 : fourierSeries (G c) x = fourierSeries (G (c - cF)) x + fourierSeries (G cF) x := by
        conv_lhs => rw [← sub_add_cancel c cF, hG.map_add _ _ ⟨_, hd⟩ ⟨_, hF 0⟩]
        simp only [fourierSeries, Pi.add_apply, smul_add]
        exact (summable_character_smul (hk hd) x).tsum_add (summable_character_smul (hk (hF _)) x)
      have h2 : fourierSeries (G cF) x = ∑ p ∈ F, modeMap G p x (c p) := by
        simp only [cF, hG.map_sum fun p _ => hasFiniteOrder_single p (c p), fourierSeries,
          Finset.sum_apply, Finset.smul_sum]
        rw [Summable.tsum_finsetSum fun p _ =>
          summable_character_smul (hk (sobNorm_single_ne_top _ _ _)) x]
        exact Finset.sum_congr rfl fun p _ => (hG.modeMap_apply p x (c p)).symm
      rw [h1, h2]
      abel
    rw [e, norm_neg, ← toReal_enorm]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hC' (ENNReal.mul_ne_top hC hd)) ?_
    exact (enorm_fourierSeries_le _ x).trans ((hker _).trans (mul_le_mul' le_rfl (hbd _ hd)))
  · have h := ENNReal.Tendsto.const_mul (a := C')
      (ENNReal.Tendsto.const_mul (a := C) (tendsto_sobNorm_sub_sum_single hc) (Or.inr hC))
      (Or.inr hC')
    simp only [mul_zero] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- The map of a mode is smooth. -/
theorem contDiff_modeMap (hG : IsOfOrder d G) (n : ι → ℤ) : ContDiff ℝ ∞ (modeMap G n) := by
  unfold modeMap
  refine ContDiff.sum fun i _ => ?_
  exact (((ContinuousLinearMap.smulRightL ℂ V W)
    (innerSL ℂ (stdOrthonormalBasis ℂ V i))).restrictScalars ℝ).contDiff.comp
      (contDiff_infty_fourierSeries
        (hG.kerNorm_ne_top fun s => sobNorm_single_ne_top s n _))

/-- The derivatives of the map of a mode grow at most polynomially in the mode. -/
theorem exists_norm_iteratedFDeriv_modeMap_le (hG : IsOfOrder d G) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖iteratedFDeriv ℝ j (modeMap G n) x‖ ≤
      C * weight n ^ ((j : ℤ) + Fintype.card ι + d) := by
  obtain ⟨C, hC, hker⟩ := exists_kerNorm_le_sobNorm (ι := ι) W j
  obtain ⟨C', hC', hbd⟩ := hG.exists_bound ((j : ℤ) + Fintype.card ι)
  set e := stdOrthonormalBasis ℂ V
  let Λ : Fin (Module.finrank ℂ V) → W →L[ℝ] V →L[ℂ] W := fun i =>
    ((ContinuousLinearMap.smulRightL ℂ V W) (innerSL ℂ (e i))).restrictScalars ℝ
  refine ⟨∑ i, ‖Λ i‖ * ((2 * Real.pi) ^ j * (C * C').toReal), by positivity, fun n x => ?_⟩
  have hrap : ∀ i r, kerNorm r (G (Pi.single n (e i))) ≠ ⊤ := fun i =>
    hG.kerNorm_ne_top fun s => sobNorm_single_ne_top s n _
  have hfs : ∀ i, ContDiff ℝ ∞ (fourierSeries (G (Pi.single n (e i)))) := fun i =>
    contDiff_infty_fourierSeries (hrap i)
  have hΛ : ∀ i, ContDiff ℝ ∞ fun y => Λ i (fourierSeries (G (Pi.single n (e i))) y) := fun i =>
    (Λ i).contDiff.comp (hfs i)
  rw [show modeMap G n = fun y => ∑ i, Λ i (fourierSeries (G (Pi.single n (e i))) y) from rfl,
    iteratedFDeriv_fun_sum_apply fun i _ =>
      ((hΛ i).of_le (by exact_mod_cast le_top)).contDiffAt, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine ((Λ i).norm_iteratedFDeriv_comp_left ((hfs i).contDiffAt (x := x))
    (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_iteratedFDeriv_fourierSeries_le (hrap i) j x).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hs : sobNorm ((j : ℤ) + Fintype.card ι + d) (Pi.single n (e i) : (ι → ℤ) → V) =
      ENNReal.ofReal (weight n ^ ((j : ℤ) + Fintype.card ι + d)) := by
    rw [sobNorm, ellTwo, tsum_eq_single n fun m hm => by simp [hm], ← ENNReal.rpow_mul]
    norm_num [← ofReal_norm, e.orthonormal.1 i]
  have h := (hker (G (Pi.single n (e i)))).trans
    (mul_le_mul' le_rfl (hbd _ (sobNorm_single_ne_top _ n (e i))))
  rw [hs, ← mul_assoc] at h
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hC')
    ENNReal.ofReal_ne_top) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zpow_pos (weight_pos n) _).le]

/-- The derivatives of a character in other variables times the map of a mode grow at most
polynomially in both. -/
theorem exists_norm_iteratedFDeriv_character_modeMap_le (hG : IsOfOrder d G) (κ : Type*)
    [Fintype κ] (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : κ → ℤ) (n : ι → ℤ) (p : (κ → ℝ) × (ι → ℝ)),
      ‖iteratedFDeriv ℝ j (fun q => character k q.1 • modeMap G n q.2) p‖ ≤
        C * (weight k ^ j * weight n ^ ((j : ℤ) + Fintype.card ι + d)) := by
  choose C hC0 hC using hG.exists_norm_iteratedFDeriv_modeMap_le
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (2 * Real.pi) ^ i * C (j - i),
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hC0 _), fun k n p => ?_⟩
  have hch : ContDiff ℝ ∞ (character k) := contDiff_character k
  have hfst := (ContinuousLinearMap.fst ℝ (κ → ℝ) (ι → ℝ)).contDiff (n := ∞)
  have hsnd := (ContinuousLinearMap.snd ℝ (κ → ℝ) (ι → ℝ)).contDiff (n := ∞)
  refine (norm_iteratedFDeriv_smul_le (hch.comp hfst) ((hG.contDiff_modeMap n).comp hsnd) p
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : ‖iteratedFDeriv ℝ i (fun q : (κ → ℝ) × (ι → ℝ) => character k q.1) p‖ ≤
      (2 * Real.pi) ^ i * weight k ^ i := by
    refine (norm_iteratedFDeriv_comp_clm_le hch (ContinuousLinearMap.fst ℝ (κ → ℝ) (ι → ℝ))
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def]) i p).trans ?_
    simpa [mul_pow] using norm_iteratedFDeriv_character_smul_le i k (1 : ℂ) p.1
  have h2 := (norm_iteratedFDeriv_comp_clm_le (hG.contDiff_modeMap n)
    (ContinuousLinearMap.snd ℝ (κ → ℝ) (ι → ℝ)) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def])
    (j - i) p).trans (hC (j - i) n p.2)
  have hwn := weight_pos n
  have hwk := weight_pos k
  calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q : (κ → ℝ) × (ι → ℝ) => character k q.1) p‖ *
        ‖iteratedFDeriv ℝ (j - i) (modeMap G n ∘ ContinuousLinearMap.snd ℝ (κ → ℝ) (ι → ℝ)) p‖
      ≤ (j.choose i : ℝ) * ((2 * Real.pi) ^ i * weight k ^ i) *
          (C (j - i) * weight n ^ (((j - i : ℕ) : ℤ) + Fintype.card ι + d)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
          (by positivity)
    _ ≤ (j.choose i : ℝ) * ((2 * Real.pi) ^ i * weight k ^ j) *
          (C (j - i) * weight n ^ ((j : ℤ) + Fintype.card ι + d)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (one_le_weight k) hij) (by positivity)) (by positivity))
          (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_le_weight n) (by omega)) (hC0 _))
          (mul_nonneg (hC0 _) (zpow_pos hwn _).le) (by positivity)
    _ = _ := by ring

end IsOfOrder

/-- The kernel of a smoothing operator. -/
def smoothingKernel (G : ((ι → ℤ) → V) → (ι → ℤ) → W) (p : (ι → ℝ) × (ι → ℝ)) : V →L[ℂ] W :=
  ∑' n, character (-n) p.1 • modeMap G n p.2

namespace IsSmoothing

/-- A smoothing operator has a rapidly decreasing bound for every number of derivatives. -/
theorem exists_summable_bound (hG : IsSmoothing G) (j : ℕ) : ∃ v : (ι → ℤ) → ℝ, Summable v ∧
    ∀ n p, ‖iteratedFDeriv ℝ j
      (fun q : (ι → ℝ) × (ι → ℝ) => character (-n) q.1 • modeMap G n q.2) p‖ ≤ v n := by
  obtain ⟨C, -, hC⟩ :=
    (hG (-(2 * j : ℤ) - 3 * Fintype.card ι)).exists_norm_iteratedFDeriv_character_modeMap_le ι j
  refine ⟨fun n => C * (weight n ^ (2 * Fintype.card ι))⁻¹,
    (summable_inv_weight_pow le_rfl).mul_left C, fun n p => (hC (-n) n p).trans_eq ?_⟩
  dsimp only
  rw [weight_neg, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (weight_pos n).ne']
  congr 2
  push_cast
  ring

/-- **The kernel is smooth.** -/
theorem contDiff_smoothingKernel (hG : IsSmoothing G) : ContDiff ℝ ∞ (smoothingKernel G) := by
  choose v hv hb using hG.exists_summable_bound
  exact contDiff_tsum (N := (⊤ : ℕ∞)) (v := v)
    (fun n => ((contDiff_character (-n)).comp contDiff_fst).smul
      (((hG 0).contDiff_modeMap n).comp contDiff_snd))
    (fun j _ => hv j) fun j n p _ => hb j n p

/-- **A smoothing operator is the integral operator of its kernel** on continuous functions
with coefficients of finite order. -/
theorem fourierSeries_eq_integral [CompleteSpace V] (hG : IsSmoothing G) {f : (ι → ℝ) → V}
    (hfc : Continuous f) (hc : HasFiniteOrder (coeff f)) (x : ι → ℝ) :
    fourierSeries (G (coeff f)) x = ∫ y in unitCube ι, smoothingKernel G (y, x) (f y) := by
  obtain ⟨s, hs⟩ := hc
  obtain ⟨v, hv, hb⟩ := hG.exists_summable_bound 0
  have hb0 : ∀ n y, ‖character (-n) y • modeMap G n x‖ ≤ v n := fun n y => by
    simpa using hb n (y, x)
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hfc.continuousOn
  have hint : ∀ n, IntegrableOn (fun y => (character (-n) y • modeMap G n x) (f y))
      (unitCube ι) := fun n => by
    simpa using integrableOn_unitCube (f := fun y => character (-n) y • modeMap G n x (f y))
      ((contDiff_character (-n) (k := 0)).continuous.smul
        ((modeMap G n x).continuous.comp hfc))
  have hsum : Summable fun n =>
      ∫ y in unitCube ι, ‖(character (-n) y • modeMap G n x) (f y)‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _)
      (fun n => ?_) (hv.mul_right R)
    refine (norm_setIntegral_le_of_norm_le_const (by simp [volume_unitCube]) fun y hy => ?_).trans'
      (le_of_eq (Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)).symm) |>.trans
      (le_of_eq (by simp [measureReal_def, volume_unitCube] : v n * R * _ = v n * R))
    rw [norm_norm]
    exact ((character (-n) y • modeMap G n x).le_opNorm _).trans
      (mul_le_mul (hb0 n y) (hR y (unitCube_subset_Icc hy)) (norm_nonneg _)
        ((norm_nonneg _).trans (hb0 n y)))
  have h := ((hG (s - Fintype.card ι)).hasSum_modeMap (by rwa [add_sub_cancel]) x).tsum_eq
  rw [← h]
  calc ∑' n, modeMap G n x (coeff f n)
      = ∑' n, ∫ y in unitCube ι, (character (-n) y • modeMap G n x) (f y) :=
        tsum_congr fun n => by
          rw [coeff, ← (modeMap G n x).integral_comp_comm
            (integrable_character_smul (integrableOn_unitCube hfc) _)]
          simp
    _ = ∫ y in unitCube ι, ∑' n, (character (-n) y • modeMap G n x) (f y) :=
        integral_tsum_of_summable_integral_norm hint hsum
    _ = _ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        exact ((ContinuousLinearMap.apply ℂ W (f y)).map_tsum
          (Summable.of_norm_bounded hv fun n => hb0 n y)).symm

end IsSmoothing

end EllipticTorus
