/-
The embedding of Sobolev spaces of coefficient families into spaces of differentiable functions.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Canon.Lemmas.Analysis.EllipticTorus.Parseval
import Canon.Lemmas.Analysis.EllipticTorus.Partial

/-!
# Sobolev embedding on the torus

A family with finite norm of order `r + card ι` has a finite weighted absolute sum of exponent
`r`, by the inequality of Cauchy and Schwarz.  Its Fourier series is then a periodic function of
class `C ^ r` with these coefficients, differentiated term by term.  In the other direction the
norm of order `s + k` is controlled by the norms of order `s` of the pure derivatives of order `k`.

## Main definitions

* `EllipticTorus.fourierSeries`: the sum of the Fourier series of a coefficient family.

## Main results

* `EllipticTorus.exists_kerNorm_le_sobNorm`: the embedding inequality.
* `EllipticTorus.contDiff_fourierSeries`, `EllipticTorus.multiPartial_fourierSeries`,
  `EllipticTorus.coeff_fourierSeries`: smoothness, derivatives and coefficients of the series.
* `EllipticTorus.exists_sobNorm_le_deriv`: the norm through pure derivatives.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]

/-- A finite weighted absolute sum gives summable weighted norms. -/
theorem summable_weight_pow_mul_norm {r : ℕ} {c : (ι → ℤ) → V} (hc : kerNorm r c ≠ ⊤) :
    Summable fun n => weight n ^ r * ‖c n‖ :=
  (ENNReal.summable_toReal hc).congr fun n => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (weight_pos n).le _), toReal_enorm]

/-- The embedding inequality: `card ι` orders of the Sobolev norm control an absolute sum. -/
theorem exists_kerNorm_le_sobNorm (V : Type*) [NormedAddCommGroup V] (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c : (ι → ℤ) → V,
      kerNorm r c ≤ C * sobNorm (r + Fintype.card ι) c := by
  set p := Fintype.card ι
  set S : ℝ≥0∞ := ∑' n : ι → ℤ, ENNReal.ofReal (weight n ^ (2 * p))⁻¹
  have hS : S ≠ ⊤ := (summable_inv_weight_pow le_rfl).tsum_ofReal_ne_top
  refine ⟨S ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS, fun c => ?_⟩
  have h := tsum_mul_le_rpow (fun n : ι → ℤ => ENNReal.ofReal (weight n ^ (2 * p))⁻¹)
    fun n => ENNReal.ofReal (weight n ^ (r + 2 * p)) * ‖c n‖ₑ
  have e1 : ∀ n : ι → ℤ, ENNReal.ofReal (weight n ^ (2 * p))⁻¹ *
      (ENNReal.ofReal (weight n ^ (r + 2 * p)) * ‖c n‖ₑ) =
      ENNReal.ofReal (weight n ^ r) * ‖c n‖ₑ := fun n => by
    have hw := (weight_pos n).ne'
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg (weight_pos n).le _)),
      pow_add, mul_comm (weight n ^ r), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw), one_mul]
  have e2 : ∀ n : ι → ℤ, ENNReal.ofReal (weight n ^ (2 * p))⁻¹ *
      (ENNReal.ofReal (weight n ^ (r + 2 * p)) * ‖c n‖ₑ) ^ (2 : ℝ) =
      (ENNReal.ofReal (weight n ^ ((r : ℤ) + p)) * ‖c n‖ₑ) ^ (2 : ℝ) := fun n => by
    have hw := weight_pos n
    simp only [ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (pow_nonneg hw.le _),
      ← ENNReal.ofReal_pow (zpow_nonneg hw.le _), ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hw.le _))]
    rw [show (r : ℤ) + p = ((r + p : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    congr 2
    field_simp
    ring
  simp only [e1, e2] at h
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h'
  norm_num at h'
  simpa [kerNorm, sobNorm, ellTwo] using h'

/-- A finite Sobolev norm of order `r + card ι` gives a finite absolute sum of exponent `r`. -/
theorem kerNorm_ne_top_of_sobNorm {r : ℕ} {c : (ι → ℤ) → V}
    (hc : sobNorm (r + Fintype.card ι) c ≠ ⊤) : kerNorm r c ≠ ⊤ := by
  obtain ⟨C, hC, h⟩ := exists_kerNorm_le_sobNorm (ι := ι) V r
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hc) (h c)

/-- The triangle inequality of the root of a sum of squares for finitely many families. -/
theorem ellTwo_sum_le {α β : Type*} [Countable α] (t : Finset β) (f : β → α → ℝ≥0∞) :
    ellTwo (fun a => ∑ b ∈ t, f b a) ≤ ∑ b ∈ t, ellTwo (f b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ellTwo]
  | insert b t hb ih =>
    simp only [Finset.sum_insert hb]
    exact (ellTwo_add_le _ _).trans (add_le_add le_rfl ih)

variable [NormedSpace ℂ V]

/-- A multiplier of polynomial growth costs as many exponents of the absolute sum. -/
theorem kerNorm_smul_le (r : ℕ) {C : ℝ} {j : ℕ} {q : (ι → ℤ) → ℂ}
    (hq : ∀ n, ‖q n‖ ≤ C * weight n ^ j) (c : (ι → ℤ) → V) :
    kerNorm r (fun n => q n • c n) ≤ ENNReal.ofReal C * kerNorm (r + j) c := by
  rw [kerNorm, kerNorm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hw := pow_nonneg (weight_pos n).le r
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hq n))
    (pow_pos (weight_pos n) _)
  rw [enorm_smul, ← mul_assoc, ← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul hw,
    ← ENNReal.ofReal_mul hC]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  refine (mul_le_mul_of_nonneg_left (hq n) hw).trans_eq ?_
  rw [pow_add]
  ring

/-- The sum of the Fourier series of a coefficient family; zero where it does not converge. -/
def fourierSeries (c : (ι → ℤ) → V) (x : ι → ℝ) : V := ∑' n, character n x • c n

/-- A Fourier series is periodic. -/
theorem isPeriodic_fourierSeries (c : (ι → ℤ) → V) : IsPeriodic (fourierSeries c) := fun x m =>
  tsum_congr fun n => by rw [isPeriodic_character n x m]

/-- The series is bounded by the absolute sum of its coefficients. -/
theorem enorm_fourierSeries_le (c : (ι → ℤ) → V) (x : ι → ℝ) :
    ‖fourierSeries c x‖ₑ ≤ kerNorm 0 c := by
  refine enorm_tsum_le_tsum_enorm.trans_eq (tsum_congr fun n => ?_)
  rw [enorm_smul, ← ofReal_norm, norm_character, pow_zero]

/-- An absolutely summable series converges at every point. -/
theorem summable_character_smul [CompleteSpace V] {c : (ι → ℤ) → V} (hc : kerNorm 0 c ≠ ⊤)
    (x : ι → ℝ) : Summable fun n => character n x • c n :=
  Summable.of_norm ((summable_norm_of_kerNorm hc).congr fun n => by
    rw [norm_smul, norm_character, one_mul])

/-- The derivatives of order `k` of a term of a Fourier series grow like `(2 π J n) ^ k`. -/
theorem norm_iteratedFDeriv_character_smul_le (k : ℕ) (n : ι → ℤ) (v : V) (x : ι → ℝ) :
    ‖iteratedFDeriv ℝ k (fun y => character n y • v) x‖ ≤
      (2 * Real.pi * weight n) ^ k * ‖v‖ := by
  set a : ℂ := 2 * Real.pi * Complex.I with ha
  set L : (ι → ℝ) →L[ℝ] ℝ := ∑ i, (n i : ℝ) • ContinuousLinearMap.proj i with hL
  have hchar : (fun y => character n y • v) = (fun t : ℝ => Complex.exp (a * t) • v) ∘ L := by
    funext y
    simp [character, hL, ha]
  have hLn : ‖L‖ ≤ weight n := by
    refine ContinuousLinearMap.opNorm_le_bound _ (weight_pos n).le fun y => ?_
    rw [show L y = ∑ i, (n i : ℝ) * y i by simp [hL]]
    refine (norm_sum_le _ _).trans ?_
    rw [weight, add_mul, one_mul, Finset.sum_mul]
    refine le_add_of_nonneg_of_le (norm_nonneg _) (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (abs_nonneg _)
  have hd : ∀ (l : ℕ) (t : ℝ), HasDerivAt (fun s : ℝ => Complex.exp (a * s) • (a ^ l • v))
      (Complex.exp (a * t) • (a ^ (l + 1) • v)) t := by
    intro l t
    have h : HasDerivAt (fun s : ℝ => Complex.exp (a * s)) (Complex.exp (a * t) * (a * 1)) t :=
      (((hasDerivAt_id (t : ℂ)).const_mul a).cexp).comp_ofReal
    convert h.smul_const (a ^ l • v) using 1
    rw [smul_smul, smul_smul, pow_succ]
    congr 1
    ring
  have hit : ∀ l : ℕ, iteratedDeriv l (fun s : ℝ => Complex.exp (a * s) • v) =
      fun s : ℝ => Complex.exp (a * s) • (a ^ l • v) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih => rw [iteratedDeriv_succ, ih]; exact funext fun t => (hd l t).deriv
  have hg : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (a * s) • v :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).smul contDiff_const
  rw [hchar, L.iteratedFDeriv_comp_right hg x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hit, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h2π : ‖a‖ = 2 * Real.pi := by simp [ha, abs_of_pos Real.pi_pos]
  have he : ‖Complex.exp (a * (L x : ℂ))‖ = 1 := by simp [ha, Complex.norm_exp]
  rw [norm_smul, norm_smul, norm_pow, h2π, he, one_mul, mul_right_comm, ← mul_pow]
  gcongr

variable [CompleteSpace V]

/-- A finite absolute sum of exponent `k` gives a series of class `C ^ k`. -/
theorem contDiff_fourierSeries {k : ℕ} {c : (ι → ℤ) → V} (hc : kerNorm k c ≠ ⊤) :
    ContDiff ℝ k (fourierSeries c) := by
  refine contDiff_tsum (N := (k : ℕ∞))
    (v := fun j n => (2 * Real.pi) ^ j * (weight n ^ k * ‖c n‖))
    (fun n => (contDiff_character n).smul contDiff_const)
    (fun j _ => (summable_weight_pow_mul_norm hc).mul_left _) fun j n x hj => ?_
  refine (norm_iteratedFDeriv_character_smul_le j n (c n) x).trans ?_
  rw [mul_pow, mul_assoc]
  gcongr
  · exact one_le_weight n
  · exact_mod_cast hj

/-- An absolutely summable series is continuous. -/
theorem continuous_fourierSeries {c : (ι → ℤ) → V} (hc : kerNorm 0 c ≠ ⊤) :
    Continuous (fourierSeries c) :=
  (contDiff_fourierSeries hc).continuous

/-- Rapidly decreasing coefficients give a smooth series. -/
theorem contDiff_infty_fourierSeries {c : (ι → ℤ) → V} (hc : ∀ r, kerNorm r c ≠ ⊤) :
    ContDiff ℝ ∞ (fourierSeries c) :=
  contDiff_infty.2 fun k => contDiff_fourierSeries (hc k)

/-- Finite norms of all orders give a smooth series. -/
theorem contDiff_infty_fourierSeries_of_sobNorm {c : (ι → ℤ) → V}
    (hc : ∀ s, sobNorm s c ≠ ⊤) : ContDiff ℝ ∞ (fourierSeries c) :=
  contDiff_infty_fourierSeries fun _ => kerNorm_ne_top_of_sobNorm (hc _)

variable [DecidableEq ι]

/-- A series with finite absolute sum of exponent one is differentiated term by term. -/
theorem partialAlong_fourierSeries (i : ι) {c : (ι → ℤ) → V} (hc : kerNorm 1 c ≠ ⊤) :
    partialAlong i (fourierSeries c) =
      fourierSeries fun n => (2 * Real.pi * Complex.I * (n i : ℂ)) • c n := by
  have hd : ∀ n, Differentiable ℝ fun y : ι → ℝ => character n y • c n := fun n =>
    ((contDiff_character n (k := 1)).smul contDiff_const).differentiable one_ne_zero
  have hsum : Summable fun n => 2 * Real.pi * (weight n ^ 1 * ‖c n‖) :=
    (summable_weight_pow_mul_norm hc).mul_left _
  have hb : ∀ n x, ‖fderiv ℝ (fun y : ι → ℝ => character n y • c n) x‖ ≤
      2 * Real.pi * (weight n ^ 1 * ‖c n‖) := fun n x => by
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_character_smul_le 1 n (c n) x).trans_eq ?_
    ring
  funext x
  have hterm : Summable fun n => fderiv ℝ (fun y : ι → ℝ => character n y • c n) x :=
    Summable.of_norm_bounded hsum fun n => hb n x
  have hf : fderiv ℝ (fourierSeries c) x =
      ∑' n, fderiv ℝ (fun y : ι → ℝ => character n y • c n) x :=
    fderiv_tsum_apply hsum hd hb
      (summable_character_smul (ne_top_of_le_ne_top hc (kerNorm_mono zero_le_one c)) 0) x
  rw [partialAlong, hf]
  refine ((ContinuousLinearMap.apply ℝ V (Pi.single i (1 : ℝ))).map_tsum hterm).trans ?_
  refine tsum_congr fun n => ?_
  rw [ContinuousLinearMap.apply_apply,
    fderiv_smul_const ((contDiff_character n (k := 1)).differentiable one_ne_zero x),
    ContinuousLinearMap.smulRight_apply, fderiv_character_apply]
  simp [Pi.single_apply, apply_ite Complex.ofReal, smul_smul, mul_comm]

omit [DecidableEq ι] in
/-- The multiplier along a list of coordinates grows with the length of the list. -/
theorem norm_prod_map_le (l : List ι) (n : ι → ℤ) :
    ‖(l.map fun i => 2 * Real.pi * Complex.I * (n i : ℂ)).prod‖ ≤
      (2 * Real.pi) ^ l.length * weight n ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ', pow_succ',
      mul_mul_mul_comm]
    refine mul_le_mul ?_ ih (norm_nonneg _) (mul_nonneg (by positivity) (weight_pos n).le)
    have h : |(n i : ℝ)| ≤ weight n :=
      (Finset.single_le_sum (f := fun j => |(n j : ℝ)|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    simpa [abs_of_pos Real.pi_pos] using
      mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two Real.pi_pos.le)

/-- Iterated partial derivatives of a series are taken term by term. -/
theorem partialList_fourierSeries (l : List ι) {c : (ι → ℤ) → V}
    (hc : kerNorm l.length c ≠ ⊤) :
    partialList l (fourierSeries c) =
      fourierSeries fun n => (l.map fun i => 2 * Real.pi * Complex.I * (n i : ℂ)).prod • c n := by
  induction l with
  | nil => simp [partialList]
  | cons i l ih =>
    have hl : kerNorm l.length c ≠ ⊤ :=
      ne_top_of_le_ne_top hc (kerNorm_mono (by simp) c)
    have hc' : kerNorm 1
        (fun n => (l.map fun i => 2 * Real.pi * Complex.I * (n i : ℂ)).prod • c n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (kerNorm_smul_le 1 (norm_prod_map_le l) c)
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simpa [add_comm] using hc)
    rw [partialList, ih hl, partialAlong_fourierSeries i hc']
    simp [smul_smul]

/-- The derivative with a multi-index of a series has the derived family as coefficients. -/
theorem multiPartial_fourierSeries (α : ι → ℕ) {c : (ι → ℤ) → V}
    (hc : kerNorm (degree α) c ≠ ⊤) :
    multiPartial α (fourierSeries c) = fourierSeries (deriv α c) := by
  rw [multiPartial, partialList_fourierSeries _ (by rwa [length_indexList])]
  exact congrArg fourierSeries (funext fun n => by rw [deriv, monomial_eq_prod])

omit [DecidableEq ι] in
/-- The coefficients of an absolutely summable series. -/
theorem coeff_fourierSeries {c : (ι → ℤ) → V} (hc : kerNorm 0 c ≠ ⊤) :
    coeff (fourierSeries c) = c := by
  classical
  funext n
  have hint : ∀ m, Integrable (fun x => character (-n) x • (character m x • c m))
      (volume.restrict (unitCube ι)) := fun m => integrable_character_smul
    (integrableOn_unitCube ((contDiff_character m (k := 0)).continuous.smul continuous_const)) _
  have hsum : Summable fun m =>
      ∫ x in unitCube ι, ‖character (-n) x • (character m x • c m)‖ := by
    refine (summable_norm_of_kerNorm hc).congr fun m => ?_
    simp [norm_smul, Measure.real, volume_unitCube]
  calc coeff (fourierSeries c) n
      = ∫ x in unitCube ι, ∑' m, character (-n) x • (character m x • c m) :=
        integral_congr_ae (Eventually.of_forall fun x =>
          ((summable_character_smul hc x).tsum_const_smul _).symm)
    _ = ∑' m, coeff (fun x => character m x • c m) n :=
        (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = c n := by simp [coeff_character]

omit [DecidableEq ι] in
/-- A continuous periodic function with absolutely summable coefficients is its series. -/
theorem eq_fourierSeries {f : (ι → ℝ) → V} (hf : IsPeriodic f) (hfc : Continuous f)
    (hc : kerNorm 0 (coeff f) ≠ ⊤) : f = fourierSeries (coeff f) :=
  funext fun x => (tsum_character_smul_coeff hf hfc (summable_norm_of_kerNorm hc) x).symm

/-- The coefficients of a derivative of a smooth periodic function. -/
theorem coeff_multiPartial {f : (ι → ℝ) → V} (hf : IsPeriodic f) (hd : ContDiff ℝ ∞ f)
    (α : ι → ℕ) : coeff (multiPartial α f) = deriv α (coeff f) := by
  have hr := fun r => kerNorm_coeff_ne_top r hf hd
  conv_lhs => rw [eq_fourierSeries hf hd.continuous (hr 0),
    multiPartial_fourierSeries α (hr _)]
  refine coeff_fourierSeries (ne_top_of_le_ne_top ?_ (kerNorm_smul_le 0 (norm_monomial_le α) _))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hr _)

omit [CompleteSpace V] in
/-- The norm of order `s + k` is controlled by the family and its pure derivatives of order
`k`. -/
theorem exists_sobNorm_le_deriv (s : ℤ) (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c : (ι → ℤ) → V,
    sobNorm (s + k) c ≤ C * (sobNorm s c + ∑ i, sobNorm s (deriv (Pi.single i k) c)) := by
  set d : ℝ := (Fintype.card (Option ι) : ℝ) ^ k
  refine ⟨ENNReal.ofReal d, ENNReal.ofReal_ne_top, fun c => ?_⟩
  have hwk : ∀ n : ι → ℤ, weight n ^ k ≤ d * (1 + ∑ i, ‖monomial (Pi.single i k) n‖) := by
    intro n
    let f : Option ι → ℝ := fun o => o.elim 1 fun i => |(n i : ℝ)|
    obtain ⟨o, ho⟩ := Finite.exists_max f
    have hf0 : ∀ o, 0 ≤ f o := fun o => by cases o <;> simp [f]
    have hw : weight n = ∑ o, f o := by simp [weight, f, Fintype.sum_option]
    have hm : ∀ i, |(n i : ℝ)| ^ k ≤ ‖monomial (Pi.single i k) n‖ := fun i => by
      rw [monomial, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp),
        Pi.single_eq_same, norm_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
      have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      simpa [abs_of_pos Real.pi_pos] using le_mul_of_one_le_left (abs_nonneg (n i : ℝ)) h2
    calc weight n ^ k ≤ ((Fintype.card (Option ι) : ℝ) * f o) ^ k := by
          refine pow_le_pow_left₀ (weight_pos n).le (hw.trans_le ?_) _
          simpa using Finset.sum_le_sum fun o' (_ : o' ∈ Finset.univ) => ho o'
      _ ≤ d * ∑ o', f o' ^ k := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (fun o' _ => pow_nonneg (hf0 o') k) (Finset.mem_univ o)) (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Fintype.sum_option]
          simpa [f] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm i
  have key : ∀ n, ENNReal.ofReal (weight n ^ (s + k)) * ‖c n‖ₑ ≤
      ENNReal.ofReal d * (ENNReal.ofReal (weight n ^ s) * ‖c n‖ₑ +
        ∑ i, ENNReal.ofReal (weight n ^ s) * ‖deriv (Pi.single i k) c n‖ₑ) := by
    intro n
    have hs := zpow_nonneg (weight_pos n).le s
    have hr : weight n ^ (s + k) * ‖c n‖ ≤ d * (weight n ^ s * ‖c n‖ +
        ∑ i, weight n ^ s * ‖deriv (Pi.single i k) c n‖) := by
      rw [zpow_add₀ (weight_pos n).ne', zpow_natCast]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwk n) hs)
        (norm_nonneg _)).trans_eq ?_
      simp only [deriv, norm_smul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have := ENNReal.ofReal_le_ofReal hr
    rwa [ENNReal.ofReal_mul (zpow_nonneg (weight_pos n).le _), ofReal_norm,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
        (Finset.sum_nonneg fun i _ => mul_nonneg hs (norm_nonneg _)),
      ENNReal.ofReal_mul hs, ofReal_norm,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hs (norm_nonneg _),
      Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul hs, ofReal_norm]] at this
  refine (ellTwo_mono key).trans ?_
  rw [ellTwo_const_mul]
  exact mul_le_mul' le_rfl ((ellTwo_add_le _ _).trans (add_le_add le_rfl (ellTwo_sum_le _ _)))

end EllipticTorus
