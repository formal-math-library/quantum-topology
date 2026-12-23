/-
Smooth periodic functions of several real variables and their Fourier series.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.WeightedConvolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries

/-!
# Fourier series of smooth periodic functions

A function on `ℝ^d` with periods `ℤ^d` is smooth exactly when it is the sum of a Fourier series
with rapidly decreasing coefficients.  The derivative of such a series is taken term by term, the
product of two series has the convolution for its coefficients, and the coefficients of a smooth
periodic function `u` satisfy `(1 + ‖n‖)^N ‖c n‖ ≤ 2^N M` when the pure derivatives of `u` of
order at most `N` are bounded by `M`.

## Main results

* `FloerAnalysis.Beltrami.contDiff_series`, `FloerAnalysis.Beltrami.fderiv_series`: smoothness and
  derivative of a series with rapidly decreasing coefficients.
* `FloerAnalysis.Beltrami.series_mul_series`: the product of two series.
* `FloerAnalysis.Beltrami.norm_coeff_mul_le`: decay of the coefficients.
* `FloerAnalysis.Beltrami.series_coeff`: a smooth periodic function is the sum of its series.
-/

open scoped ContDiff Real Topology ENNReal
open MeasureTheory

noncomputable section

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace FloerAnalysis.Beltrami

variable {d : ℕ}

/-- The linear form `x ↦ ∑ j, n j x j`. -/
def dot (n : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ j, (n j : ℝ) • ContinuousLinearMap.proj j

/-- The linear form at a vector. -/
theorem dot_apply (n : Fin d → ℤ) (v : Fin d → ℝ) : dot n v = ∑ j, (n j : ℝ) * v j := by
  simp [dot]

/-- The linear form at a coordinate vector. -/
theorem dot_single (n : Fin d → ℤ) (j : Fin d) : dot n (Pi.single j 1) = n j := by
  rw [dot_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- The linear form has norm at most `d ‖n‖`. -/
theorem norm_dot_le (n : Fin d → ℤ) : ‖dot n‖ ≤ d * ‖n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [dot_apply]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => ‖n‖ * ‖v‖) fun j _ => ?_) ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, ← Int.norm_eq_abs]
    exact norm_le_pi_norm n j
  · simp [mul_assoc]

/-- The character `x ↦ exp (2π i n · x)`. -/
def phase (n : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (dot n x : ℂ))

/-- A character has modulus one. -/
theorem norm_phase (n : Fin d → ℤ) (x : Fin d → ℝ) : ‖phase n x‖ = 1 := by
  simp [phase, Complex.norm_exp]

/-- The character of a sum of frequencies is the product of the characters. -/
theorem phase_add (n m : Fin d → ℤ) (x : Fin d → ℝ) :
    phase (n + m) x = phase n x * phase m x := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  rw [dot_apply, dot_apply, dot_apply]
  push_cast [Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The one-variable exponential `t ↦ exp (c t)` has the iterated derivatives `c^k exp (c t)`. -/
theorem iteratedDeriv_exp_mul_ofReal (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => Complex.exp (c * t)) =
      fun t : ℝ => c ^ k * Complex.exp (c * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h : HasDerivAt (fun t : ℝ => c ^ k * Complex.exp (c * t))
        (c ^ k * (Complex.exp (c * t) * (c * 1))) t :=
      ((((hasDerivAt_id (t : ℂ)).const_mul c).cexp).const_mul (c ^ k)).comp_ofReal
    rw [h.deriv]
    ring

/-- A character is smooth. -/
theorem contDiff_phase (n : Fin d → ℤ) {N : ℕ∞ω} : ContDiff ℝ N (phase n) := by
  unfold phase
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (dot n).contDiff)).cexp

/-- The bound on the iterated derivatives of a character. -/
theorem norm_iteratedFDeriv_phase_le (n : Fin d → ℤ) (k : ℕ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ k (phase n) x‖ ≤ (2 * π * d * ‖n‖) ^ k := by
  have hφ : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (2 * π * Complex.I * (t : ℂ)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hrw : iteratedFDeriv ℝ k (phase n) x =
      (iteratedFDeriv ℝ k (fun t : ℝ => Complex.exp (2 * π * Complex.I * (t : ℂ)))
        (dot n x)).compContinuousLinearMap fun _ => dot n :=
    (dot n).iteratedFDeriv_comp_right hφ x (by exact_mod_cast le_top)
  rw [hrw]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_exp_mul_ofReal]
  have h1 : ‖(2 * π * Complex.I : ℂ) ^ k * Complex.exp (2 * π * Complex.I * (dot n x : ℂ))‖ =
      (2 * π) ^ k := by
    simp [Complex.norm_exp, norm_pow, abs_of_pos Real.pi_pos]
  rw [h1, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  calc 2 * π * ‖dot n‖ ≤ 2 * π * (d * ‖n‖) :=
        mul_le_mul_of_nonneg_left (norm_dot_le n) (by positivity)
    _ = 2 * π * d * ‖n‖ := by ring

/-- A family of coefficients decreases rapidly. -/
def RapidDecay (c : (Fin d → ℤ) → ℂ) : Prop :=
  ∀ k : ℕ, Summable fun n => (1 + ‖n‖) ^ k * ‖c n‖

/-- A rapidly decreasing family is absolutely summable. -/
theorem RapidDecay.summable_norm {c : (Fin d → ℤ) → ℂ} (hc : RapidDecay c) :
    Summable fun n => ‖c n‖ := by
  simpa using hc 0

/-- A rapidly decreasing family times a family of polynomial growth decreases rapidly. -/
theorem RapidDecay.mul {c : (Fin d → ℤ) → ℂ} (hc : RapidDecay c) {b : (Fin d → ℤ) → ℂ}
    {C : ℝ} {l : ℕ} (hb : ∀ n, ‖b n‖ ≤ C * (1 + ‖n‖) ^ l) :
    RapidDecay fun n => b n * c n := by
  intro k
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((hc (k + l)).mul_left C)
  rw [norm_mul, pow_add]
  calc (1 + ‖n‖) ^ k * (‖b n‖ * ‖c n‖)
      ≤ (1 + ‖n‖) ^ k * (C * (1 + ‖n‖) ^ l * ‖c n‖) := by gcongr; exact hb n
    _ = C * ((1 + ‖n‖) ^ k * (1 + ‖n‖) ^ l * ‖c n‖) := by ring

/-- The sum of the Fourier series with coefficients `c`. -/
def series (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ := ∑' n, c n * phase n x

/-- The terms of an absolutely summable series are summable at every point. -/
theorem summable_mul_phase {c : (Fin d → ℤ) → ℂ} (hc : Summable fun n => ‖c n‖) (x : Fin d → ℝ) :
    Summable fun n => c n * phase n x :=
  Summable.of_norm (by simpa [norm_phase] using hc)

/-- The sum of a series is bounded by the sum of the moduli of its coefficients. -/
theorem norm_series_le {c : (Fin d → ℤ) → ℂ} (hc : Summable fun n => ‖c n‖) (x : Fin d → ℝ) :
    ‖series c x‖ ≤ ∑' n, ‖c n‖ := by
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · simpa [norm_phase] using hc
  · simp [norm_phase]

/-- A series with rapidly decreasing coefficients is smooth. -/
theorem contDiff_series {c : (Fin d → ℤ) → ℂ} (hc : RapidDecay c) :
    ContDiff ℝ ∞ (series c) := by
  refine contDiff_tsum (v := fun k n => ‖c n‖ * (2 * π * d * ‖n‖) ^ k)
    (fun n => contDiff_const.mul (contDiff_phase n)) (fun k _ => ?_) fun k n x _ => ?_
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((hc k).mul_left ((2 * π * d) ^ k))
    rw [mul_pow]
    calc ‖c n‖ * ((2 * π * d) ^ k * ‖n‖ ^ k)
        ≤ ‖c n‖ * ((2 * π * d) ^ k * (1 + ‖n‖) ^ k) := by gcongr; linarith
      _ = (2 * π * d) ^ k * ((1 + ‖n‖) ^ k * ‖c n‖) := by ring
  · have hsm : (fun y => c n * phase n y) = c n • phase n := funext fun y => rfl
    rw [hsm, iteratedFDeriv_const_smul_apply
      ((contDiff_phase n).contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_phase_le n k x) (norm_nonneg _)

/-- The derivative of a series is taken term by term. -/
theorem fderiv_series {c : (Fin d → ℤ) → ℂ} (hc : RapidDecay c) (x v : Fin d → ℝ) :
    fderiv ℝ (series c) x v =
      series (fun n => 2 * π * Complex.I * (dot n v : ℂ) * c n) x := by
  have hd : ∀ n y, HasFDerivAt (fun y => c n * phase n y)
      (c n • (phase n y • ((2 * π * Complex.I : ℂ) • Complex.ofRealCLM.comp (dot n)))) y :=
    fun n y => (((Complex.ofRealCLM.comp (dot n)).hasFDerivAt.const_mul
      (2 * π * Complex.I : ℂ)).cexp).const_mul (c n)
  have hv : Summable fun n => 2 * π * d * ((1 + ‖n‖) ^ 1 * ‖c n‖) := (hc 1).mul_left _
  have hbd : ∀ n y, ‖c n • (phase n y • ((2 * π * Complex.I : ℂ) •
      Complex.ofRealCLM.comp (dot n)))‖ ≤ 2 * π * d * ((1 + ‖n‖) ^ 1 * ‖c n‖) := fun n y => by
    rw [norm_smul, norm_smul, norm_smul, norm_phase, one_mul, pow_one]
    have h1 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    have h2 : ‖Complex.ofRealCLM.comp (dot n)‖ ≤ d * (1 + ‖n‖) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [Complex.ofRealCLM_norm, one_mul]
      exact (norm_dot_le n).trans (by gcongr; linarith)
    rw [h1]
    calc ‖c n‖ * (2 * π * ‖Complex.ofRealCLM.comp (dot n)‖)
        ≤ ‖c n‖ * (2 * π * (d * (1 + ‖n‖))) := by gcongr
      _ = 2 * π * d * ((1 + ‖n‖) * ‖c n‖) := by ring
  have h := hasFDerivAt_tsum hv hd hbd (summable_mul_phase hc.summable_norm 0) x
  rw [show series c = fun y => ∑' n, c n * phase n y from rfl, h.fderiv]
  have hsum : Summable fun n => c n • (phase n x • ((2 * π * Complex.I : ℂ) •
      Complex.ofRealCLM.comp (dot n))) := Summable.of_norm_bounded hv fun n => hbd n x
  rw [show (∑' n, c n • (phase n x • ((2 * π * Complex.I : ℂ) •
      Complex.ofRealCLM.comp (dot n)))) v = ∑' n, (c n • (phase n x • ((2 * π * Complex.I : ℂ) •
      Complex.ofRealCLM.comp (dot n)))) v from
    (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hsum]
  refine tsum_congr fun n => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  ring

/-- The product of two absolutely summable series has the convolution for its coefficients. -/
theorem series_mul_series {f g : (Fin d → ℤ) → ℂ} (hf : Summable fun n => ‖f n‖)
    (hg : Summable fun n => ‖g n‖) (x : Fin d → ℝ) :
    series f x * series g x = series (conv f g) x := by
  set F : (Fin d → ℤ) → ℂ := fun n => f n * phase n x with hF
  set G : (Fin d → ℤ) → ℂ := fun n => g n * phase n x with hG
  have hF' : Summable fun n => ‖F n‖ := by simpa [hF, norm_phase] using hf
  have hG' : Summable fun n => ‖G n‖ := by simpa [hG, norm_phase] using hg
  let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hFG : Summable fun z : (Fin d → ℤ) × (Fin d → ℤ) => F z.1 * G z.2 :=
    summable_mul_of_summable_norm hF' hG'
  rw [show series f x = ∑' n, F n from rfl, show series g x = ∑' n, G n from rfl,
    tsum_mul_tsum_of_summable_norm hF' hG', ← e.tsum_eq (fun z => F z.1 * G z.2)]
  have hp : Summable fun z => F (e z).1 * G (e z).2 := e.summable_iff.2 hFG
  rw [hp.tsum_prod]
  refine tsum_congr fun n => ?_
  rw [conv, ← tsum_mul_right]
  refine tsum_congr fun a => ?_
  simp only [e, Equiv.coe_fn_mk, hF, hG]
  rw [show f a * g (n - a) * phase n x = f a * g (n - a) * (phase a x * phase (n - a) x) by
    rw [← phase_add, add_sub_cancel]]
  ring

/-- A function on `ℝ^d` with periods `ℤ^d`. -/
def IsPeriodic (u : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ (x : Fin d → ℝ) (m : Fin d → ℤ), u (x + fun j => (m j : ℝ)) = u x

/-- The projection of `ℝ^d` to the torus. -/
def proj (x : Fin d → ℝ) : UnitAddTorus (Fin d) := fun j => (x j : UnitAddCircle)

/-- The projection is an open quotient map. -/
theorem isOpenQuotientMap_proj : IsOpenQuotientMap (proj (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

/-- The function on the torus of a periodic function. -/
def descend (u : (Fin d → ℝ) → ℂ) (q : UnitAddTorus (Fin d)) : ℂ :=
  u (Function.surjInv isOpenQuotientMap_proj.surjective q)

/-- The function on the torus pulls back to the periodic function. -/
theorem descend_proj {u : (Fin d → ℝ) → ℂ} (hu : IsPeriodic u) (x : Fin d → ℝ) :
    descend u (proj x) = u x := by
  set y := Function.surjInv isOpenQuotientMap_proj.surjective (proj x)
  have hy : proj y = proj x := Function.surjInv_eq isOpenQuotientMap_proj.surjective (proj x)
  have hex : ∀ j, ∃ m : ℤ, (m : ℝ) = y j - x j := fun j => by
    have h := congrFun hy j
    rw [proj, proj, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨m, hm⟩ := h
    exact ⟨-m, by push_cast; simp at hm; linarith⟩
  choose m hm using hex
  rw [descend, ← hu x m]
  congr 1
  funext j
  simp [y, hm j]

/-- A continuous periodic function gives a continuous function on the torus. -/
theorem continuous_descend {u : (Fin d → ℝ) → ℂ} (hu : IsPeriodic u) (hc : Continuous u) :
    Continuous (descend u) := by
  rw [isOpenQuotientMap_proj.isQuotientMap.continuous_iff]
  exact hc.congr fun x => (descend_proj hu x).symm

/-- The Fourier coefficients of a periodic function. -/
def coeff (u : (Fin d → ℝ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (descend u) n

/-- Mathlib's monomial at a projected point is the character. -/
theorem mFourier_proj (n : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier n (proj x) = phase n x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, proj, fourier_coe_apply]
  rw [← Complex.exp_sum, phase, dot_apply]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A bound on a periodic function bounds its coefficients. -/
theorem norm_coeff_le {u : (Fin d → ℝ) → ℂ} {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) (n : Fin d → ℤ) :
    ‖coeff u n‖ ≤ M := by
  refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun q => ?_)).trans (by simp)
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_right
    (((UnitAddTorus.mFourier (-n)).norm_coe_le_norm q).trans_eq UnitAddTorus.mFourier_norm)
    (norm_nonneg _)).trans ?_
  rw [one_mul]
  exact hM _

/-- The derivative along the `j`-th coordinate. -/
def partialDeriv (j : Fin d) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ u x (Pi.single j 1)

/-- A coordinate derivative of a smooth function is smooth. -/
theorem contDiff_partialDeriv (j : Fin d) {u : (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (partialDeriv j u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

/-- A coordinate derivative of a periodic function is periodic. -/
theorem IsPeriodic.partialDeriv {u : (Fin d → ℝ) → ℂ} (hu : IsPeriodic u) (j : Fin d) :
    IsPeriodic (partialDeriv j u) := by
  intro x m
  rw [Beltrami.partialDeriv, Beltrami.partialDeriv,
    ← fderiv_comp_add_right (fun i => (m i : ℝ)), funext fun y => hu y m]

/-- The coefficients of a coordinate derivative. -/
theorem coeff_partialDeriv {u : (Fin d → ℝ) → ℂ} (hu : IsPeriodic u) (hs : ContDiff ℝ ∞ u)
    (j : Fin d) (n : Fin d → ℤ) :
    coeff (partialDeriv j u) n = 2 * π * Complex.I * (n j : ℂ) * coeff u n := by
  set e : Fin d → ℝ := Pi.single j 1 with he
  have hW := contDiff_partialDeriv j hs
  have hWp := hu.partialDeriv j
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_descend hWp hW.continuous)).isBounded.exists_norm_le
  set F : ℝ → UnitAddTorus (Fin d) → ℂ :=
    fun t q => UnitAddTorus.mFourier (-n) q * descend u (q + proj (t • e)) with hF
  set F' : ℝ → UnitAddTorus (Fin d) → ℂ :=
    fun t q => UnitAddTorus.mFourier (-n) q * descend (partialDeriv j u) (q + proj (t • e)) with hF'
  have hcF : ∀ t, Continuous (F t) := fun t => (ContinuousMap.continuous _).mul
    ((continuous_descend hu hs.continuous).comp (continuous_id.add continuous_const))
  have hcF' : ∀ t, Continuous (F' t) := fun t => (ContinuousMap.continuous _).mul
    ((continuous_descend hWp hW.continuous).comp (continuous_id.add continuous_const))
  have hint : ∀ {f : UnitAddTorus (Fin d) → ℂ}, Continuous f → Integrable f := fun {f} hf => by
    obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun q => hC _ ⟨q, rfl⟩)
  have hproj_add : ∀ a b : Fin d → ℝ, proj (a + b) = proj a + proj b := fun a b => by
    funext i; simp [proj]
  have hderiv : HasDerivAt (fun t => ∫ q, F t q) (∫ q, F' 0 q) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') (bound := fun _ => M)
      Filter.univ_mem (Filter.Eventually.of_forall fun t => (hcF t).aestronglyMeasurable)
      (hint (hcF 0)) (hcF' 0).aestronglyMeasurable
      (ae_of_all _ fun q t _ => ?_) (integrable_const M) (ae_of_all _ fun q t _ => ?_)).2
    · rw [hF', norm_mul]
      refine (mul_le_mul_of_nonneg_right
        (((UnitAddTorus.mFourier (-n)).norm_coe_le_norm q).trans_eq UnitAddTorus.mFourier_norm)
        (norm_nonneg _)).trans ?_
      rw [one_mul]
      exact hM _ ⟨_, rfl⟩
    · obtain ⟨x, rfl⟩ := isOpenQuotientMap_proj.surjective q
      have hline : HasDerivAt (fun s : ℝ => x + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add x
      have h := ((hs.differentiable (by simp)) (x + t • e)).hasFDerivAt.comp_hasDerivAt t hline
      have h2 : (fun s : ℝ => descend u (proj x + proj (s • e))) = u ∘ fun s : ℝ => x + s • e := by
        funext s; rw [← hproj_add, descend_proj hu]; rfl
      simp only [hF, hF']
      refine HasDerivAt.const_mul _ ?_
      rw [h2, ← hproj_add, descend_proj hWp]
      exact h
  have hphase : ∀ t : ℝ, (∫ q, F t q) =
      Complex.exp (2 * π * Complex.I * (n j : ℂ) * t) * coeff u n := by
    intro t
    have hmul : ∀ q : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-n) q =
        Complex.exp (2 * π * Complex.I * (n j : ℂ) * t) *
          UnitAddTorus.mFourier (-n) (q + proj (t • e)) := by
      intro q
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_proj.surjective q
      rw [← hproj_add, mFourier_proj, mFourier_proj, phase, phase, ← Complex.exp_add, map_add,
        map_smul, he, dot_single, smul_eq_mul, Pi.neg_apply]
      push_cast
      congr 1
      ring
    calc (∫ q, F t q)
        = ∫ q, Complex.exp (2 * π * Complex.I * (n j : ℂ) * t) *
            (UnitAddTorus.mFourier (-n) (q + proj (t • e)) * descend u (q + proj (t • e))) :=
          integral_congr_ae (ae_of_all _ fun q => by simp only [hF]; rw [hmul q]; ring)
      _ = Complex.exp (2 * π * Complex.I * (n j : ℂ) * t) *
            ∫ q, UnitAddTorus.mFourier (-n) (q + proj (t • e)) * descend u (q + proj (t • e)) :=
          integral_const_mul _ _
      _ = _ := by
          rw [integral_add_right_eq_self (fun q => UnitAddTorus.mFourier (-n) q * descend u q)]
          rfl
  have hexp : HasDerivAt
      (fun t : ℝ => Complex.exp (2 * π * Complex.I * (n j : ℂ) * t) * coeff u n)
      (2 * π * Complex.I * (n j : ℂ) * coeff u n) 0 := by
    have h := (((((hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul
      (2 * π * Complex.I * (n j : ℂ))).cexp)).comp_ofReal).mul_const (coeff u n)
    simpa using h
  have hval : coeff (partialDeriv j u) n = ∫ q, F' 0 q := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have h0 : proj ((0 : ℝ) • e) = 0 := by funext i; simp [proj]
    simp only [hF']
    rw [h0, add_zero]
    rfl
  rw [hval]
  exact hderiv.unique ((funext hphase : (fun t => ∫ q, F t q) = _) ▸ hexp)

/-- The iterated coordinate derivative is the iterated derivative on the coordinate vector. -/
theorem iterate_partialDeriv_eq {u : (Fin d → ℝ) → ℂ} (hs : ContDiff ℝ ∞ u) (j : Fin d) (i : ℕ)
    (x : Fin d → ℝ) :
    (partialDeriv j)^[i] u x = iteratedFDeriv ℝ i u x fun _ => Pi.single j 1 := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', partialDeriv, funext ih, iteratedFDeriv_succ_apply_left,
      fderiv_continuousMultilinear_apply_const_apply
        ((hs.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top i)) x)]
    rfl

/-- Bounds on the derivatives of order at most `N` bound the coefficients with the weight
`(1 + ‖n‖)^N`. -/
theorem norm_coeff_mul_le {u : (Fin d → ℝ) → ℂ} (hu : IsPeriodic u) (hs : ContDiff ℝ ∞ u)
    {N : ℕ} {M : ℝ} (hM : ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i u x‖ ≤ M) (n : Fin d → ℤ) :
    (1 + ‖n‖) ^ N * ‖coeff u n‖ ≤ 2 ^ N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le N) 0)
  have hiter : ∀ (j : Fin d) (i : ℕ), IsPeriodic ((partialDeriv j)^[i] u) ∧
      ContDiff ℝ ∞ ((partialDeriv j)^[i] u) ∧
      coeff ((partialDeriv j)^[i] u) n = (2 * π * Complex.I * (n j : ℂ)) ^ i * coeff u n := by
    intro j i
    induction i with
    | zero => simp [hu, hs]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.partialDeriv j, contDiff_partialDeriv j ih.2.1, ?_⟩
      rw [coeff_partialDeriv ih.1 ih.2.1, ih.2.2, pow_succ']
      ring
  have h0 : ‖coeff u n‖ ≤ M := norm_coeff_le (fun x => by
    simpa using hM 0 (Nat.zero_le N) x) n
  have hj : ∀ j, ‖n j‖ ^ N * ‖coeff u n‖ ≤ M := by
    intro j
    have hb : ∀ x, ‖(partialDeriv j)^[N] u x‖ ≤ M := fun x => by
      rw [iterate_partialDeriv_eq hs j N x]
      refine ((iteratedFDeriv ℝ N u x).le_opNorm _).trans ?_
      simpa [Pi.norm_single] using hM N le_rfl x
    have h := norm_coeff_le hb n
    rw [(hiter j N).2.2, norm_mul, norm_pow] at h
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ N)
      (norm_nonneg _)) h
    rw [Int.norm_eq_abs]
    have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    calc |(n j : ℝ)| = 1 * |(n j : ℝ)| := (one_mul _).symm
      _ ≤ (2 * π) * |(n j : ℝ)| := mul_le_mul_of_nonneg_right hpi (abs_nonneg _)
      _ = ‖(2 * π * Complex.I * (n j : ℂ))‖ := by simp [abs_of_pos Real.pi_pos]
  rcases le_or_gt ‖n‖ 1 with h1 | h1
  · calc (1 + ‖n‖) ^ N * ‖coeff u n‖ ≤ 2 ^ N * M := by gcongr; linarith
      _ = _ := rfl
  · obtain ⟨j, hjn⟩ : ∃ j, ‖n‖ ≤ ‖n j‖ := by
      by_contra hcon
      push Not at hcon
      exact lt_irrefl _ ((pi_norm_lt_iff (lt_trans one_pos h1)).2 hcon)
    calc (1 + ‖n‖) ^ N * ‖coeff u n‖ ≤ (2 * ‖n j‖) ^ N * ‖coeff u n‖ := by
          gcongr; linarith
      _ = 2 ^ N * (‖n j‖ ^ N * ‖coeff u n‖) := by ring
      _ ≤ 2 ^ N * M := by gcongr; exact hj j

/-- The family `(1 + ‖n‖)^{-2 d}` is summable over `ℤ^d`. -/
theorem summable_inv_one_add_norm_pow :
    Summable fun n : Fin d → ℤ => ((1 + ‖n‖) ^ (2 * d))⁻¹ := by
  have hone : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => 1 / (k : ℝ) ^ 2)
      (Real.summable_one_div_int_pow.2 one_lt_two) ?_
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
    rw [Real.norm_of_nonneg (by positivity), one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [← sq_abs (k : ℝ)]
    gcongr
    linarith
  have hprod : ∀ e : ℕ, Summable fun n : Fin e → ℤ => ∏ j, ((1 + |(n j : ℝ)|) ^ 2)⁻¹ := by
    intro e
    induction e with
    | zero => exact Summable.of_finite
    | succ e ih =>
      refine (Fin.consEquiv fun _ => ℤ).summable_iff.1 ?_
      refine (hone.mul_of_nonneg ih (fun _ => by positivity) fun _ => by positivity).congr ?_
      rintro ⟨a, b⟩
      simp [Fin.prod_univ_succ, mul_comm]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hprod d)
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (by positivity) ?_
  calc (∏ j, (1 + |(n j : ℝ)|) ^ 2) ≤ ∏ _j : Fin d, (1 + ‖n‖) ^ 2 := by
        gcongr with j
        rw [← Int.norm_eq_abs]
        exact norm_le_pi_norm n j
    _ = (1 + ‖n‖) ^ (2 * d) := by simp [← pow_mul]

/-- A periodic smooth function has bounded iterated derivatives. -/
theorem exists_bound_iteratedFDeriv {u : (Fin d → ℝ) → ℂ} (hu : IsPeriodic u)
    (hs : ContDiff ℝ ∞ u) (N : ℕ) : ∃ M, ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i u x‖ ≤ M := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hb : ∀ i : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i u x‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (hs.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
    refine ⟨M, fun x => ?_⟩
    set y : Fin d → ℝ := fun j => Int.fract (x j)
    have hxy : (y + fun j => ((⌊x j⌋ : ℤ) : ℝ)) = x := funext fun j => Int.fract_add_floor (x j)
    have hper : (fun z => u (z + fun j => ((⌊x j⌋ : ℤ) : ℝ))) = u := funext fun z => hu z _
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := u) i
      (fun j => ((⌊x j⌋ : ℤ) : ℝ)) y
    rw [hper, hxy] at h
    rw [← h]
    exact hM y fun j _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  choose B hB using hb
  refine ⟨∑ i ∈ Finset.range (N + 1), B i, fun i hi x => (hB i x).trans ?_⟩
  exact Finset.single_le_sum (fun k _ => (norm_nonneg _).trans (hB k 0))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- The coefficients of a smooth periodic function decrease rapidly. -/
theorem rapidDecay_coeff {u : (Fin d → ℝ) → ℂ} (hu : IsPeriodic u) (hs : ContDiff ℝ ∞ u) :
    RapidDecay (coeff u) := by
  intro k
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv hu hs (k + 2 * d)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_inv_one_add_norm_pow.mul_left (2 ^ (k + 2 * d) * M))
  have h := norm_coeff_mul_le hu hs hM n
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + ‖n‖) ^ k * ‖coeff u n‖ * (1 + ‖n‖) ^ (2 * d)
      = (1 + ‖n‖) ^ (k + 2 * d) * ‖coeff u n‖ := by rw [pow_add]; ring
    _ ≤ _ := h

/-- **A smooth periodic function is the sum of its Fourier series.** -/
theorem series_coeff {u : (Fin d → ℝ) → ℂ} (hu : IsPeriodic u) (hs : ContDiff ℝ ∞ u)
    (x : Fin d → ℝ) : series (coeff u) x = u x := by
  let f : C(UnitAddTorus (Fin d), ℂ) := ⟨descend u, continuous_descend hu hs.continuous⟩
  have hsum : Summable (UnitAddTorus.mFourierCoeff f) :=
    (rapidDecay_coeff hu hs).summable_norm.of_norm
  have h := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum (proj x)).tsum_eq
  simp only [mFourier_proj, smul_eq_mul] at h
  rw [show (f : UnitAddTorus (Fin d) → ℂ) (proj x) = u x from descend_proj hu x] at h
  exact h

end FloerAnalysis.Beltrami
