/-
The real Fourier series of smooth functions supported in the unit cube.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Periodization
import Canon.Lemmas.Analysis.EllipticTorus.PeriodicSeries
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Waves

A real smooth function supported in the open unit cube is there the sum of its real Fourier series.
Its integrals against products of waves in groups of variables decay rapidly.

## Main definitions

* `KernelTheorem.wave l`: the cosine or the sine of `2 π k · x`.

## Main results

* `KernelTheorem.hasSum_wave`: the real Fourier series.
* `KernelTheorem.exists_abs_integral_wave_le`, `KernelTheorem.exists_abs_integral_prod_wave_le`:
  rapid decay of the coefficients.
* `KernelTheorem.integral_prod_curry`: the integral of a product over groups of variables.
-/

open MeasureTheory Set Filter EllipticTorus
open scoped Topology ContDiff

noncomputable section

namespace KernelTheorem

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The **wave** `cos (2 π k · x)` or `sin (2 π k · x)`. -/
def wave (l : (ι → ℤ) × Bool) (x : ι → ℝ) : ℝ :=
  bif l.2 then (character l.1 x).re else (character l.1 x).im

/-- Waves are smooth. -/
theorem contDiff_wave (l : (ι → ℤ) × Bool) {r : WithTop ℕ∞} : ContDiff ℝ r (wave l) := by
  rcases l with ⟨k, _ | _⟩
  · exact Complex.imCLM.contDiff.comp (contDiff_character k)
  · exact Complex.reCLM.contDiff.comp (contDiff_character k)

/-- Waves are at most one. -/
theorem abs_wave_le (l : (ι → ℤ) × Bool) (x : ι → ℝ) : |wave l x| ≤ 1 := by
  rcases l with ⟨k, _ | _⟩
  · exact (Complex.abs_im_le_norm _).trans_eq (norm_character k x)
  · exact (Complex.abs_re_le_norm _).trans_eq (norm_character k x)

/-- The character of the opposite index is the conjugate. -/
theorem character_neg (k : ι → ℤ) (x : ι → ℝ) :
    character (-k) x = (starRingEnd ℂ) (character k x) := by
  have h := character_add k (-k) x
  rw [add_neg_cancel, character_zero] at h
  have h1 : character k x * (starRingEnd ℂ) (character k x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_character]
    simp
  exact mul_left_cancel₀ (fun h0 => by simp [h0] at h) (h.symm.trans h1.symm)

omit [Fintype ι] in
/-- A function supported in the open cube has compact support. -/
theorem hasCompactSupport_of_openCube {E : Type*} [Zero E] {f : (ι → ℝ) → E}
    (hf : tsupport f ⊆ openCube ι) : HasCompactSupport f :=
  (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport f)
    (hf.trans fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩)

/-- A continuous function supported in the open cube times a character is integrable. -/
theorem integrable_character_smul_of_openCube {g : (ι → ℝ) → ℂ} (hg : tsupport g ⊆ openCube ι)
    (hc : Continuous g) (k : ι → ℤ) : Integrable fun y => character k y • g y :=
  ((contDiff_character k (k := 0)).continuous.smul hc).integrable_of_hasCompactSupport
    (hasCompactSupport_of_openCube hg).smul_left

variable {f : (ι → ℝ) → ℝ}

/-- **The real Fourier series** of a smooth function supported in the open unit cube. -/
theorem hasSum_wave (hf : tsupport f ⊆ openCube ι) (hd : ContDiff ℝ ∞ f) {x : ι → ℝ}
    (hx : x ∈ openCube ι) :
    HasSum (fun l : (ι → ℤ) × Bool => (∫ y, f y * wave l y) * wave l x) (f x) := by
  let g : (ι → ℝ) → ℂ := fun y => (f y : ℂ)
  have hgt : tsupport g ⊆ openCube ι := by
    refine (closure_mono fun y hy => ?_).trans hf
    exact fun h => hy (by simp [g, h])
  have hgd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hd
  have hgp : ContDiff ℝ ∞ (periodize g) := contDiff_periodize hgt hgd
  have hs := summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0 (isPeriodic_periodize g) hgp)
  have hint : ∀ k : ι → ℤ, Integrable fun y => character (-k) y • g y := fun k =>
    integrable_character_smul_of_openCube hgt hgd.continuous (-k)
  -- the integrals against waves are the parts of the coefficients
  have hre : ∀ k : ι → ℤ, ∫ y, f y * wave (k, true) y = (coeff (periodize g) k).re := fun k => by
    rw [coeff_periodize_eq_integral hgt, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hint k)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [wave, g, character_neg, mul_comm]
  have him : ∀ k : ι → ℤ, ∫ y, f y * wave (k, false) y = -(coeff (periodize g) k).im := fun k => by
    rw [coeff_periodize_eq_integral hgt, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (hint k), ← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [wave, g, character_neg, mul_comm]
  have hsum : ∀ b : Bool, Summable fun k : ι → ℤ => (∫ y, f y * wave (k, b) y) * wave (k, b) x := by
    intro b
    refine Summable.of_norm_bounded hs fun k => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (abs_wave_le _ _)).trans ?_
    rcases b with _ | _
    · rw [him, norm_neg]
      exact Complex.abs_im_le_norm _
    · rw [hre]
      exact Complex.abs_re_le_norm _
  have hval : ∑' k, (∫ y, f y * wave (k, true) y) * wave (k, true) x +
      ∑' k, (∫ y, f y * wave (k, false) y) * wave (k, false) x = f x := by
    have h1 := tsum_character_smul_coeff (isPeriodic_periodize g) hgp.continuous hs x
    have h2 : Summable fun k => character k x • coeff (periodize g) k :=
      Summable.of_norm (hs.congr fun k => by simp)
    rw [periodize_of_mem_openCube g hx] at h1
    rw [← (hsum true).tsum_add (hsum false), ← Complex.ofReal_re (f x),
      show ((f x : ℝ) : ℂ) = g x from rfl, ← h1, Complex.re_tsum h2]
    refine tsum_congr fun k => ?_
    rw [hre, him]
    simp only [wave, cond_true, cond_false, smul_eq_mul, Complex.mul_re]
    ring
  rw [← hval]
  have hb : ∀ b : Bool, HasSum (fun l : (ι → ℤ) × Bool =>
      if l.2 = b then (∫ y, f y * wave l y) * wave l x else 0)
        (∑' k, (∫ y, f y * wave (k, b) y) * wave (k, b) x) := fun b => by
    refine (Function.Injective.hasSum_iff (g := fun k : ι → ℤ => (k, b))
      (fun k k' h => congrArg Prod.fst h) fun l hl => if_neg fun h => hl ⟨l.1, by rw [← h]⟩).1 ?_
    simpa [Function.comp_def] using (hsum b).hasSum
  refine ((hb true).add (hb false)).congr_fun fun l => ?_
  rcases l with ⟨k, _ | _⟩ <;> simp

omit [Fintype ι] in
/-- The index with the sign of a truth value. -/
private def turn (b : Bool) (k : ι → ℤ) : ι → ℤ := bif b then k else -k

/-- A wave is a combination of two characters. -/
private theorem exists_wave_eq (b : Bool) : ∃ a : Bool → ℂ, (∀ s, ‖a s‖ ≤ 1) ∧
    ∀ (k : ι → ℤ) (x : ι → ℝ), (wave (k, b) x : ℂ) = ∑ s, a s * character (turn s k) x := by
  rcases b with _ | _
  · refine ⟨fun s => bif s then -Complex.I / 2 else Complex.I / 2, fun s => ?_, fun k x => ?_⟩
    · rcases s with _ | _ <;> norm_num
    · rw [Fintype.sum_bool]
      simp only [wave, turn, cond_true, cond_false, character_neg]
      apply Complex.ext <;> simp <;> ring
  · refine ⟨fun _ => 1 / 2, fun s => by norm_num, fun k x => ?_⟩
    rw [Fintype.sum_bool]
    simp only [wave, turn, cond_true, cond_false, character_neg]
    apply Complex.ext
    · simp
      ring
    · simp

/-- A product of characters in groups of variables is a character. -/
theorem prod_character (k : κ → ι → ℤ) (z : κ × ι → ℝ) :
    ∏ i, character (k i) (fun j => z (i, j)) = character (fun p : κ × ι => k p.1 p.2) z := by
  simp only [character, ← Complex.exp_sum, ← Finset.mul_sum, Fintype.sum_prod_type]

/-- **Rapid decay** of the integrals against products of waves in groups of variables. -/
theorem exists_abs_integral_prod_wave_le {h : (κ × ι → ℝ) → ℝ} (hh : tsupport h ⊆ openCube (κ × ι))
    (hd : ContDiff ℝ ∞ h) (r : ℕ) : ∃ B, ∀ l : κ → (ι → ℤ) × Bool,
      |∫ z, h z * ∏ i, wave (l i) fun j => z (i, j)| ≤ B * ∏ i, (weight (l i).1 ^ r)⁻¹ := by
  classical
  let g : (κ × ι → ℝ) → ℂ := fun y => (h y : ℂ)
  have hgt : tsupport g ⊆ openCube (κ × ι) :=
    (closure_mono fun y (hy : g y ≠ 0) (h0 : h y = 0) => hy (by simp [g, h0])).trans hh
  have hgd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hd
  have hgp : ContDiff ℝ ∞ (periodize g) := contDiff_periodize hgt hgd
  obtain ⟨C, hC⟩ := exists_weight_pow_mul_norm_coeff_le (r * Fintype.card κ)
    (isPeriodic_periodize g) hgp
  choose a ha hwave using exists_wave_eq (ι := ι)
  refine ⟨2 ^ Fintype.card κ * C, fun l => ?_⟩
  let K : (κ → Bool) → κ × ι → ℤ := fun p q => turn (p q.1) (l q.1).1 q.2
  have hW : ∀ p, weight (-K p) = 1 + ∑ i, ∑ j, |((l i).1 j : ℝ)| := fun p => by
    rw [weight, Fintype.sum_prod_type]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    show |((-turn (p i) (l i).1 j : ℤ) : ℝ)| = _
    cases p i <;> simp [turn]
  have hint : ∀ p, Integrable fun z => (∏ i, a (l i).2 (p i)) • (character (- -K p) z • g z) :=
    fun p => (integrable_character_smul_of_openCube hgt hgd.continuous (- -K p)).smul
      (∏ i, a (l i).2 (p i))
  have hI : ((∫ z, h z * ∏ i, wave (l i) fun j => z (i, j) : ℝ) : ℂ) =
      ∑ p : κ → Bool, (∏ i, a (l i).2 (p i)) • coeff (periodize g) (-K p) := by
    rw [← integral_complex_ofReal]
    simp only [coeff_periodize_eq_integral hgt, ← integral_smul]
    rw [← integral_finsetSum _ fun p _ => hint p]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_prod]
    rw [Finset.prod_congr rfl fun i _ => hwave (l i).2 (l i).1 _, Finset.prod_univ_sum,
      Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, prod_character, neg_neg, smul_eq_mul, smul_eq_mul]
    ring
  have hp : ∀ i, 0 < weight (l i).1 := fun i => weight_pos _
  have hle : ∏ i, weight (l i).1 ^ r ≤
      (1 + ∑ i, ∑ j, |((l i).1 j : ℝ)|) ^ (r * Fintype.card κ) := by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun i _ => (pow_pos (hp i) r).le) fun i _ =>
      pow_le_pow_left₀ (hp i).le (add_le_add le_rfl ?_) r
    exact Finset.single_le_sum (f := fun i => ∑ j, |((l i).1 j : ℝ)|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hC0 : 0 ≤ C := (mul_nonneg (pow_nonneg (weight_pos _).le _) (norm_nonneg _)).trans (hC 0)
  have hterm : ∀ p, ‖(∏ i, a (l i).2 (p i)) • coeff (periodize g) (-K p)‖ ≤
      C * ∏ i, (weight (l i).1 ^ r)⁻¹ := fun p => by
    rw [norm_smul, norm_prod]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one (fun i _ => norm_nonneg _)
      fun i _ => ha _ _)).trans ?_
    have h1 := hC (-K p)
    rw [hW, ← le_div_iff₀' (pow_pos (by positivity) _)] at h1
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    exact h1.trans (div_le_div_of_nonneg_left hC0 (Finset.prod_pos fun i _ => pow_pos (hp i) r) hle)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hI]
  refine (norm_sum_le_of_le _ fun p _ => hterm p).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

/-- **The integral of a product** of functions of groups of variables. -/
theorem integral_prod_curry (f : κ → (ι → ℝ) → ℝ) :
    ∫ z : κ × ι → ℝ, ∏ i, f i (fun j => z (i, j)) = ∏ i, ∫ y, f i y := by
  have hm : MeasurePreserving (MeasurableEquiv.curry κ ι ℝ).symm
      (volume : Measure (κ → ι → ℝ)) volume := by
    refine ⟨(MeasurableEquiv.curry κ ι ℝ).symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    have hpre : (MeasurableEquiv.curry κ ι ℝ).symm ⁻¹' univ.pi s =
        univ.pi fun i => univ.pi fun j => s (i, j) := by
      ext z
      exact ⟨fun h i _ j _ => h (i, j) (mem_univ _),
        fun h q _ => h q.1 (mem_univ _) q.2 (mem_univ _)⟩
    rw [(MeasurableEquiv.curry κ ι ℝ).symm.map_apply, hpre, volume_pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => volume_pi_pi _
  rw [← hm.integral_comp', ← integral_fintype_prod_volume_eq_prod]
  rfl

/-- Rapid decay of the integrals against waves. -/
theorem exists_abs_integral_wave_le {h : (ι → ℝ) → ℝ} (hh : tsupport h ⊆ openCube ι)
    (hd : ContDiff ℝ ∞ h) (r : ℕ) : ∃ B, ∀ l : (ι → ℤ) × Bool,
      |∫ y, h y * wave l y| ≤ B * (weight l.1 ^ r)⁻¹ := by
  let L : (Unit × ι → ℝ) →L[ℝ] ι → ℝ :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ((), j)
  have hs : tsupport (fun z => h (L z)) ⊆ openCube (Unit × ι) := fun z hz p _ =>
    hh (tsupport_comp_subset_preimage h L.continuous hz) p.2 (mem_univ _)
  obtain ⟨B, hB⟩ := exists_abs_integral_prod_wave_le (κ := Unit) hs (hd.comp L.contDiff) r
  refine ⟨B, fun l => ?_⟩
  have h1 := hB fun _ => l
  have h2 := integral_prod_curry (κ := Unit) fun _ y => h y * wave l y
  simp only [Finset.univ_unique, Finset.prod_singleton] at h1 h2
  rw [← h2]
  exact h1

end KernelTheorem
