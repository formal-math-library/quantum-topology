/-
The turn of an upright box.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Strands
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Upright

/-!
# The turn of an upright box

An upright box is turned so that all its marked points come to lie on its upper side, and the
strings at its lower edge are led up on its right.

## Main results

* `Checks.BoxTangle.exists_isUnwinding`: every standard box is turned in this way.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy RibbonGraphB
open ShortProofs.TuraevViroExtended
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

open Unwind

variable {m : ℕ} {δ : ℝ}

/-- The rays of the cross in polar coordinates, turned by a right angle. -/
theorem mem_cross_iff_polar {w : ℂ} :
    w ∈ cross m ↔ w = 0 ∨
      ∃ (j : Fin (2 * m)) (u : ℝ), Complex.I * w = polar ⟨spokeAngle m j, u⟩ := by
  refine or_congr_right ?_
  rw [spokes, mem_iUnion]
  refine exists_congr fun j => ⟨?_, ?_⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨Real.log (t * ‖standardBoxMark m j - centre m‖), ?_⟩
    rw [polar_spokeAngle j ht, add_left_cancel h]
    ring
  · rintro ⟨u, hu⟩
    have hj : 0 < ‖standardBoxMark m j - centre m‖ :=
      one_half_pos.trans_le (half_le_norm_mark j)
    have ht : 0 < Real.exp u / ‖standardBoxMark m j - centre m‖ := by positivity
    refine ⟨_, ht, ?_⟩
    have h1 := polar_spokeAngle j ht
    rw [div_mul_cancel₀ _ hj.ne', Real.log_exp, ← hu, mul_comm _ Complex.I, mul_assoc,
      mul_right_inj' Complex.I_ne_zero] at h1
    rw [h1]

/-- The angle of a twist as a function of the square of the distance. -/
theorem exists_twistAngle_mul_sq {Ψ ε : ℝ} (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (l : ℝ) (hδ : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ q, 0 < q → f q = twistAngle Ψ ε l (δ * (Real.log q / 2)) := by
  obtain ⟨f, hf, hfq⟩ := exists_twistAngle_sq (div_pos hε hδ) (div_nonneg hΨ hδ.le) (l / δ)
  refine ⟨fun q => δ * f q, contDiff_const.mul hf, fun q hq => ?_⟩
  have h1 : ∀ a : ℝ, a / δ / (ε / δ) = a / ε := fun a => div_div_div_cancel_right₀ hδ.ne' a ε
  simp only [hfq q hq, twistAngle]
  rw [show l / δ - Real.log q / 2 = (l - δ * (Real.log q / 2)) / δ by field_simp, ← sub_div, h1, h1]
  field_simp

/-- The point with polar coordinates `w`, turned back by a right angle. -/
theorem neg_I_mul_polar (a u : ℝ) :
    -Complex.I * polar ⟨a, u⟩ = Complex.exp (u + (-a : ℝ) * Complex.I) := by
  rw [polar, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  congr 1
  apply Complex.ext <;> simp

/-- The polar coordinates of a point with given angle. -/
theorem exp_quarter (a u : ℝ) :
    Complex.exp (u + (-a + Real.pi / 2 : ℝ) * Complex.I) = polar ⟨a, u⟩ := by
  have h : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by simp [Complex.exp_mul_I]
  rw [Complex.ofReal_add, add_mul, ← add_assoc, Complex.exp_add, ← neg_I_mul_polar, h,
    mul_right_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- **A single box is turned.** -/
theorem exists_isUnwinding (m : ℕ) : ∃ s J φ ρ M, IsTurn m s J ∧ IsUnwinding m s J φ ρ M := by
  obtain ⟨δ, hδ⟩ := exists_isSlow m
  have hδ0 := hδ.pos
  have hb := bend_pos m
  have hb' := bend_le m
  have hpi := Real.pi_pos
  have hpi' := Real.pi_le_four
  obtain ⟨r, f, hr0, hrπ, hF, hf⟩ := exists_slide (strictMono_spokeAngle m)
    (β := fun j : Fin (2 * m) => Real.pi / 2 - markAngle (2 * m) j)
    (fun i j hij => by
      have := markAngle_lt (n := 2 * m) (Fin.lt_def.1 hij)
      simp only
      linarith) (fun j => abs_spokeAngle_lt m j)
    (fun j => abs_lt_of_mem_coneAngles (Finset.mem_image_of_mem _ (Finset.mem_range.2 j.2)))
  obtain ⟨s, hsm⟩ : ∃ s : ℝ, s = 1 / (m + 2) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsm]; positivity
  have hs1 : s ≤ 1 := by
    rw [hsm, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set l := Real.log (s / 4) with hl
  obtain ⟨P, hP, hPn, -, hPF⟩ := ((isSlide_re r).mix hF (contDiff_smoothStep (l - 1) l)
    (smoothStep_nonneg _ _) (smoothStep_le_one _ _)).exists_polar hr0.le hrπ fun w hw =>
      mix_of_eq_zero (smoothStep_of_le (sub_one_lt l) hw)
  obtain ⟨J, hJ, hJP⟩ := exists_isTurn m hrπ hF hf hsm hP hPn fun w hw hl => by
    rw [hPF w hw, mix_of_eq_one (smoothStep_of_ge (sub_one_lt _) hl)]
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ = Real.exp (-5 / δ) :=
    ⟨Real.exp (-5 / δ) / 2, by positivity, by ring⟩
  have hρ5 : δ * Real.log ρ ≤ -5 := by
    have h1 : Real.log ρ ≤ -5 / δ := by
      rw [Real.log_le_iff_le_exp hρ]
      linarith
    rwa [le_div_iff₀' hδ0] at h1
  set χ : ℝ → ℝ := fun u =>
    smoothStep (l - 1) l (u - Real.log ρ) * (1 - smoothStep (-1) 0 (δ * u)) with hχdef
  have hχ : ContDiff ℝ ∞ χ := ((contDiff_smoothStep _ _).comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub ((contDiff_smoothStep _ _).comp (contDiff_const.mul contDiff_id)))
  have hχ0 : ∀ u, 0 ≤ χ u := fun u =>
    mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
  have hχ1 : ∀ u, χ u ≤ 1 := fun u => mul_le_one₀ (smoothStep_le_one _ _ _)
    (sub_nonneg.2 (smoothStep_le_one _ _ _)) (sub_le_self _ (smoothStep_nonneg _ _ _))
  obtain ⟨Q, hQ, hQn, -, hQF⟩ := ((isSlide_re r).mix hF hχ hχ0 hχ1).exists_polar
    (l := Real.log ρ + (l - 1)) hr0.le hrπ fun w hw => mix_of_eq_zero (by
      simp only [hχdef]
      rw [smoothStep_of_le (sub_one_lt l) (by linarith), zero_mul])
  obtain ⟨g, hg, hgq⟩ := exists_twistAngle_mul_sq hb (by positivity : 0 ≤ Real.pi / 2) (-2) hδ0
  obtain ⟨T, hT, hTz⟩ := exists_isOrientedDiffeo_planeTwist 0 hg
  obtain ⟨R, hR, hRz⟩ := exists_isOrientedDiffeo_planeTwist 0
    (contDiff_const (c := Real.pi / 2) : ContDiff ℝ ∞ fun _ : ℝ => Real.pi / 2)
  have hRI : ∀ z, R z = Complex.I * z := fun z => by
    rw [hRz, planeTwist]
    simp [Complex.exp_mul_I]
  have hRs : ∀ z, R.symm z = -Complex.I * z := fun z => by
    rw [R.symm_apply_eq, hRI, ← mul_assoc]
    simp
  have hTe : ∀ u b : ℝ, T (Complex.exp (u + b * Complex.I)) =
      Complex.exp (u + (twistAngle (Real.pi / 2) (bend m) (-2) (δ * u) + b : ℝ) * Complex.I) :=
    fun u b => by
      have h1 : ‖Complex.exp (u + b * Complex.I) - 0‖ ^ 2 = Real.exp (2 * u) := by
        rw [sub_zero, Complex.norm_exp, ← Real.exp_nat_mul]
        simp
      rw [hTz, planeTwist, h1, hgq _ (Real.exp_pos _), Real.log_exp,
        zero_add, sub_zero, ← Complex.exp_add, mul_div_cancel_left₀ u two_ne_zero]
      congr 1
      push_cast
      ring
  set φ : ℂ ≃ₜ ℂ := R.trans (Q.trans (R.symm.trans T))
  have hφz : ∀ w, φ w = T (-Complex.I * Q (Complex.I * w)) := fun w => by
    rw [← hRI, ← hRs]
    rfl
  have hφ : ∀ (w : ℂ) (a u : ℝ), a ∈ Ico (-Real.pi) Real.pi → Complex.I * w = polar ⟨a, u⟩ →
      φ w = Complex.exp (u + (twistAngle (Real.pi / 2) (bend m) (-2) (δ * u) +
        -mix χ (fun z => z.re) (fun z => f z.re) ⟨a, u⟩ : ℝ) * Complex.I) := fun w a u ha hw => by
    rw [hφz, hw, hQF ⟨a, u⟩ ha, neg_I_mul_polar, hTe]
  have hφn : ∀ w, ‖φ w‖ = ‖w‖ := fun w => by
    have h1 : ∀ z, ‖T z‖ = ‖z‖ := fun z => by
      rw [hTz, ← sub_zero (planeTwist 0 g z), norm_planeTwist_sub, sub_zero]
    rw [hφz, h1, norm_mul, hQn, norm_mul]
    simp
  have hφ0 : ∀ {w}, φ w = 0 → w = 0 := fun h => norm_eq_zero.1 (by rw [← hφn, h, norm_zero])
  -- polar coordinates
  have hpol : ∀ w : ℂ, w ≠ 0 → ∃ a ∈ Ico (-Real.pi) Real.pi,
      Complex.I * w = polar ⟨a, Real.log ‖w‖⟩ := fun w hw => by
    refine ⟨_, angleLog_re_mem (Complex.I * w), ?_⟩
    have h1 : Real.log ‖w‖ = (angleLog (Complex.I * w)).im := by
      rw [angleLog_im, norm_mul, Complex.norm_I, one_mul]
    rw [h1]
    exact (polar_angleLog (mul_ne_zero Complex.I_ne_zero hw)).symm
  have heq : ∀ w, 1 ≤ ‖w‖ → φ w = w := fun w hw => by
    obtain ⟨a, ha, hwa⟩ := hpol w (norm_pos_iff.1 (one_pos.trans_le hw))
    have h1 : 0 ≤ δ * Real.log ‖w‖ := mul_nonneg hδ0.le (Real.log_nonneg hw)
    rw [hφ w a _ ha hwa, twistAngle_of_ge hb (by positivity) (by linarith), zero_add,
      mix_of_eq_zero (by
        simp only [hχdef]
        rw [smoothStep_of_ge (by norm_num) h1, sub_self, mul_zero]), ← neg_I_mul_polar, ← hwa,
      ← mul_assoc]
    simp
  -- the strings
  have hstr : ∀ (j : Fin (2 * m)) (w : ℂ) (u : ℝ), Real.log ρ + l ≤ u →
      Complex.I * w = polar ⟨spokeAngle m j, u⟩ → φ w = strand m δ j u := fun j w u hu hw => by
    have h1 := abs_lt.1 (abs_spokeAngle_lt m j)
    rw [hφ w _ u ⟨h1.1.le, h1.2⟩ hw, strand, spiral, zero_add, stringAngle, slideAngle, mix]
    simp only [hχdef, hf]
    rw [smoothStep_of_ge (sub_one_lt l) (by linarith)]
    congr 4
    ring
  have hinner : ∀ z, ‖J z‖ ≤ 1 → φ (ρ * s * (z - centre m)) = ρ * J z := fun z hz => by
    rw [hJP] at hz ⊢
    rcases eq_or_ne z (centre m) with rfl | hne
    · rw [sub_self, mul_zero, mul_zero, norm_eq_zero.1 ((hPn 0).trans norm_zero), mul_zero]
      exact norm_eq_zero.1 ((hφn 0).trans norm_zero)
    have hy : s * Complex.I * (z - centre m) ≠ 0 := mul_ne_zero (mul_ne_zero
      (by exact_mod_cast hs.ne') Complex.I_ne_zero) (sub_ne_zero.2 hne)
    obtain ⟨w, hw, hw', hyw⟩ : ∃ w : ℂ, w.re ∈ Ico (-Real.pi) Real.pi ∧ w.im ≤ 0 ∧
        polar w = s * Complex.I * (z - centre m) := by
      refine ⟨_, angleLog_re_mem _, ?_, polar_angleLog hy⟩
      rw [angleLog_im]
      exact Real.log_nonpos (norm_nonneg _) (by rwa [hPn] at hz)
    have h1 : Complex.I * (ρ * s * (z - centre m)) = polar ⟨w.re, w.im + Real.log ρ⟩ := by
      rw [← mul_polar hρ, hyw]
      ring
    have h2 : δ * (w.im + Real.log ρ) ≤ -5 := by nlinarith
    rw [hφ _ _ _ hw h1, ← hyw, hPF w hw, mul_polar hρ, twistAngle_of_le hb (by positivity)
      (by linarith)]
    have h3 : mix χ (fun z => z.re) (fun z => f z.re) ⟨w.re, w.im + Real.log ρ⟩ =
        mix (smoothStep (l - 1) l) (fun z => z.re) (fun z => f z.re) w := by
      simp only [mix, hχdef, add_sub_cancel_right]
      rw [smoothStep_of_le (by norm_num) (by linarith : δ * (w.im + Real.log ρ) ≤ -1), sub_zero,
        mul_one]
    rw [h3, add_comm (Real.pi / 2), exp_quarter]
  have hlow : ∀ w : ℂ, ρ * s / 4 ≤ ‖w‖ → w ≠ 0 ∧ Real.log ρ + l ≤ Real.log ‖w‖ := fun w hw => by
    have h1 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
    refine ⟨norm_pos_iff.1 h1, ?_⟩
    rw [hl, ← Real.log_mul hρ.ne' (by positivity), ← mul_div_assoc]
    exact Real.log_le_log (by positivity) hw
  have hmem : ∀ w, ρ * s / 4 ≤ ‖w‖ → (w ∈ cross m ↔ φ w ∈ turned m δ) := fun w hw => by
    obtain ⟨hw0, hwl⟩ := hlow w hw
    rw [mem_cross_iff_polar]
    refine or_congr ⟨fun h => absurd h hw0, fun h => absurd (hφ0 h) hw0⟩
      (exists_congr fun j => exists_congr fun u => ⟨fun h => ?_, fun h => ?_⟩)
    · have h1 : Real.log ‖w‖ = u := by
        rw [← one_mul ‖w‖, ← Complex.norm_I, ← norm_mul, h, norm_polar, Real.log_exp]
      exact (hstr j w u (h1 ▸ hwl) h).symm
    · have h1 : Real.log ‖w‖ = u := by rw [← hφn, ← h, log_norm_strand]
      have h2 : Complex.I * (-Complex.I * polar ⟨spokeAngle m j, u⟩) =
          polar ⟨spokeAngle m j, u⟩ := by
        rw [← mul_assoc]
        simp
      rw [φ.injective (h.symm.trans (hstr j _ u (h1 ▸ hwl) h2).symm), h2]
  have hρ1 : 2 * ρ < 1 := by
    rw [hρ', Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hδ0
  refine ⟨s, J, φ, ρ, turned m δ, hJ, ⟨?_, hφn, heq, hρ, hρ1, hinner, hmem, isClosed_turned m δ,
    fun w hw => ?_, fun w hw => mem_turned_iff hδ0 (hρ' ▸ hw), fun w hw h =>
      re_nonneg_of_im_eq_zero hδ hw h, exists_events hδ⟩⟩
  · rw [isOrientedDiffeo_iff] at *
    exact hR.trans (hQ.trans (hR.symm.trans hT))
  · rw [hmem w (by nlinarith), heq w hw]

end Checks.BoxTangle
