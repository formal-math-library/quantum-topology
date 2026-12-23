import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Drawing
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleTube.VerticalShear

/-!
# The shear of the drawing is a diffeomorphism

On the support of its cutoff the rise is at most `9 R + ε / 4` and differs from the rise along
the core by at most `R / 36 + 81 R / 1000`, and the smooth transition has slope at most `2`.  So
the amount of the shear changes by less than `1` per unit of the vertical.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.exists_risingShear`: the diffeomorphism.
-/

open Set Real
open scoped ContDiff Manifold

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- A turn across a vertical keeps an interval of places which contains its disc. -/
theorem spiral_place_mem (σ : ℝ) {c l h : ℝ} (hl : l ≤ c - 3 / 5) (hh : c + 3 / 5 ≤ h)
    {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Icc l h) : (spiral c σ p).2.1 ∈ Icc l h := by
  rcases le_or_gt (9 / 25) ((p.2.1 - c) ^ 2 + p.1 ^ 2) with hd | hd
  · rwa [spiral_of_far σ hd]
  have hs := sq_planeSpin (σ * spiralTurn ((p.2.1 - c) ^ 2 + p.1 ^ 2)) (p.2.1 - c, p.1)
  simp only [spiral] at hs ⊢
  set w := planeSpin (σ * spiralTurn ((p.2.1 - c) ^ 2 + p.1 ^ 2)) (p.2.1 - c, p.1) with hw
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_le_of_sq_le_sq (b := (3 : ℝ) / 5) (a := w.1)
    (by nlinarith [sq_nonneg w.2]) (by norm_num))
  exact ⟨by linarith, by linarith⟩

/-- The place along the arc of a point over the support of the cutoff. -/
theorem sliceAngle_mem {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Icc (-(1 / 10)) (π + 1 / 10)) :
    sliceAngle p ∈ Icc (-(3 / 5)) (π + 3 / 5) := by
  have hπ := pi_pos
  have h := spiral_place_mem 1 (c := π) (l := -(3 / 5)) (h := π + 3 / 5) (by linarith) le_rfl
    (spiral_place_mem (-1) (c := 0) (p := (p.1, p.2.1, 0)) (by norm_num) (by linarith)
      ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  simp only [sliceAngle, spirals, Function.comp_apply]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

variable {ε R : ℝ}

/-- The rise along the arc is at most `81 R / 10`. -/
theorem abs_riseShift_le (hR : 0 < R) {u : ℝ} (hu : u ∈ Icc (-(3 / 5)) (π + 3 / 5)) :
    |riseShift R u| ≤ 81 / 10 * R := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_tanh_lt_one (2 * u))
  rw [riseShift, abs_le]
  constructor <;> nlinarith [hu.1, hu.2, pi_lt_d2]

/-- The upper side is less than the rise by at most `81 R / 1000`. -/
theorem archShift_mem (hR : 0 < R) (u : ℝ) :
    archShift R u ∈ Icc (riseShift R u - 81 / 1000 * R) (riseShift R u) := by
  set v := (π - u) ^ 2 with hv
  have h0 := smoothTransition.nonneg (20 * (9 / 50 - v))
  have h1 := smoothTransition.le_one (20 * (9 / 50 - v))
  have hv0 : 0 ≤ v := sq_nonneg _
  have hvw : v * smoothTransition (20 * (9 / 50 - v)) ≤ 9 / 50 := by
    rcases le_or_gt v (9 / 50) with h | h
    · exact (mul_le_of_le_one_right hv0 h1).trans h
    · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
      norm_num
  rw [archShift, ← hv]
  constructor <;> nlinarith [mul_nonneg hv0 h0]

/-- The two rises differ by at most `R / 36`. -/
theorem abs_peakShift_sub_le (hR : 0 < R) {u : ℝ} (hu : u ≤ π + 3 / 5) :
    |peakShift R u - riseShift R u| ≤ R / 36 := by
  rw [peakShift, sub_sub_cancel_left, abs_neg]
  set v := u - (π - 7 / 10) with hv
  rcases le_or_gt v 0 with h | h
  · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero, abs_zero]
    positivity
  · have h0 := smoothTransition.nonneg (v * (20 / 3))
    have h1 := smoothTransition.le_one (v * (20 / 3))
    have hvs : v * smoothTransition (v * (20 / 3)) ≤ 13 / 10 :=
      (mul_le_of_le_one_right h.le h1).trans (by linarith)
    rw [abs_of_nonneg (by positivity)]
    nlinarith

/-- The cutoff vanishes off the box about the arc. -/
theorem shearCutoff_eq_zero (hε : 0 < ε) {p : ℝ × ℝ × ℝ}
    (h : 1 ≤ |p.1| ∨ p.2.1 ∉ Ioo (-(1 / 10)) (π + 1 / 10) ∨ 20 * ε ≤ |p.2.2|) :
    shearCutoff ε p = 0 := by
  rcases h with h | h | h
  · simp [shearCutoff, smoothTransition.zero_of_nonpos (x := 2 * (1 - p.1 ^ 2))
      (by nlinarith [sq_abs p.1])]
  · rcases not_and_or.1 h with h | h <;> rw [not_lt] at h
    · rw [shearCutoff, smoothTransition.zero_of_nonpos (x := (p.2.1 + 1 / 10) * 20) (by linarith)]
      ring
    · rw [shearCutoff,
        smoothTransition.zero_of_nonpos (x := (π + 1 / 10 - p.2.1) * 20) (by linarith)]
      ring
  · simp [shearCutoff,
      smoothTransition.zero_of_nonpos (x := (400 * ε ^ 2 - p.2.2 ^ 2) / (384 * ε ^ 2))
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs p.2.2]) (by positivity))]

/-- No shear off the support of the cutoff. -/
theorem shearWeight_eq_zero (hε : 0 < ε) {p : ℝ × ℝ × ℝ}
    (h : 1 ≤ |p.1| ∨ p.2.1 ∉ Ioo (-(1 / 10)) (π + 1 / 10) ∨ 20 * ε ≤ |p.2.2|) :
    shearWeight ε R p = 0 := by
  simp [shearWeight, shearCutoff_eq_zero hε h]

/-- The slope of the cutoff along the vertical is at most `80 / (384 ε)`. -/
theorem abs_slope_cutoff_le (hε : 0 < ε) (z : ℝ) :
    |deriv smoothTransition ((400 * ε ^ 2 - z ^ 2) / (384 * ε ^ 2)) *
      (-(2 * z) / (384 * ε ^ 2))| ≤ 80 / (384 * ε) := by
  rcases le_or_gt ((400 * ε ^ 2 - z ^ 2) / (384 * ε ^ 2)) 0 with h | h
  · rw [deriv_smoothTransition_of_nonpos h, zero_mul, abs_zero]
    positivity
  · have hz : |z| ≤ 20 * ε := by
      rw [lt_div_iff₀ (by positivity), zero_mul] at h
      exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)
    rw [abs_mul, abs_div, abs_neg, abs_mul, abs_two,
      abs_of_pos (show 0 < 384 * ε ^ 2 by positivity),
      abs_of_nonneg (deriv_smoothTransition_nonneg _)]
    refine (mul_le_mul (deriv_smoothTransition_le_two _) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz zero_le_two) (by positivity)) (by positivity)
        zero_le_two).trans_eq ?_
    field_simp
    ring

/-- The amount of the shear changes by less than `1` per unit of the vertical. -/
theorem abs_fderiv_shearWeight_lt (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 32)
    (p : ℝ × ℝ × ℝ) : |fderiv ℝ (shearWeight ε R) p (0, 0, 1)| < 1 := by
  obtain ⟨η, x, z⟩ := p
  have hcurve : HasDerivAt (fun t => (η, x, t)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) z :=
    (hasDerivAt_const z η).prodMk ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))
  have hF : HasFDerivAt (shearWeight ε R) (fderiv ℝ (shearWeight ε R) (η, x, z)) (η, x, z) :=
    (contDiff_shearWeight.differentiable (by simp) (η, x, z)).hasFDerivAt
  have hl : HasDerivAt (fun t => shearWeight ε R (η, x, t))
      (fderiv ℝ (shearWeight ε R) (η, x, z) (0, 0, 1)) z :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t => (η, x, t)) z hF hcurve :)
  by_cases hbox : |η| < 1 ∧ x ∈ Ioo (-(1 / 10)) (π + 1 / 10)
  swap
  · rw [hl.unique ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun t => shearWeight_eq_zero hε (p := (η, x, t)) ?_)), abs_zero]
    · exact zero_lt_one
    · rcases not_and_or.1 hbox with h | h
      exacts [.inl (not_lt.1 h), .inr (.inl h)]
  have hu := sliceAngle_mem (p := (η, x, z)) ⟨hbox.2.1.le, hbox.2.2.le⟩
  set u := sliceAngle (η, x, z) with hudef
  set A := 1 - lowerWeight (η / ε) with hA
  set B := smoothTransition (2 * (1 - η ^ 2)) * (smoothTransition ((x + 1 / 10) * 20) *
    smoothTransition ((π + 1 / 10 - x) * 20)) with hB
  set r := archShift R u + ε / 4
  set d := peakShift R u - archShift R u
  set a := (400 * ε ^ 2 - z ^ 2) / (384 * ε ^ 2) with ha
  set b := (R / 2 - z) * (4 / R) with hb
  have hat : HasDerivAt (fun t => (400 * ε ^ 2 - t ^ 2) / (384 * ε ^ 2))
      (-(2 * z) / (384 * ε ^ 2)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub (400 * ε ^ 2)).div_const (384 * ε ^ 2)
  have hbt : HasDerivAt (fun t => (R / 2 - t) * (4 / R)) (-(4 / R)) z := by
    simpa using ((hasDerivAt_id z).const_sub (R / 2)).mul_const (4 / R)
  have hc := ((hasDerivAt_smoothTransition a).comp z hat)
  have hs := ((hasDerivAt_smoothTransition b).comp z hbt)
  have hmain := ((hc.mul_const B).const_mul A).mul ((hs.mul_const d).const_add r)
  have heq : (fun t => shearWeight ε R (η, x, t)) = fun t => A *
      ((smoothTransition ∘ fun t => (400 * ε ^ 2 - t ^ 2) / (384 * ε ^ 2)) t * B) *
      (r + (smoothTransition ∘ fun t => (R / 2 - t) * (4 / R)) t * d) := funext fun t => by
    have hut : sliceAngle (η, x, t) = u := rfl
    simp only [shearWeight, shearCutoff, shearSide, hut, hA, hB, Function.comp_apply, r, d]
    ring
  rw [heq] at hl
  rw [hl.unique hmain]
  -- the bounds
  have hst : ∀ y, |deriv smoothTransition y| ≤ 2 := fun y => by
    rw [abs_of_nonneg (deriv_smoothTransition_nonneg y)]
    exact deriv_smoothTransition_le_two y
  have hmem : ∀ y, |smoothTransition y| ≤ 1 := fun y =>
    abs_le.2 ⟨by linarith [smoothTransition.nonneg y], smoothTransition.le_one y⟩
  have hA1 : |A| ≤ 1 := abs_le.2
    ⟨by linarith [smoothTransition.le_one (-(16 * (η / ε)) - 1), show
        lowerWeight (η / ε) = smoothTransition (-(16 * (η / ε)) - 1) from rfl],
      by linarith [smoothTransition.nonneg (-(16 * (η / ε)) - 1), show
        lowerWeight (η / ε) = smoothTransition (-(16 * (η / ε)) - 1) from rfl]⟩
  have hB1 : |B| ≤ 1 := by
    rw [hB, abs_mul, abs_mul]
    exact mul_le_one₀ (hmem _) (by positivity) (mul_le_one₀ (hmem _) (abs_nonneg _) (hmem _))
  have hG := archShift_mem hR u
  have hd : |d| ≤ R / 36 + 81 / 1000 * R := (abs_sub_le _ (riseShift R u) _).trans
    (add_le_add (abs_peakShift_sub_le hR hu.2)
      (abs_le.2 ⟨by linarith [hG.2], by linarith [hG.1]⟩))
  have hr : |r| ≤ 9 * R + ε / 4 := by
    obtain ⟨r1, r2⟩ := abs_le.1 (abs_riseShift_le hR hu)
    exact abs_le.2 ⟨by simp only [r]; linarith [hG.1], by simp only [r]; linarith [hG.2]⟩
  have hrd : |r + smoothTransition b * d| ≤ 10 * R + ε / 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul (hmem b) hd (abs_nonneg d) zero_le_one]
  have hca : |deriv smoothTransition a * (-(2 * z) / (384 * ε ^ 2))| ≤ 80 / (384 * ε) := by
    rw [ha]
    exact abs_slope_cutoff_le hε z
  have hsb : |deriv smoothTransition b * -(4 / R)| ≤ 8 / R := by
    rw [abs_mul, abs_neg, abs_of_pos (show 0 < 4 / R by positivity)]
    calc |deriv smoothTransition b| * (4 / R) ≤ 2 * (4 / R) := by gcongr; exact hst b
      _ = 8 / R := by ring
  refine (abs_add_le _ _).trans_lt ?_
  simp only [Function.comp_apply, ← ha, ← hb]
  have t1 : |A * (deriv smoothTransition a * (-(2 * z) / (384 * ε ^ 2)) * B) *
      (r + smoothTransition b * d)| ≤ 80 / (384 * ε) * (10 * R + ε / 4) := by
    rw [abs_mul, abs_mul A, abs_mul _ B]
    refine mul_le_mul ?_ hrd (abs_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (by positivity) hA1).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hB1).trans hca)
  have t2 : |A * (smoothTransition a * B) * (deriv smoothTransition b * -(4 / R) * d)| ≤
      8 / R * (R / 36 + 81 / 1000 * R) := by
    rw [abs_mul, abs_mul A, abs_mul (smoothTransition a), abs_mul _ d]
    exact (mul_le_of_le_one_left (by positivity)
      (mul_le_one₀ hA1 (by positivity) (mul_le_one₀ (hmem a) (abs_nonneg _) hB1))).trans
      (mul_le_mul hsb hd (abs_nonneg d) (by positivity))
  have e1 : 80 / (384 * ε) * (10 * R + ε / 4) ≤ 15 / 128 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have e2 : 8 / R * (R / 36 + 81 / 1000 * R) ≤ 871 / 1000 := by
    field_simp
    linarith
  linarith

/-- **The shear of the drawing is a diffeomorphism of the slab with compact support.** -/
theorem exists_risingShear (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 32) :
    ∃ S : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ p, S p = risingShear ε R p) ∧
      (∀ p : ℝ × ℝ × ℝ, 1 ≤ |p.1| ∨ p.2.1 ∉ Ioo (-(1 / 10)) (π + 1 / 10) ∨ 20 * ε ≤ |p.2.2| →
        S p = p) ∧
      ∀ p, 0 < GaussLinking.det3 (fderiv ℝ S p (1, 0, 0)) (fderiv ℝ S p (0, 1, 0))
        (fderiv ℝ S p (0, 0, 1)) := by
  have hs : HasCompactSupport (shearWeight ε R) := HasCompactSupport.intro
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-(1 / 10) : ℝ) (π + 1 / 10) ×ˢ Icc (-(20 * ε)) (20 * ε)))
    fun p hp => shearWeight_eq_zero hε (by
      by_contra h
      simp only [not_or, not_le, not_not] at h
      exact hp ⟨abs_le.1 h.1.le, Ioo_subset_Icc_self h.2.1, abs_le.1 h.2.2.le⟩)
  obtain ⟨S, hS, -, hdet⟩ := exists_verticalShear contDiff_shearWeight
    (fun p => (abs_lt.1 (abs_fderiv_shearWeight_lt hε hR hRε p)).1) hs
  refine ⟨S, hS, fun p hp => ?_, hdet⟩
  rw [hS p, shearWeight_eq_zero hε hp, add_zero]

end DefectTQFT.FRS.Horseshoe

end
