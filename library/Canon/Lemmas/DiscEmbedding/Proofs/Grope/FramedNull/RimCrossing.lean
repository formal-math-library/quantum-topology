import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Transition
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist

/-!
# Where the rim model crosses the sheet

The core of the rim model turned once runs from the turned collar to the straight one and on the
way crosses the sheet `w = 0` of the framed circle transversally in one point: half way up, half
way round.

## Main results

* `DiscEmbedding.rimModel_core_mem`: elsewhere it stays off the sheet, near whole turns in the open
  cone about the positive ray.
* `DiscEmbedding.exists_rimCrossing_reading`: the crossing, read in the coordinates of the circle.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The point where the model turned once meets the sheet. -/
def rimCrossing (ε : ℝ) : ℂ := -((1 - ε / 2 : ℝ) : ℂ)

theorem norm_rimCrossing {ε : ℝ} (hε : ε < 1) : ‖rimCrossing ε‖ = 1 - ε / 2 := by
  rw [rimCrossing, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- The second coordinate, in the framed circle, of the core of the collar turn. -/
def sheetHeight (j : ℤ) (ε : ℝ) (z : ℂ) : ℂ := (collarSwap (rimTwist j ε (z, 0))).2

theorem sheetHeight_re (j : ℤ) (ε : ℝ) (z : ℂ) : (sheetHeight j ε z).re = z.im *
    (Real.cos (twistTilt ε z.im) ^ 2 * Real.cos (2 * Real.pi * (j * z.re)) +
      Real.sin (twistTilt ε z.im) ^ 2) := by
  simp [sheetHeight, rimTwist, angleTwist, tiltedTurn]
  ring

theorem sheetHeight_im (j : ℤ) (ε : ℝ) (z : ℂ) : (sheetHeight j ε z).im =
    z.im * (Real.cos (twistTilt ε z.im) * Real.sin (2 * Real.pi * (j * z.re))) := by
  simp [sheetHeight, rimTwist, angleTwist, tiltedTurn]
  ring

variable {j : ℤ} {ε : ℝ}

/-- Off height zero the core meets the sheet only half way up, where the angle is a half turn. -/
theorem of_sheetHeight_eq_zero (hε : 0 < ε) {z : ℂ} (hz : z.im ≠ 0)
    (h : sheetHeight j ε z = 0) :
    z.im = ε / 2 ∧ Real.cos (2 * Real.pi * (j * z.re)) = -1 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [sheetHeight_re, Complex.zero_re] at h1
  rw [sheetHeight_im, Complex.zero_im] at h2
  replace h1 := (mul_eq_zero.1 h1).resolve_left hz
  replace h2 := (mul_eq_zero.1 h2).resolve_left hz
  set φ := twistTilt ε z.im with hφ
  set a := 2 * Real.pi * (j * z.re)
  have hφ1 := Real.sin_sq_add_cos_sq φ
  have ha1 := Real.sin_sq_add_cos_sq a
  have hc : Real.cos φ ≠ 0 := fun hc => by rw [hc] at h1 hφ1; nlinarith
  have hs : Real.sin a = 0 := (mul_eq_zero.1 h2).resolve_left hc
  rw [hs] at ha1
  rcases sq_eq_one_iff.1 (show Real.cos a ^ 2 = 1 by linarith) with hca | hca
  · rw [hca] at h1; nlinarith
  refine ⟨?_, hca⟩
  rw [hca] at h1
  have h2c : Real.cos (2 * φ) = 0 := by rw [Real.cos_two_mul']; linarith
  have hr : φ = Real.pi / 2 * Real.smoothTransition (3 * z.im / ε - 1) := rfl
  have hst0 := Real.smoothTransition.nonneg (3 * z.im / ε - 1)
  have hst1 := Real.smoothTransition.le_one (3 * z.im / ε - 1)
  have h4 : 2 * φ = Real.pi / 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo
        ⟨by rw [hr]; nlinarith [Real.pi_pos], hlt⟩).ne' h2c
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt
        (by rw [hr]; nlinarith [Real.pi_pos])).ne h2c
  have h5 : 3 * z.im / ε - 1 = 1 / 2 := smoothTransition_eq_half (by
    rw [hr] at h4
    have := Real.pi_pos
    field_simp at h4 ⊢
    linarith)
  field_simp at h5
  linarith

/-- Within an eighth of a whole turn the height is in the open cone about the positive ray. -/
theorem sheetHeight_mem_cone (hj : j = 0 ∨ j = 1 ∨ j = -1) {z : ℂ} (hz : 0 < z.im) {n : ℤ}
    (hn : |z.re - n| < 1 / 8) :
    0 < (sheetHeight j ε z).re ∧ |(sheetHeight j ε z).im| < (sheetHeight j ε z).re := by
  set b : ℝ := 2 * Real.pi * (j * (z.re - n))
  set c := Real.cos (twistTilt ε z.im)
  have hb : |b| < Real.pi / 4 := by
    have hj1 : |(j : ℝ)| ≤ 1 := by rcases hj with rfl | rfl | rfl <;> simp
    have h1 : |(j : ℝ)| * |z.re - n| < 1 / 8 :=
      (mul_le_of_le_one_left (abs_nonneg _) hj1).trans_lt hn
    simp only [b, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    nlinarith [Real.pi_pos]
  have hc0 : 0 ≤ c := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have := Real.smoothTransition.nonneg (3 * z.im / ε - 1)
      simp only [twistTilt]; nlinarith [Real.pi_pos]
    · have := Real.smoothTransition.le_one (3 * z.im / ε - 1)
      simp only [twistTilt]; nlinarith [Real.pi_pos]
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hcb : |Real.sin b| < Real.cos b := by
    rw [← Real.cos_abs b, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])]
    calc Real.sin |b| = Real.cos (Real.pi / 2 - |b|) := (Real.cos_pi_div_two_sub _).symm
      _ < Real.cos |b| := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg b)
          (by linarith [abs_nonneg b, Real.pi_pos]) (by linarith)
  have hk : 0 < Real.cos b := (abs_nonneg _).trans_lt hcb
  have hk1 : Real.cos b ≤ 1 := Real.cos_le_one b
  have harg : 2 * Real.pi * (j * z.re) = b + (j * n : ℤ) * (2 * Real.pi) := by
    simp only [b]; push_cast; ring
  rw [sheetHeight_re, sheetHeight_im, harg, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi, Real.sin_sq, abs_mul, abs_mul, abs_of_pos hz, abs_of_nonneg hc0]
  have key : c * |Real.sin b| < c ^ 2 * Real.cos b + (1 - c ^ 2) := by
    rcases hc1.lt_or_eq with h | h
    · have h1 : c * |Real.sin b| ≤ c * Real.cos b := mul_le_mul_of_nonneg_left hcb.le hc0
      have h2 : 0 < (1 - c) * (1 + c - c * Real.cos b) := mul_pos (by linarith)
        (by nlinarith [mul_le_of_le_one_right hc0 hk1])
      nlinarith
    · rw [h]; linarith
  refine ⟨mul_pos hz ?_, mul_lt_mul_of_pos_left key hz⟩
  linarith [mul_nonneg hc0 (abs_nonneg (Real.sin b))]

/-- A half turn after at most one whole turn is half way round. -/
theorem eq_half_of_cos_eq_neg_one (hj : j = 0 ∨ j = 1 ∨ j = -1) {s : ℝ}
    (h : Real.cos (2 * Real.pi * (j * s)) = -1) : j ≠ 0 ∧ ∃ n : ℤ, s = 1 / 2 + n := by
  rcases hj with rfl | rfl | rfl
  · norm_num at h
  all_goals
    refine ⟨by norm_num, ?_⟩
    rw [show (-1 : ℝ) = Real.cos Real.pi by rw [Real.cos_pi], Real.cos_eq_cos_iff] at h
    obtain ⟨k, hk | hk⟩ := h
  · exact ⟨-k, by push_cast at hk ⊢; nlinarith [Real.pi_pos]⟩
  · exact ⟨k - 1, by push_cast at hk ⊢; nlinarith [Real.pi_pos]⟩
  · exact ⟨k - 1, by push_cast at hk ⊢; nlinarith [Real.pi_pos]⟩
  · exact ⟨-k, by push_cast at hk ⊢; nlinarith [Real.pi_pos]⟩

/-- At the crossing the core is transverse to the sheet. -/
theorem injective_fderiv_sheetHeight (hε : 0 < ε) (hj : j = 1 ∨ j = -1) (n : ℤ) :
    ∃ L : ℂ →L[ℝ] ℂ, Injective L ∧ HasFDerivAt (sheetHeight j ε) L ⟨1 / 2 + n, ε / 2⟩ := by
  set z : ℂ := ⟨1 / 2 + n, ε / 2⟩ with hz
  have hα : ∀ t : ℝ, Real.cos (2 * Real.pi * (j * t)) = Real.cos (2 * Real.pi * t) ∧
      Real.sin (2 * Real.pi * (j * t)) = j * Real.sin (2 * Real.pi * t) := fun t => by
    rcases hj with rfl | rfl <;> simp
  have hcos : Real.cos (2 * Real.pi * (j * z.re)) = -1 := by
    rw [(hα _).1, hz, show 2 * Real.pi * (1 / 2 + (n : ℝ)) = Real.pi + n * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hsin : Real.sin (2 * Real.pi * (j * z.re)) = 0 := by
    rw [(hα _).2, hz, show 2 * Real.pi * (1 / 2 + (n : ℝ)) = Real.pi + n * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_pi, mul_zero]
  have htilt : twistTilt ε z.im = Real.pi / 4 := by
    rw [twistTilt, hz, show 3 * (ε / 2) / ε - 1 = 1 / 2 by field_simp; ring, Real.smoothTransition,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    field_simp
    ring
  have hT : HasDerivAt (twistTilt ε) (3 * Real.pi / ε) z.im := by
    have h1 : HasDerivAt Real.smoothTransition 2 (3 * z.im / ε - 1) := by
      rw [hz, show 3 * (ε / 2) / ε - 1 = 1 / 2 by field_simp; ring]
      exact hasDerivAt_smoothTransition_half
    refine ((h1.comp z.im ((((hasDerivAt_id z.im).const_mul 3).div_const ε).sub_const 1)).const_mul
      (Real.pi / 2)).congr_deriv ?_
    field_simp
  set re' : ℂ →L[ℝ] ℝ := Complex.reCLM
  set im' : ℂ →L[ℝ] ℝ := Complex.imCLM
  have hre : HasFDerivAt (fun w : ℂ => 2 * Real.pi * (j * w.re))
      ((2 * Real.pi) • ((j : ℝ) • re')) z :=
    (re'.hasFDerivAt.const_mul (j : ℝ)).const_mul (2 * Real.pi)
  have him := hT.comp_hasFDerivAt (f := fun w : ℂ => w.im) z im'.hasFDerivAt
  have h1 := im'.hasFDerivAt.mul (((him.cos.pow 2).mul hre.cos).add (him.sin.pow 2)) (x := z)
  have h2 := im'.hasFDerivAt.mul (him.cos.mul hre.sin) (x := z)
  refine ⟨(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (_ : ℂ →L[ℝ] ℝ × ℝ), ?_,
    (Complex.equivRealProdCLM.symm.hasFDerivAt.comp z (h1.prodMk h2)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => Complex.ext
        (by simp [sheetHeight_re, im'])
        (by simp [sheetHeight_im, im']))⟩
  refine Complex.equivRealProdCLM.symm.injective.comp
    ((injective_iff_map_eq_zero _).2 fun u hu => ?_)
  have hj0 : (j : ℝ) ≠ 0 := by rcases hj with rfl | rfl <;> norm_num
  have hsq : 0 < Real.sqrt 2 := by positivity
  have hu1 := congrArg Prod.fst hu
  have hu2 := congrArg Prod.snd hu
  clear hu
  simp [htilt, hcos, hsin, im', re'] at hu1 hu2
  have hzim : z.im = ε / 2 := rfl
  have hz0 : z.im ≠ 0 := by rw [hzim]; positivity
  exact Complex.ext (((hu2.resolve_left hz0).resolve_left (by rintro rfl; simp at hj0)))
    ((hu1.resolve_left hz0).resolve_left hε.ne')

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {C : ℂ × ℂ → M}

omit [TopologicalSpace M] in
/-- The core of the model below the height is off the sheet, except at the crossing, and near
whole turns in the open cone about the positive ray. -/
theorem rimModel_core_mem (hε : 0 < ε) (hε1 : ε < 1) (hj : j = 0 ∨ j = 1 ∨ j = -1) {x : ℂ}
    (hlo : 1 - ε ≤ ‖x‖) (hhi : ‖x‖ < 1) :
    (∃ z w : ℂ, rimModel j ε C (x, 0) = C (z, w) ∧ |z.im| ≤ ε ∧ w ≠ 0 ∧ ‖w‖ ≤ ε ∧
      ∀ n : ℤ, |z.re - n| < 1 / 8 → 0 < w.re ∧ |w.im| < w.re) ∨
      j ≠ 0 ∧ x = rimCrossing ε := by
  obtain ⟨q, hq, hq0, hq1, hq2⟩ := IsTube.rimModel_core (C := (id : ℂ × ℂ → ℂ × ℂ)) j ε x
  have habs : |1 - ‖x‖| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
  replace hq : q = collarSwap (rimTwist j ε (⟨Complex.arg x / (2 * Real.pi), 1 - ‖x‖⟩, 0)) :=
    hq.symm
  by_cases hw : q.2 = 0
  · right
    have h := of_sheetHeight_eq_zero (j := j) hε
      (z := ⟨Complex.arg x / (2 * Real.pi), 1 - ‖x‖⟩)
      (show (1 - ‖x‖ : ℝ) ≠ 0 by linarith) (by rw [sheetHeight, ← hq]; exact hw)
    obtain ⟨hj0, n, hn⟩ := eq_half_of_cos_eq_neg_one hj h.2
    refine ⟨hj0, ?_⟩
    have h1 := Complex.arg_le_pi x
    have h2 := Complex.neg_pi_lt_arg x
    have hn' : Complex.arg x = Real.pi + n * (2 * Real.pi) := by
      simp only at hn
      field_simp at hn ⊢
      linarith
    have hn0 : n = 0 := by
      have hlow : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
      have hup : (n : ℝ) ≤ 0 := by nlinarith [Real.pi_pos]
      exact_mod_cast le_antisymm (by exact_mod_cast hup) (by exact_mod_cast
        (show (-1 : ℤ) < n by exact_mod_cast hlow))
    rw [hn0] at hn'
    simp only [Int.cast_zero, zero_mul, add_zero] at hn'
    have h3 : ‖x‖ = 1 - ε / 2 := by have := h.1; simp only at this; linarith
    rw [← Complex.norm_mul_exp_arg_mul_I x, hn', Complex.exp_pi_mul_I, h3, rimCrossing]
    ring
  · refine Or.inl ⟨q.1, q.2, by rw [hq]; rfl, hq1.trans habs, hw, hq2.trans habs, fun n hn => ?_⟩
    rw [hq0] at hn
    rw [hq]
    exact sheetHeight_mem_cone hj (show (0 : ℝ) < 1 - ‖x‖ by linarith) hn

variable (hC : IsTube J circlePeriods C)
include hC

/-- Near the crossing the model is the circle's coordinates of a local diffeomorphism of
`ℂ × ℂ` whose core crosses the sheet transversally at `1 / 2 + i r`. -/
theorem exists_rimCrossing_reading (hε : 0 < ε) (hε1 : ε < 1) (hj : j = 1 ∨ j = -1) :
    ∃ (S : Set (ℂ × ℂ)) (Q : ℂ × ℂ → ℂ × ℂ) (r : ℝ), IsOpen S ∧ (rimCrossing ε, 0) ∈ S ∧
      ContDiffOn ℝ ∞ Q S ∧ (∀ y ∈ S, rimModel j ε C y = C (Q y)) ∧
      0 < r ∧ r ≤ ε ∧ Q (rimCrossing ε, 0) = (⟨1 / 2, r⟩, 0) ∧
      Bijective (fderiv ℝ Q (rimCrossing ε, 0)) ∧
      ∀ u : ℂ, (fderiv ℝ Q (rimCrossing ε, 0) (u, 0)).2 = 0 → u = 0 := by
  have hne : rimCrossing ε ≠ 0 := norm_pos_iff.1 (by rw [norm_rimCrossing hε1]; linarith)
  obtain ⟨κ, hκs, -, hexp⟩ := exists_rimBranch (z := (rimCrossing ε, (0 : ℂ))) hne
  set x₀ := ((rimCrossing ε, 0) : ℂ × ℂ)
  obtain ⟨he0, him0⟩ := hexp.self_of_nhds
  set p₀ := (κ x₀).1
  have hk2 : ∀ᶠ y in 𝓝 x₀, (κ y).2 = y.2 := hexp.mono fun y hy => (congrArg Prod.snd hy.1 :)
  have hp1 : ((1 - p₀.im : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * p₀.re : ℝ) * Complex.I) =
      -((1 - ε / 2 : ℝ) : ℂ) := congrArg Prod.fst he0
  have him : p₀.im = ε / 2 := by
    have h := congrArg (fun z : ℂ => ‖z‖) hp1
    simp only [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 - p₀.im by linarith [show p₀.im < 1 from him0]),
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 - ε / 2 by linarith)] at h
    linarith
  obtain ⟨n, hre⟩ : ∃ n : ℤ, p₀.re = 1 / 2 + n := by
    rw [him] at hp1
    have hc : ((1 - ε / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - ε / 2 : ℝ) ≠ 0)
    have h := congrArg Complex.re (mul_left_cancel₀ hc
      (hp1.trans (by ring : -((1 - ε / 2 : ℝ) : ℂ) = ((1 - ε / 2 : ℝ) : ℂ) * (-1))))
    rw [Complex.exp_ofReal_mul_I_re] at h
    have h' : Real.cos (2 * Real.pi * ((1 : ℤ) * p₀.re)) = -1 := by simpa using h
    exact (eq_half_of_cos_eq_neg_one (Or.inr (Or.inl rfl)) h').2
  have hp₀ : p₀ = ⟨1 / 2 + n, ε / 2⟩ := Complex.ext hre him
  set R : ℂ × ℂ → ℂ × ℂ := fun p => collarSwap (rimTwist j ε p) with hR
  have hRs : ContDiff ℝ ∞ R :=
    collarSwap.contDiff.comp (contDiff_angleTwist (contDiff_rimAngle j) ε)
  set Q : ℂ × ℂ → ℂ × ℂ := fun y => R (κ y) - ((n : ℂ), 0) with hQ
  obtain ⟨S, hS, hSo, hxS⟩ := _root_.eventually_nhds_iff.1 (hκs.and hexp)
  have hQs : ContDiffOn ℝ ∞ Q S := fun y hy =>
    ((hRs.contDiffAt.comp y (hS y hy).1).sub contDiffAt_const).contDiffWithinAt
  obtain ⟨L, hL, hLd⟩ := injective_fderiv_sheetHeight hε hj n
  have hx₀2 : κ x₀ = (p₀, 0) := Prod.ext rfl (show (κ x₀).2 = 0 from congrArg Prod.snd he0)
  refine ⟨S, Q, ε / 2, hSo, hxS, hQs, fun y hy => ?_, half_pos hε, by linarith, ?_, ?_, ?_⟩
  · obtain ⟨-, hy1, hy2⟩ := hS y hy
    conv_lhs => rw [← hy1, hC.rimModel_rimExp j ε hy2]
    show C (R (κ y)) = C (R (κ y) - ((n : ℂ), 0))
    conv_rhs => rw [← apply_add_intCast hC.periodic n]
    simp
  · show R (κ x₀) - _ = _
    rw [hx₀2, hp₀, hR]
    have ht : twistTilt ε (ε / 2) = Real.pi / 4 := by
      rw [twistTilt, show 3 * (ε / 2) / ε - 1 = 1 / 2 by field_simp; ring, Real.smoothTransition,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      field_simp
      ring
    have hc : Real.cos (2 * Real.pi * (j * (1 / 2 + n))) = -1 ∧
        Real.sin (2 * Real.pi * (j * (1 / 2 + n))) = 0 := by
      rcases hj with rfl | rfl <;>
        simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, mul_neg, Real.cos_neg,
          Real.sin_neg, show 2 * Real.pi * (1 / 2 + (n : ℝ)) = Real.pi + n * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_pi, Real.sin_pi,
          neg_zero, and_self]
    have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [one_div] at hc
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      (simp [rimTwist, angleTwist, tiltedTurn, ht, hc.1, hc.2]; try nlinarith)
  all_goals
    have hκd : HasFDerivAt κ (fderiv ℝ κ x₀) x₀ :=
      (hκs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hRd : HasFDerivAt R (fderiv ℝ R (κ x₀)) (κ x₀) :=
      (hRs.differentiable (by simp) _).hasFDerivAt
    have hQd : HasFDerivAt Q ((fderiv ℝ R (κ x₀)).comp (fderiv ℝ κ x₀)) x₀ :=
      (hRd.comp x₀ hκd).sub_const _
    have hκi : Injective (fderiv ℝ κ x₀) := fun a b hab => by
      have h := ((contDiff_rimExp.differentiable (by simp) (κ x₀)).hasFDerivAt.comp x₀ hκd).unique
        ((hasFDerivAt_id x₀).congr_of_eventuallyEq (hexp.mono fun y hy => hy.1))
      have ha := congrArg (fun B : ℂ × ℂ →L[ℝ] ℂ × ℂ => B a) h
      have hb := congrArg (fun B : ℂ × ℂ →L[ℝ] ℂ × ℂ => B b) h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
  · rw [hQd.fderiv]
    have hi : Injective (fderiv ℝ R (κ x₀)) := by
      rw [show R = collarSwap ∘ rimTwist j ε from rfl, collarSwap.comp_fderiv, hx₀2]
      exact collarSwap.injective.comp
        (injective_fderiv_angleTwist hε (contDiff_rimAngle j) p₀)
    exact ⟨hi.comp hκi, LinearMap.injective_iff_surjective.1 (hi.comp hκi)⟩
  · intro u hu
    rw [hQd.fderiv, ContinuousLinearMap.comp_apply] at hu
    set v := fderiv ℝ κ x₀ (u, 0)
    have hv2 : v.2 = 0 := by
      have h := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp x₀ hκd).unique
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.congr_of_eventuallyEq hk2)
      simpa using congrArg (fun B : ℂ × ℂ →L[ℝ] ℂ => B (u, 0)) h
    have hA : HasFDerivAt (sheetHeight j ε) ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((fderiv ℝ R (κ x₀)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ))) p₀ :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp p₀
        (HasFDerivAt.comp (g := R) (f := fun z : ℂ => (z, (0 : ℂ))) p₀ (by rw [← hx₀2]; exact hRd)
          (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt)
    have hv1 : v.1 = 0 := by
      refine hL (Eq.trans ?_ (map_zero L).symm)
      rw [hp₀] at hA
      rw [← hA.unique hLd]
      simpa [show (v.1, (0 : ℂ)) = v from Prod.ext rfl hv2.symm] using hu
    have hv : v = 0 := Prod.ext hv1 hv2
    exact (Prod.ext_iff.1 (hκi (hv.trans (map_zero _).symm))).1

end DiscEmbedding
