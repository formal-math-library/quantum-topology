/-
The tube of slot `0` of a node between the two layers.
-/
import Canon.Lemmas.Clasper.RootedSlab.NodeLayers

/-!
# The ring of slot `0` across the layers

Once the tubes at the slots `1` and `2` of a node lie in two layers, a further motion along the
vertical lines gives the tube at slot `0` the height of a steep wave: it is above both layers
where it passes the tube at slot `1`, below both where it passes that at slot `2`, and crosses
the layers in short intervals between.  The cores at the slots `1` and `2` rest.

## Main definitions and results

* `Clasper.RootedSlab.circleSine`, `waveHeight`: the wave.
* `Clasper.RootedSlab.exists_ringIsotopy`: the motion.
-/

open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one monotone_step
  hasDerivAt_step deriv_step_nonneg)

noncomputable section

namespace Clasper.RootedSlab

open TreeSurgery

/-- The sine of minus three times the angle of a point about `1`. -/
def circleSine (ζ : ℂ) : ℝ := -((ζ - 1) ^ 3).im / ‖ζ - 1‖ ^ 3

/-- The height of the wave over a point: `4` where `circleSine` is at least `a`, `-4` where it is
at most `-a`. -/
def waveHeight (a : ℝ) (ζ : ℂ) : ℝ := 4 * (2 * step (-a) a (circleSine ζ) - 1)

/-- The cut-off next to the core at slot `k`, inside the cut-off of its circle. -/
def coreAt (k : Fin 3) (ζ : ℂ) : ℝ :=
  1 - step ((1 / 10) ^ 2) ((2 / 10) ^ 2) ((Complex.normSq (slotCoord k ζ - 1) - 4) ^ 2)

/-- The factor which lets the cores at the slots `1` and `2`, lifted and lowered by `2`, rest. -/
def sparingFactor (p : ℝ × ℂ) : ℝ :=
  (1 - coreAt 1 p.2 * (1 - step (1 / 10) (2 / 10) (p.1 - 2 - heightAt 1 p.2))) *
    (1 - coreAt 2 p.2 * step (-(2 / 10)) (-(1 / 10)) (p.1 + 2 - heightAt 2 p.2))

/-- The displacement of the ring, before it is cut off in the heights. -/
def ringShift (a : ℝ) (p : ℝ × ℂ) : ℝ :=
  ringAt 0 p.2 * (waveHeight a p.2 - 2 * ringAt 1 p.2 + 2 * ringAt 2 p.2) * sparingFactor p

/-- The cut-off of the heights beyond `6`. -/
def heightCut (C h : ℝ) : ℝ := step (-C) (-6) h * (1 - step 6 C h)

/-- The slot coordinate of slot `0` is the coordinate of the plane. -/
theorem slotCoord_zero (ζ : ℂ) : slotCoord 0 ζ = ζ := by simp [slotCoord, slotDir_zero]

/-- The wave is between `-4` and `4`. -/
theorem abs_waveHeight_le (a : ℝ) (ζ : ℂ) : |waveHeight a ζ| ≤ 4 := by
  rw [waveHeight, abs_le]
  constructor <;> linarith [step_nonneg (-a) a (circleSine ζ), step_le_one (-a) a (circleSine ζ)]

/-- The cut-off next to a core takes values in the unit interval. -/
theorem coreAt_mem (k : Fin 3) (ζ : ℂ) : 0 ≤ coreAt k ζ ∧ coreAt k ζ ≤ 1 :=
  ⟨sub_nonneg.2 (step_le_one _ _ _), sub_le_self _ (step_nonneg _ _ _)⟩

/-- Next to a core the cut-off of its circle is one. -/
theorem ringAt_eq_one_of_coreAt {k : Fin 3} {ζ : ℂ} (h : coreAt k ζ ≠ 0) : ringAt k ζ = 1 := by
  have h2 : (Complex.normSq (slotCoord k ζ - 1) - 4) ^ 2 < (2 / 10 : ℝ) ^ 2 := by
    by_contra hc
    exact h (by rw [coreAt, step_of_ge (by norm_num) (not_lt.1 hc), sub_self])
  have h3 := abs_lt.1 (abs_lt_of_sq_lt_sq h2 (by norm_num))
  rw [ringAt, ringWeight, conj_slotDir_mul_cancel,
    step_of_ge (by norm_num) (by norm_num; linarith [h3.1]),
    step_of_le (by norm_num) (by norm_num; linarith [h3.2])]
  norm_num

/-- The factor takes values in the unit interval. -/
theorem sparingFactor_mem (p : ℝ × ℂ) : 0 ≤ sparingFactor p ∧ sparingFactor p ≤ 1 := by
  obtain ⟨a, a'⟩ := coreAt_mem 1 p.2
  obtain ⟨b, b'⟩ := coreAt_mem 2 p.2
  have c := step_le_one (1 / 10) (2 / 10) (p.1 - 2 - heightAt 1 p.2)
  have c' := step_nonneg (1 / 10) (2 / 10) (p.1 - 2 - heightAt 1 p.2)
  have d := step_le_one (-(2 / 10)) (-(1 / 10)) (p.1 + 2 - heightAt 2 p.2)
  have d' := step_nonneg (-(2 / 10)) (-(1 / 10)) (p.1 + 2 - heightAt 2 p.2)
  have e := mul_le_one₀ a' (sub_nonneg.2 c) (by linarith)
  have f := mul_le_one₀ b' d' d
  exact ⟨mul_nonneg (sub_nonneg.2 e) (sub_nonneg.2 f),
    mul_le_one₀ (sub_le_self _ (mul_nonneg a (sub_nonneg.2 c))) (sub_nonneg.2 f)
      (sub_le_self _ (mul_nonneg b d'))⟩

/-- Near the circle of slot `0` the sine is the height of the core rescaled. -/
theorem circleSine_eq (ζ : ℂ) : circleSine ζ = 32 * heightAt 0 ζ / ‖ζ - 1‖ ^ 3 := by
  rw [circleSine, heightAt, slotCoord_zero, heightPoly]
  ring

/-- Where the circle of slot `0` meets that of slot `1` the sine is more than `2/5`. -/
theorem circleSine_ge {ζ : ℂ} (h0 : ringAt 0 ζ ≠ 0) (h1 : ringAt 1 ζ ≠ 0) :
    2 / 5 ≤ circleSine ζ := by
  have hb := ringAt_support h0
  have hg := heightAt_gap (k := 0) hb (ringAt_support (k := (0 : Fin 3) + 1) (by simpa using h1))
  rw [zero_add] at hg
  have h2 := abs_nextHeight_le (ζ := slotDir 1 * slotCoord 1 ζ) h1
  rw [nextHeight, conj_slotDir_mul_cancel] at h2
  have hh : (135 / 1000 : ℝ) ≤ heightAt 0 ζ := by
    rw [heightAt] at hg ⊢
    rw [heightAt] at hg
    linarith [(abs_le.1 h2).1]
  rw [slotCoord_zero, ← Complex.sq_norm] at hb
  have hn := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb.2
  have hn0 := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hb.1
  have h3 : ‖ζ - 1‖ ^ 3 ≤ 9 :=
    (pow_le_pow_left₀ (norm_nonneg _) hn 3).trans (by norm_num)
  rw [circleSine_eq, le_div_iff₀ (pow_pos (by linarith) 3)]
  linarith

/-- Where the circle of slot `0` meets that of slot `2` the sine is less than `-2/5`. -/
theorem circleSine_le {ζ : ℂ} (h0 : ringAt 0 ζ ≠ 0) (h2 : ringAt 2 ζ ≠ 0) :
    circleSine ζ ≤ -(2 / 5) := by
  have hb := ringAt_support h0
  have hg := heightAt_gap (k := 2) (ringAt_support h2)
    (ringAt_support (k := (2 : Fin 3) + 1) (by simpa using h0))
  rw [show (2 : Fin 3) + 1 = 0 by decide] at hg
  have h1 := abs_nextHeight_le (ζ := slotDir 1 * slotCoord 2 ζ) h2
  rw [nextHeight, conj_slotDir_mul_cancel] at h1
  have hh : heightAt 0 ζ ≤ -(135 / 1000 : ℝ) := by
    rw [heightAt] at hg ⊢
    rw [heightAt] at hg
    linarith [(abs_le.1 h1).2]
  rw [slotCoord_zero, ← Complex.sq_norm] at hb
  have hn := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb.2
  have hn0 := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hb.1
  have h3 : ‖ζ - 1‖ ^ 3 ≤ 9 :=
    (pow_le_pow_left₀ (norm_nonneg _) hn 3).trans (by norm_num)
  rw [circleSine_eq, div_le_iff₀ (pow_pos (by linarith) 3)]
  linarith

/-- The sine is smooth away from the centre. -/
theorem contDiffAt_circleSine {ζ : ℂ} (h : ζ ≠ 1) : ContDiffAt ℝ ∞ circleSine ζ := by
  have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 h
  have hd : ContDiffAt ℝ ∞ (fun z : ℂ => z - 1) ζ := (contDiff_id.sub contDiff_const).contDiffAt
  exact (Complex.imCLM.contDiff.contDiffAt.comp ζ (hd.pow 3)).neg.div
    ((hd.norm ℝ hz).pow 3) (pow_ne_zero _ (norm_ne_zero_iff.2 hz))

/-- The displacement of the ring is smooth. -/
theorem contDiff_ringShift (a : ℝ) : ContDiff ℝ ∞ (ringShift a) := by
  obtain ⟨r0, -, -⟩ := contDiff_cutoffs 0
  obtain ⟨r1, -, g1⟩ := contDiff_cutoffs 1
  obtain ⟨r2, -, g2⟩ := contDiff_cutoffs 2
  have hc : ∀ k, ContDiff ℝ ∞ (coreAt k) := fun k => by
    have hz : ContDiff ℝ ∞ fun ζ => slotCoord k ζ - 1 :=
      (contDiff_const.mul contDiff_id).sub contDiff_const
    have hn : ContDiff ℝ ∞ fun ζ => Complex.normSq (slotCoord k ζ - 1) := by
      simp only [Complex.normSq_apply]
      exact ((Complex.reCLM.contDiff.comp hz).mul (Complex.reCLM.contDiff.comp hz)).add
        ((Complex.imCLM.contDiff.comp hz).mul (Complex.imCLM.contDiff.comp hz))
    exact contDiff_const.sub ((contDiff_step _ _).comp ((hn.sub contDiff_const).pow 2))
  have hS : ContDiff ℝ ∞ sparingFactor :=
    (contDiff_const.sub (((hc 1).comp contDiff_snd).mul (contDiff_const.sub
      ((contDiff_step _ _).comp ((contDiff_fst.sub contDiff_const).sub
        (g1.comp contDiff_snd)))))).mul
      (contDiff_const.sub (((hc 2).comp contDiff_snd).mul
        ((contDiff_step _ _).comp ((contDiff_fst.add contDiff_const).sub (g2.comp contDiff_snd)))))
  have hR : ContDiff ℝ ∞ fun ζ =>
      ringAt 0 ζ * (waveHeight a ζ - 2 * ringAt 1 ζ + 2 * ringAt 2 ζ) := by
    refine contDiff_iff_contDiffAt.2 fun ζ => ?_
    by_cases h : ζ = 1
    · have hev : (fun z => ringAt 0 z * (waveHeight a z - 2 * ringAt 1 z + 2 * ringAt 2 z))
          =ᶠ[𝓝 ζ] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds ζ one_pos] with z hz
        have : ringAt 0 z = 0 := by
          by_contra hne
          have hb := (ringAt_support hne).1
          rw [slotCoord_zero, ← Complex.sq_norm] at hb
          have hb' := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hb
          rw [h, Metric.mem_ball, dist_eq_norm] at hz
          linarith
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact r0.contDiffAt.mul ((((contDiffAt_const.mul (((contDiffAt_const.mul
        ((contDiff_step _ _).contDiffAt.comp ζ (contDiffAt_circleSine h))).sub
          contDiffAt_const))).sub (contDiffAt_const.mul r1.contDiffAt)).add
            (contDiffAt_const.mul r2.contDiffAt)))
  exact (hR.comp contDiff_snd).mul hS

/-- The displacement is at most `8`. -/
theorem abs_ringShift_le (a : ℝ) (p : ℝ × ℂ) : |ringShift a p| ≤ 8 := by
  obtain ⟨r, r'⟩ := ringAt_mem 0 p.2
  obtain ⟨s, s'⟩ := ringAt_mem 1 p.2
  obtain ⟨u, u'⟩ := ringAt_mem 2 p.2
  obtain ⟨m, m'⟩ := sparingFactor_mem p
  have hw := abs_le.1 (abs_waveHeight_le a p.2)
  rw [ringShift, abs_mul, abs_mul, abs_of_nonneg r, abs_of_nonneg m]
  have h6 : |waveHeight a p.2 - 2 * ringAt 1 p.2 + 2 * ringAt 2 p.2| ≤ 8 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  exact (mul_le_mul (mul_le_mul r' h6 (abs_nonneg _) zero_le_one) m' m (by norm_num)).trans
    (by norm_num)

/-- For some height of the cut-off the displacement has slope more than `-1` along the
vertical. -/
theorem exists_ringCut {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2 / 5) :
    ∃ C : ℝ, 7 < C ∧ ∀ h ζ, -1 < deriv (fun r => heightCut C r * ringShift a (r, ζ)) h := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |deriv Real.smoothTransition x| ≤ B := by
    have hc : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (-1 : ℝ) 2
    · exact (hB x hx).trans (le_max_left _ _)
    · refine le_max_of_le_right (le_of_eq ?_)
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
          (Filter.eventually_of_mem (Iio_mem_nhds (hx.trans (by norm_num : (-1 : ℝ) < 0)))
            fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)), deriv_const, abs_zero]
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
          (Filter.eventually_of_mem (Ioi_mem_nhds ((by norm_num : (1 : ℝ) < 2).trans hx))
            fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy)), deriv_const, abs_zero]
  refine ⟨7 + 20 * B, ?_, fun h ζ => ?_⟩
  · rcases hB0.eq_or_lt with hB0' | hB0'
    · exfalso
      have hz : ∀ x, deriv Real.smoothTransition x = 0 := fun x =>
        abs_eq_zero.1 (le_antisymm (hB0' ▸ hB x) (abs_nonneg _))
      have := is_const_of_deriv_eq_zero
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)) hz 0 1
      rw [Real.smoothTransition.zero, Real.smoothTransition.one] at this
      norm_num at this
    · linarith
  set C := 7 + 20 * B
  have hstep : ∀ u v r : ℝ, u < v → |deriv (step u v) r| ≤ B / (v - u) := fun u v r huv => by
    have hd : HasDerivAt (step u v)
        (deriv Real.smoothTransition ((r - u) / (v - u)) * (1 / (v - u))) r :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp
        r (((hasDerivAt_id' r).sub_const u).div_const (v - u))
    rw [hd.deriv, mul_one_div, abs_div, abs_of_pos (sub_pos.2 huv)]
    exact div_le_div_of_nonneg_right (hB _) (sub_pos.2 huv).le
  have hcut : HasDerivAt (heightCut C)
      (deriv (step (-C) (-6)) h * (1 - step 6 C h) + step (-C) (-6) h * -deriv (step 6 C) h) h :=
    (hasDerivAt_step (-C) (-6) h).mul ((hasDerivAt_step 6 C h).const_sub 1)
  have hsmall : B / (C - 6) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlow : |deriv (step (-C) (-6)) h * (1 - step 6 C h) +
      step (-C) (-6) h * -deriv (step 6 C) h| ≤ 1 / 10 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 (step_le_one 6 C h)),
      abs_of_nonneg (step_nonneg (-C) (-6) h)]
    have e1 := (mul_le_of_le_one_right (abs_nonneg (deriv (step (-C) (-6)) h))
      (sub_le_self _ (step_nonneg 6 C h))).trans (hstep (-C) (-6) h (by linarith))
    have e2 := (mul_le_of_le_one_left (abs_nonneg (deriv (step 6 C) h))
      (step_le_one (-C) (-6) h)).trans (hstep 6 C h (by linarith))
    rw [show -6 - -C = C - 6 by ring] at e1
    linarith
  -- along the vertical the two factors of the sparing factor rise where the shift is positive
  have hM : HasDerivAt (fun r => sparingFactor (r, ζ))
      (coreAt 1 ζ * deriv (step (1 / 10) (2 / 10)) (h - 2 - heightAt 1 ζ) *
          (1 - coreAt 2 ζ * step (-(2 / 10)) (-(1 / 10)) (h + 2 - heightAt 2 ζ)) +
        (1 - coreAt 1 ζ * (1 - step (1 / 10) (2 / 10) (h - 2 - heightAt 1 ζ))) *
          -(coreAt 2 ζ * deriv (step (-(2 / 10)) (-(1 / 10))) (h + 2 - heightAt 2 ζ))) h := by
    refine (((((hasDerivAt_step (1 / 10) (2 / 10) (h - 2 - heightAt 1 ζ)).comp h
      (((hasDerivAt_id' h).sub_const 2).sub_const (heightAt 1 ζ))).const_sub 1).const_mul
        (coreAt 1 ζ)).const_sub 1).mul
      ((((hasDerivAt_step (-(2 / 10)) (-(1 / 10)) (h + 2 - heightAt 2 ζ)).comp h
        (((hasDerivAt_id' h).add_const 2).sub_const (heightAt 2 ζ))).const_mul
          (coreAt 2 ζ)).const_sub 1) |>.congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  set K := ringAt 0 ζ * (waveHeight a ζ - 2 * ringAt 1 ζ + 2 * ringAt 2 ζ) with hK
  have hfun : (fun r => heightCut C r * ringShift a (r, ζ)) =
      fun r => heightCut C r * (K * sparingFactor (r, ζ)) := rfl
  rw [hfun, (hcut.fun_mul (hM.const_mul K)).deriv]
  have hT : |K * sparingFactor (h, ζ)| ≤ 8 := abs_ringShift_le a (h, ζ)
  have hneg : -(4 / 5) ≤ (deriv (step (-C) (-6)) h * (1 - step 6 C h) +
      step (-C) (-6) h * -deriv (step 6 C) h) * (K * sparingFactor (h, ζ)) := by
    have := (abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul hlow hT (abs_nonneg _)
      (by norm_num)))).1
    linarith
  have hc0 : 0 ≤ heightCut C h :=
    mul_nonneg (step_nonneg _ _ _) (sub_nonneg.2 (step_le_one _ _ _))
  have hd1 := deriv_step_nonneg (show (1 / 10 : ℝ) < 2 / 10 by norm_num) (h - 2 - heightAt 1 ζ)
  have hd2 := deriv_step_nonneg (show (-(2 / 10) : ℝ) < -(1 / 10) by norm_num)
    (h + 2 - heightAt 2 ζ)
  obtain ⟨c1, c1'⟩ := coreAt_mem 1 ζ
  obtain ⟨c2, c2'⟩ := coreAt_mem 2 ζ
  have f1 := mul_le_one₀ c1' (sub_nonneg.2 (step_le_one (1 / 10) (2 / 10)
    (h - 2 - heightAt 1 ζ))) (sub_le_self _ (step_nonneg _ _ _))
  have f2 := mul_le_one₀ c2' (step_nonneg (-(2 / 10)) (-(1 / 10)) (h + 2 - heightAt 2 ζ))
    (step_le_one _ _ _)
  have hsign : 0 ≤ K * (coreAt 1 ζ * deriv (step (1 / 10) (2 / 10)) (h - 2 - heightAt 1 ζ) *
        (1 - coreAt 2 ζ * step (-(2 / 10)) (-(1 / 10)) (h + 2 - heightAt 2 ζ)) +
      (1 - coreAt 1 ζ * (1 - step (1 / 10) (2 / 10) (h - 2 - heightAt 1 ζ))) *
        -(coreAt 2 ζ * deriv (step (-(2 / 10)) (-(1 / 10))) (h + 2 - heightAt 2 ζ))) := by
    by_cases h0 : ringAt 0 ζ = 0
    · simp [hK, h0]
    by_cases h1 : coreAt 1 ζ = 0
    · by_cases h2 : coreAt 2 ζ = 0
      · simp [h1, h2]
      · have hr2 := ringAt_eq_one_of_coreAt h2
        have hr1 : ringAt 1 ζ = 0 := by
          by_contra hne
          linarith [circleSine_ge h0 hne,
            circleSine_le h0 (hr2.trans_ne one_ne_zero)]
        have hw : waveHeight a ζ = -4 := by
          rw [waveHeight, step_of_le (by linarith)
            (by linarith [circleSine_le h0 (hr2.trans_ne one_ne_zero)])]
          norm_num
        have hK0 : K ≤ 0 := by
          rw [hK, hw, hr1, hr2]
          nlinarith [(ringAt_mem 0 ζ).1]
        rw [h1]
        refine mul_nonneg_of_nonpos_of_nonpos hK0 ?_
        simp only [zero_mul, sub_zero, one_mul, zero_add, neg_nonpos]
        exact mul_nonneg c2 hd2
    · have hr1 := ringAt_eq_one_of_coreAt h1
      have hr2 : ringAt 2 ζ = 0 := by
        by_contra hne
        linarith [circleSine_le h0 hne, circleSine_ge h0 (hr1.trans_ne one_ne_zero)]
      have h2 : coreAt 2 ζ = 0 := by
        by_contra hne
        simp [ringAt_eq_one_of_coreAt hne] at hr2
      have hw : waveHeight a ζ = 4 := by
        rw [waveHeight, step_of_ge (by linarith)
          (by linarith [circleSine_ge h0 (hr1.trans_ne one_ne_zero)])]
        norm_num
      have hK0 : 0 ≤ K := by
        rw [hK, hw, hr1, hr2]
        nlinarith [(ringAt_mem 0 ζ).1]
      rw [h2]
      refine mul_nonneg hK0 ?_
      simp only [zero_mul, sub_zero, mul_one, neg_zero, mul_zero, add_zero]
      exact mul_nonneg c1 hd1
  linarith [mul_nonneg hc0 hsign]

/-- A point of the core at slot `k` has height within `8/100` of the polynomial and full cut-off
next to the core. -/
theorem core_slot_spec (k : Fin 3) (t : ℝ) :
    |(slotRot k (stdTube (t, 0))).1 - heightAt k (slotRot k (stdTube (t, 0))).2| ≤ 8 / 100 ∧
      coreAt k (slotRot k (stdTube (t, 0))).2 = 1 := by
  refine ⟨(tube_slot_spec (stdTube_mem_tubeRegion t (by norm_num))).1, ?_⟩
  have hn : Complex.normSq ((stdTube (t, 0)).2 - 1) = 4 := by
    rw [← Complex.sq_norm]
    simp [stdTube, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [coreAt, slotCoord_slotRot, hn, step_of_le (by norm_num) (by norm_num), sub_zero]

/-- **The ring across the layers.**  A motion along the vertical lines, away from the lifted
core at slot `1`, the lowered one at slot `2` and their bands and resting beyond `208/100` from
the centre of slot `0`, gives the tube of slot `0`, as it follows the layers, the height of the
wave. -/
theorem exists_ringIsotopy {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2 / 5) :
    ∃ V : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      (∀ s p, (V.toFun s p).2 = p.2) ∧
      (∀ s p, 208 / 100 < ‖p.2 - 1‖ → V.toFun s p = p) ∧
      (∀ p ∈ V.support, (∀ k : Fin 3, k ≠ 0 → slotCoord k p.2 ∉ band) ∧ ∀ t,
        p ≠ ((slotRot 1 (stdTube (t, 0))).1 + 2, (slotRot 1 (stdTube (t, 0))).2) ∧
          p ≠ ((slotRot 2 (stdTube (t, 0))).1 - 2, (slotRot 2 (stdTube (t, 0))).2)) ∧
      ∀ q ∈ tubeRegion, V.toFun 1 (q.1 + 2 * ringAt 1 q.2 - 2 * ringAt 2 q.2, q.2) =
        (q.1 + waveHeight a q.2, q.2) := by
  obtain ⟨C, hC, hslope⟩ := exists_ringCut ha ha'
  set g : ℝ × ℂ → ℝ := fun p => heightCut C p.1 * ringShift a p with hg
  have hgs : ContDiff ℝ ∞ g :=
    ((((contDiff_step _ _).mul (contDiff_const.sub (contDiff_step _ _))).comp contDiff_fst).mul
      (contDiff_ringShift a))
  have hfar : ∀ p : ℝ × ℂ, 208 / 100 < ‖p.2 - 1‖ → g p = 0 := by
    intro p hp
    have : ringAt 0 p.2 = 0 := by
      by_contra hne
      have hb := (ringAt_support hne).2
      rw [slotCoord_zero, ← Complex.sq_norm] at hb
      linarith [le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb]
    simp [hg, ringShift, this]
  have hout : ∀ p ∉ Icc (-C) C ×ˢ Metric.closedBall (1 : ℂ) 3, g p = 0 := by
    intro p hp
    rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [mem_Icc, not_and_or, not_le, not_le] at hp
      rcases hp with hp | hp
      · simp [hg, heightCut, step_of_le (show -C < -6 by linarith) hp.le]
      · simp [hg, heightCut, step_of_ge (show (6 : ℝ) < C by linarith) hp.le]
    · rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hp
      exact hfar p (by linarith)
  -- neighbourhoods of the two lifted cores and of the bands where the displacement vanishes
  set U₁ : Set (ℝ × ℂ) := {p | (Complex.normSq (slotCoord 1 p.2 - 1) - 4) ^ 2 < (1 / 10) ^ 2 ∧
    p.1 - 2 - heightAt 1 p.2 < 1 / 10}
  set U₂ : Set (ℝ × ℂ) := {p | (Complex.normSq (slotCoord 2 p.2 - 1) - 4) ^ 2 < (1 / 10) ^ 2 ∧
    -(1 / 10) < p.1 + 2 - heightAt 2 p.2}
  set Ub : Set (ℝ × ℂ) := ⋃ k ∈ ({1, 2} : Set (Fin 3)), {p | slotCoord k p.2 ∈ band}
  have hU : IsOpen (U₁ ∪ U₂ ∪ Ub) := by
    have hz : ∀ k, Continuous fun p : ℝ × ℂ => slotCoord k p.2 := fun k =>
      continuous_const.mul continuous_snd
    have hn : ∀ k, Continuous fun p : ℝ × ℂ =>
        (Complex.normSq (slotCoord k p.2 - 1) - 4) ^ 2 := fun k =>
      ((Complex.continuous_normSq.comp ((hz k).sub continuous_const)).sub continuous_const).pow 2
    obtain ⟨-, -, g1⟩ := contDiff_cutoffs 1
    obtain ⟨-, -, g2⟩ := contDiff_cutoffs 2
    refine (((isOpen_lt (hn 1) continuous_const).inter
      (isOpen_lt (f := fun p : ℝ × ℂ => p.1 - 2 - heightAt 1 p.2) ?_ continuous_const)).union
      ((isOpen_lt (hn 2) continuous_const).inter
        (isOpen_lt (g := fun p : ℝ × ℂ => p.1 + 2 - heightAt 2 p.2) continuous_const ?_))).union
        (isOpen_biUnion fun k _ => (isOpen_lt continuous_const
          (Complex.continuous_re.comp (hz k))).inter ((isOpen_lt (Complex.continuous_re.comp
            (hz k)) continuous_const).inter (isOpen_lt (Complex.continuous_im.comp (hz k)).abs
              continuous_const)))
    · exact (continuous_fst.sub continuous_const).sub (g1.continuous.comp continuous_snd)
    · exact (continuous_fst.add continuous_const).sub (g2.continuous.comp continuous_snd)
  have hzero : ∀ p ∈ U₁ ∪ U₂ ∪ Ub, g p = 0 := by
    rintro p ((⟨h1, h2⟩ | ⟨h1, h2⟩) | hp)
    · simp only [hg, ringShift, sparingFactor, coreAt]
      rw [step_of_le (by norm_num) h1.le, step_of_le (a := (1 / 10 : ℝ)) (by norm_num) h2.le]
      ring
    · simp only [hg, ringShift, sparingFactor, coreAt]
      rw [step_of_le (by norm_num) h1.le, step_of_ge (b := -(1 / 10 : ℝ)) (by norm_num) h2.le]
      ring
    · obtain ⟨k, hk, hp⟩ := mem_iUnion₂.1 hp
      have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
      have : ringAt 0 p.2 = 0 := ringAt_eq_zero_of_bandAt hk0.symm
        (by rw [bandAt_eq_one hp]; exact one_ne_zero)
      simp [hg, ringShift, this]
  obtain ⟨V, hVs, hV⟩ := SupportedIsotopy.exists_vertical hgs
    (((isCompact_Icc (a := -C) (b := C)).prod (isCompact_closedBall (1 : ℂ) 3)).diff hU)
    (fun p hp => by
      by_cases hu : p ∈ U₁ ∪ U₂ ∪ Ub
      · exact hzero p hu
      · exact hout p fun h => hp ⟨h, hu⟩)
    hslope
  refine ⟨V, fun s p => by rw [hV], fun s p hp => by simp [hV, hfar p hp],
    fun p hp => ?_, fun q hq => ?_⟩
  · rw [hVs] at hp
    have hb : ∀ k : Fin 3, k ≠ 0 → slotCoord k p.2 ∉ band := fun k hk hm => hp.2 (Or.inr
      (mem_iUnion₂.2 ⟨k, (show ∀ k : Fin 3, k ≠ 0 → k = 1 ∨ k = 2 by decide) k hk, hm⟩))
    have hn : ∀ (k : Fin 3) t,
        (Complex.normSq (slotCoord k (slotRot k (stdTube (t, 0))).2 - 1) - 4) ^ 2 <
          (1 / 10 : ℝ) ^ 2 := fun k t => by
      rw [slotCoord_slotRot, ← Complex.sq_norm]
      norm_num [stdTube, Complex.norm_exp_ofReal_mul_I]
    refine ⟨hb, fun t => ⟨fun e => hp.2 (Or.inl (Or.inl ?_)),
      fun e => hp.2 (Or.inl (Or.inr ?_))⟩⟩
    · subst e
      exact ⟨hn 1 t, show _ + 2 - 2 - heightAt 1 _ < _ by
        linarith [(abs_le.1 (core_slot_spec 1 t).1).2]⟩
    · subst e
      exact ⟨hn 2 t, show _ < _ - 2 + 2 - heightAt 2 _ by
        linarith [(abs_le.1 (core_slot_spec 2 t).1).1]⟩
  · have h := tube_slot_spec (k := 0) hq
    simp only [slotRot, slotDir_zero, one_mul, Prod.mk.eta] at h
    obtain ⟨t1, t2, t3, t4, t5, -⟩ := h
    obtain ⟨r1, r1'⟩ := ringAt_mem 1 q.2
    obtain ⟨r2, r2'⟩ := ringAt_mem 2 q.2
    set h' := q.1 + 2 * ringAt 1 q.2 - 2 * ringAt 2 q.2 with hh'
    have hh : |h'| ≤ 5 := abs_le.2 ⟨by linarith [(abs_le.1 t2).1], by linarith [(abs_le.1 t2).2]⟩
    have hcut : heightCut C h' = 1 := by
      rw [heightCut, step_of_ge (by linarith) (by linarith [(abs_le.1 hh).1]),
        step_of_le (by linarith) (by linarith [(abs_le.1 hh).2])]
      ring
    have hne0 : ringAt 0 q.2 ≠ 0 := t3.trans_ne one_ne_zero
    have hF : sparingFactor (h', q.2) = 1 := by
      have e1 : coreAt 1 q.2 = 0 ∨ step (1 / 10) (2 / 10) (h' - 2 - heightAt 1 q.2) = 1 := by
        refine (eq_or_ne _ 0).imp_right fun hne => step_of_ge (by norm_num) ?_
        have hr := ringAt_eq_one_of_coreAt hne
        have hz : ringAt 2 q.2 = 0 := by
          by_contra hc
          linarith [circleSine_le hne0 hc, circleSine_ge hne0 (hr.trans_ne one_ne_zero)]
        have hgap := heightAt_gap (k := 0) ⟨t4, t5⟩
          (ringAt_support (k := (0 : Fin 3) + 1) (by simp [hr]))
        rw [zero_add] at hgap
        rw [hh', hr, hz]
        linarith [(abs_le.1 t1).1]
      have e2 : coreAt 2 q.2 = 0 ∨
          step (-(2 / 10)) (-(1 / 10)) (h' + 2 - heightAt 2 q.2) = 0 := by
        refine (eq_or_ne _ 0).imp_right fun hne => step_of_le (by norm_num) ?_
        have hr := ringAt_eq_one_of_coreAt hne
        have hz : ringAt 1 q.2 = 0 := by
          by_contra hc
          linarith [circleSine_ge hne0 hc, circleSine_le hne0 (hr.trans_ne one_ne_zero)]
        have hgap := heightAt_gap (k := 2) (ringAt_support (hr.trans_ne one_ne_zero))
          (show _ ∧ _ from by rw [show (2 : Fin 3) + 1 = 0 by decide]; exact ⟨t4, t5⟩)
        rw [show (2 : Fin 3) + 1 = 0 by decide] at hgap
        rw [hh', hr, hz]
        linarith [(abs_le.1 t1).2]
      rw [sparingFactor]
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> (rw [e1, e2]; ring)
    rw [hV, Real.smoothTransition.one_of_one_le le_rfl]
    simp only [hg, hcut, ringShift, t3, hF, one_mul, mul_one]
    exact Prod.ext (by rw [hh']; ring) rfl

end Clasper.RootedSlab
