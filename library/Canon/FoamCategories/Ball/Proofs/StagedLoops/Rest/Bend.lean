/-
The bend of the plane that makes the outermost return a turned arc.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Shears
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# The bend of the plane

The plane, turned by a quarter and squeezed, is raised above the height `s / 8`, widened in
proportion to the height, and pressed flat onto the axis where the two sides `|x| = 1 + y` meet
it.  Below and above it is `(u, v) ↦ (2 u (1 + v), v)` up to a shift of the height, and on the two
sides the pressed height is an explicit profile, flat below the axis and positive above it.

## Main definitions

* `FloerLinks.Sweep.bend`: the map.
* `FloerLinks.Sweep.pressProfile`: the pressed height on the two sides.

## Main results

* `FloerLinks.Sweep.exists_planeChange_bend`: it is a change of the plane.
* `FloerLinks.Sweep.bend_low`, `FloerLinks.Sweep.bend_high`,
  `FloerLinks.Sweep.bend_side`: its values.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace FloerLinks.Sweep

open Real (smoothTransition)

/-- The height after raising: unchanged up to `s / 8`, shifted by `4 - s / 2` from `s / 4` on. -/
def riseMap (s y : ℝ) : ℝ := y + (4 - s / 2) * smoothTransition ((y - s / 8) / (s / 8))

/-- The factor of widening. -/
def widenFactor (y : ℝ) : ℝ := 2 * (1 + y * smoothTransition (4 * y + 2))

/-- The distance beyond `|x| = 1`, read smoothly. -/
def beyond (x : ℝ) : ℝ := (2 * smoothTransition (x + 1 / 2) - 1) * x - 1

/-- One up to the distance `δ`, zero from twice that. -/
def bandCut (δ v : ℝ) : ℝ := 1 - smoothTransition ((v ^ 2 - δ ^ 2) / (3 * δ ^ 2))

/-- One up to the height one half, zero from one on. -/
def heightCut (y : ℝ) : ℝ := 1 - smoothTransition (4 * y ^ 2 - 1)

/-- The height after pressing. -/
def pressMap (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 + bandCut δ (beyond p.1) * heightCut p.2 * (expNegInvGlue (beyond p.1) - beyond p.1)

/-- The pressed height on the two sides. -/
def pressProfile (δ v : ℝ) : ℝ := v + bandCut δ v * heightCut v * (expNegInvGlue v - v)

/-- The bend, in the coordinates of a drawn closure: quarter turn and squeeze by `1 / (2 A)` and
`s` about `(ℓ, b)`, rise, widening, pressing. -/
def bend (ℓ A b s δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y := riseMap s (s * (p.1 - b))
  let x := 1 / (2 * A) * (-p.2 - ℓ) * widenFactor y
  (x, pressMap δ (x, y))

variable {s δ : ℝ}

theorem contDiff_riseMap : ContDiff ℝ ∞ (riseMap s) :=
  contDiff_id.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

theorem deriv_riseMap_pos (hs : 0 < s) (hs' : s < 1) (y : ℝ) : 0 < deriv (riseMap s) y := by
  have hm : Monotone fun y => (4 - s / 2) * smoothTransition ((y - s / 8) / (s / 8)) :=
    (Real.smoothTransition.monotone.comp fun a b h => by
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)).const_mul (by linarith)
  have hd : Differentiable ℝ fun y => (4 - s / 2) * smoothTransition ((y - s / 8) / (s / 8)) :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)) : ContDiff ℝ ∞ _).differentiable (by simp)
  erw [((hasDerivAt_id y).add (hd y).hasDerivAt).deriv]
  linarith [hm.deriv_nonneg (x := y)]

theorem abs_riseMap_sub_le (hs : 0 < s) (hs' : s < 1) (y : ℝ) : |riseMap s y - y| ≤ 4 := by
  rw [riseMap, add_sub_cancel_left, abs_of_nonneg
    (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))]
  exact (mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)).trans (by linarith)

theorem riseMap_of_le (hs : 0 < s) {y : ℝ} (hy : y ≤ s / 8) : riseMap s y = y := by
  rw [riseMap, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, add_zero]

theorem riseMap_of_ge (hs : 0 < s) {y : ℝ} (hy : s / 4 ≤ y) : riseMap s y = y + (4 - s / 2) := by
  rw [riseMap, Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith)), mul_one]

theorem strictMono_riseMap (hs : 0 < s) (hs' : s < 1) : StrictMono (riseMap s) :=
  strictMono_of_deriv_pos (deriv_riseMap_pos hs hs')

theorem contDiff_widenFactor : ContDiff ℝ ∞ widenFactor :=
  contDiff_const.mul (contDiff_const.add (contDiff_id.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))))

theorem widenFactor_pos (y : ℝ) : 0 < widenFactor y := by
  have h₀ := Real.smoothTransition.nonneg (4 * y + 2)
  have h₁ := Real.smoothTransition.le_one (4 * y + 2)
  unfold widenFactor
  rcases le_or_gt y (-(1 / 2)) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · nlinarith

theorem widenFactor_of_ge {y : ℝ} (hy : -(1 / 4) ≤ y) : widenFactor y = 2 * (1 + y) := by
  rw [widenFactor, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem contDiff_beyond : ContDiff ℝ ∞ beyond :=
  (((contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const))).sub contDiff_const).mul contDiff_id).sub contDiff_const

theorem beyond_of_ge {x : ℝ} (hx : 1 / 2 ≤ |x|) : beyond x = |x| - 1 := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [beyond, Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · rw [abs_of_neg h] at hx ⊢
    rw [beyond, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

theorem beyond_le (x : ℝ) : beyond x ≤ |x| - 1 := by
  have h₀ := Real.smoothTransition.nonneg (x + 1 / 2)
  have h₁ := Real.smoothTransition.le_one (x + 1 / 2)
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, beyond]
    nlinarith
  · rw [abs_of_neg h, beyond]
    nlinarith

theorem contDiff_bandCut : ContDiff ℝ ∞ (bandCut δ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

theorem bandCut_mem (v : ℝ) : bandCut δ v ∈ Icc (0 : ℝ) 1 := by
  constructor <;> simp only [bandCut]
  · linarith [Real.smoothTransition.le_one ((v ^ 2 - δ ^ 2) / (3 * δ ^ 2))]
  · linarith [Real.smoothTransition.nonneg ((v ^ 2 - δ ^ 2) / (3 * δ ^ 2))]

theorem bandCut_of_le (hδ : 0 < δ) {v : ℝ} (hv : |v| ≤ δ) : bandCut δ v = 1 := by
  have := sq_le_sq.2 (hv.trans (le_abs_self δ))
  rw [bandCut, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]

theorem bandCut_of_ge (hδ : 0 < δ) {v : ℝ} (hv : 2 * δ ≤ |v|) : bandCut δ v = 0 := by
  have h : (2 * δ) ^ 2 ≤ v ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos (by linarith : 0 < 2 * δ)])
  rw [bandCut, Real.smoothTransition.one_of_one_le
    ((one_le_div (by positivity)).2 (by nlinarith)), sub_self]

theorem contDiff_heightCut : ContDiff ℝ ∞ heightCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const))

theorem heightCut_mem (y : ℝ) : heightCut y ∈ Icc (0 : ℝ) 1 := by
  constructor <;> simp only [heightCut]
  · linarith [Real.smoothTransition.le_one (4 * y ^ 2 - 1)]
  · linarith [Real.smoothTransition.nonneg (4 * y ^ 2 - 1)]

theorem heightCut_of_le {y : ℝ} (hy : |y| ≤ 1 / 2) : heightCut y = 1 := by
  have h : y ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  rw [heightCut, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem heightCut_of_ge {y : ℝ} (hy : 1 ≤ |y|) : heightCut y = 0 := by
  have h : (1 : ℝ) ^ 2 ≤ y ^ 2 := sq_le_sq.2 (by rwa [abs_one])
  rw [heightCut, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem exists_abs_deriv_heightCut_le : ∃ C, 0 < C ∧ ∀ y, |deriv heightCut y| ≤ C := by
  have hc : Continuous (deriv heightCut) :=
    (contDiff_infty_iff_deriv.1 contDiff_heightCut).2.continuous
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    hc.continuousOn
  refine ⟨|C| + 1, by positivity, fun y => ?_⟩
  by_cases hy : y ∈ Icc (-2 : ℝ) 2
  · linarith [hC y hy, le_abs_self C, Real.norm_eq_abs (deriv heightCut y)]
  · have hy' : 1 < |y| := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have he : heightCut =ᶠ[𝓝 y] fun _ => 0 :=
      ((continuous_abs.continuousAt).eventually_const_lt hy').mono fun z hz =>
        heightCut_of_ge hz.le
    rw [he.deriv_eq]
    simp
    positivity

theorem expNegInvGlue_le_self {v : ℝ} (hv : 0 ≤ v) : expNegInvGlue v ≤ v := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [expNegInvGlue.zero]
  simp only [expNegInvGlue, not_le.2 hv, if_false]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hv]
  linarith [Real.add_one_le_exp v⁻¹]

theorem abs_expNegInvGlue_sub_le (v : ℝ) : |expNegInvGlue v - v| ≤ |v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (expNegInvGlue_le_self h)), abs_of_nonneg h]
    linarith [expNegInvGlue.nonneg v]
  · rw [expNegInvGlue.zero_of_nonpos h.le, zero_sub, abs_neg]

theorem abs_press_le (hδ : 0 < δ) (v : ℝ) :
    |bandCut δ v * (expNegInvGlue v - v)| ≤ 2 * δ := by
  rcases le_or_gt (2 * δ) |v| with h | h
  · rw [bandCut_of_ge hδ h, zero_mul, abs_zero]
    linarith
  · rw [abs_mul, abs_of_nonneg (bandCut_mem v).1]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (bandCut_mem v).2).trans
      (abs_expNegInvGlue_sub_le v)).trans h.le

theorem contDiff_pressMap : ContDiff ℝ ∞ (pressMap δ) := by
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => beyond p.1 := contDiff_beyond.comp contDiff_fst
  exact contDiff_snd.add (((contDiff_bandCut.comp hb).mul
    (contDiff_heightCut.comp contDiff_snd)).mul ((expNegInvGlue.contDiff.comp hb).sub hb))

/-- **The bend is a change of the plane** for all narrow enough bands. -/
theorem exists_planeChange_bend :
    ∃ δ₀ > 0, ∀ ℓ A b s δ, 0 < A → 0 < s → s < 1 → 0 < δ → δ < δ₀ →
      ∃ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPlaneChange g ∧ ∀ p, g p = bend ℓ A b s δ p := by
  obtain ⟨C, hC, hCd⟩ := exists_abs_deriv_heightCut_le
  refine ⟨1 / (2 * C), by positivity, fun ℓ A b s δ hA hs hs' hδ hδ' => ?_⟩
  obtain ⟨g₁, hg₁, hv₁⟩ :=
    exists_planeChange_squeeze (α := 1 / (2 * A)) (by positivity) hs ℓ b
  obtain ⟨g₂, hg₂, hv₂⟩ := exists_planeChange_raise (F := fun p => riseMap s p.2)
    (contDiff_riseMap.comp contDiff_snd) (fun p => abs_riseMap_sub_le hs hs' p.2)
    fun x y => deriv_riseMap_pos hs hs' y
  obtain ⟨g₃, hg₃, hv₃⟩ := exists_planeChange_widen contDiff_widenFactor widenFactor_pos
  have hsmall : 2 * δ * C < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hδ'
    linarith
  obtain ⟨g₄, hg₄, hv₄⟩ := exists_planeChange_raise (F := pressMap δ) contDiff_pressMap
    (K := 2 * δ) (fun p => by
      rw [pressMap, add_sub_cancel_left, mul_right_comm, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (by rw [abs_of_nonneg (heightCut_mem _).1]; exact (heightCut_mem _).2)).trans
        (abs_press_le hδ _)) fun x y => by
    have hd : HasDerivAt (fun z => pressMap δ (x, z))
        (1 + bandCut δ (beyond x) * deriv heightCut y *
          (expNegInvGlue (beyond x) - beyond x)) y := by
      have h := (hasDerivAt_id y).add
        ((((contDiff_heightCut.differentiable (by simp)) y).hasDerivAt.const_mul
          (bandCut δ (beyond x))).mul_const (expNegInvGlue (beyond x) - beyond x))
      exact h
    rw [hd.deriv]
    have h : |bandCut δ (beyond x) * deriv heightCut y *
        (expNegInvGlue (beyond x) - beyond x)| ≤ 2 * δ * C := by
      rw [mul_right_comm, abs_mul]
      exact mul_le_mul (abs_press_le hδ _) (hCd y) (abs_nonneg _) (by linarith)
    linarith [(abs_le.1 h).1]
  refine ⟨g₁.trans (g₂.trans (g₃.trans g₄)), hg₁.trans (hg₂.trans (hg₃.trans hg₄)), fun p => ?_⟩
  simp [hv₁, hv₂, hv₃, hv₄, bend]

variable {ℓ A b : ℝ}

/-- Below the axis and between the bands the bend only widens. -/
theorem bend_low (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {p : ℝ × ℝ}
    (hlow : -(1 / 4) ≤ s * (p.1 - b)) (hneg : s * (p.1 - b) ≤ -(2 * δ))
    (hin : |1 / (2 * A) * (-p.2 - ℓ)| ≤ 1 / 2) :
    bend ℓ A b s δ p =
      (2 * (1 / (2 * A) * (-p.2 - ℓ)) * (1 + s * (p.1 - b)), s * (p.1 - b)) := by
  have hx : |2 * (1 / (2 * A) * (-p.2 - ℓ)) * (1 + s * (p.1 - b))| ≤ 1 - 2 * δ := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (by linarith : 0 ≤ 1 + s * (p.1 - b))]
    nlinarith [abs_nonneg (1 / (2 * A) * (-p.2 - ℓ))]
  simp only [bend, riseMap_of_le hs (by linarith : s * (p.1 - b) ≤ s / 8),
    widenFactor_of_ge hlow,
    show 1 / (2 * A) * (-p.2 - ℓ) * (2 * (1 + s * (p.1 - b))) =
      2 * (1 / (2 * A) * (-p.2 - ℓ)) * (1 + s * (p.1 - b)) by ring, pressMap]
  rw [bandCut_of_ge hδ]
  · simp
  · have := beyond_le (2 * (1 / (2 * A) * (-p.2 - ℓ)) * (1 + s * (p.1 - b)))
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- High up the bend widens and shifts. -/
theorem bend_high (hs : 0 < s) (hs' : s < 1) {p : ℝ × ℝ} (hhigh : s / 4 ≤ s * (p.1 - b)) :
    bend ℓ A b s δ p = (2 * (1 / (2 * A) * (-p.2 - ℓ)) * (1 + (s * (p.1 - b) + (4 - s / 2))),
      s * (p.1 - b) + (4 - s / 2)) := by
  simp only [bend, riseMap_of_ge hs hhigh,
    widenFactor_of_ge (by linarith : -(1 / 4) ≤ s * (p.1 - b) + (4 - s / 2)), pressMap]
  rw [heightCut_of_ge (by rw [abs_of_pos (by linarith)]; linarith)]
  simp
  ring

/-- On the two sides the bend follows the profile. -/
theorem bend_side (hA : A ≠ 0) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {p : ℝ × ℝ}
    (hp : -p.2 - ℓ = τ * A) (hlow : -(1 / 4) ≤ riseMap s (s * (p.1 - b))) :
    bend ℓ A b s δ p = (τ * (1 + riseMap s (s * (p.1 - b))),
      pressProfile δ (riseMap s (s * (p.1 - b)))) := by
  set v := riseMap s (s * (p.1 - b))
  have hx : 1 / (2 * A) * (-p.2 - ℓ) * widenFactor v = τ * (1 + v) := by
    rw [hp, widenFactor_of_ge hlow]
    field_simp
  have hτ' : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
  have hbey : beyond (τ * (1 + v)) = v := by
    rw [beyond_of_ge, abs_mul, hτ', abs_of_nonneg (by linarith), one_mul]
    · ring
    · rw [abs_mul, hτ', abs_of_nonneg (by linarith), one_mul]
      linarith
  show (1 / (2 * A) * (-p.2 - ℓ) * widenFactor v,
    pressMap δ (1 / (2 * A) * (-p.2 - ℓ) * widenFactor v, v)) = _
  rw [hx, pressMap, pressProfile, hbey]

theorem contDiff_pressProfile : ContDiff ℝ ∞ (pressProfile δ) :=
  contDiff_id.add ((contDiff_bandCut.mul contDiff_heightCut).mul
    (expNegInvGlue.contDiff.sub contDiff_id))

/-- The profile lies between the height and zero below the axis. -/
theorem pressProfile_of_nonpos {v : ℝ} (hv : v ≤ 0) :
    v ≤ pressProfile δ v ∧ pressProfile δ v ≤ 0 := by
  have hb := bandCut_mem (δ := δ) v
  have hh := heightCut_mem v
  have h : bandCut δ v * heightCut v ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hb.1 hh.1, mul_le_one₀ hb.2 hh.1 hh.2⟩
  rw [pressProfile, expNegInvGlue.zero_of_nonpos hv]
  constructor <;> nlinarith [h.1, h.2]

/-- The profile lies between zero and the height above the axis. -/
theorem pressProfile_of_pos {v : ℝ} (hv : 0 < v) :
    0 < pressProfile δ v ∧ pressProfile δ v ≤ v := by
  have hb := bandCut_mem (δ := δ) v
  have hh := heightCut_mem v
  have h : bandCut δ v * heightCut v ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hb.1 hh.1, mul_le_one₀ hb.2 hh.1 hh.2⟩
  have h₁ := expNegInvGlue.pos_of_pos hv
  have h₂ := expNegInvGlue_le_self hv.le
  rw [pressProfile]
  constructor
  · rcases h.2.eq_or_lt with e | e
    · rw [e]; linarith
    · nlinarith [mul_nonneg h.1 h₁.le]
  · nlinarith [h.1, h.2]

/-- Near the axis the profile is flat below. -/
theorem pressProfile_of_flat (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {v : ℝ} (hv : -δ ≤ v) (hv' : v ≤ 0) :
    pressProfile δ v = 0 := by
  rw [pressProfile, bandCut_of_le hδ (abs_le.2 ⟨hv, by linarith⟩),
    heightCut_of_le (abs_le.2 ⟨by linarith, by linarith⟩), expNegInvGlue.zero_of_nonpos hv']
  ring

/-- Above the axis the radial slope of the profile is positive. -/
theorem pressProfile_radial (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {v : ℝ} (hv : 0 < v) :
    0 < (1 + v) * deriv (pressProfile δ) v - pressProfile δ v := by
  rcases lt_or_ge (2 * δ) v with h | h
  · have he : pressProfile δ =ᶠ[𝓝 v] id := by
      filter_upwards [Ioi_mem_nhds h] with w hw
      rw [mem_Ioi] at hw
      rw [pressProfile, bandCut_of_ge hδ (hw.le.trans (le_abs_self w))]
      simp
    rw [he.deriv_eq, he.eq_of_nhds]
    simp
  · have he : pressProfile δ =ᶠ[𝓝 v]
        fun w => w + bandCut δ w * (expNegInvGlue w - w) := by
      filter_upwards [Ioo_mem_nhds hv (show v < 3 * δ by linarith)] with w hw
      rcases le_or_gt w (1 / 2) with hw2 | hw2
      · rw [pressProfile, heightCut_of_le (abs_le.2 ⟨by linarith [hw.1], hw2⟩), mul_one]
      · rw [pressProfile, bandCut_of_ge hδ
          (show 2 * δ ≤ |w| by rw [abs_of_pos (by linarith)]; linarith)]
        simp
    have hχ : deriv (bandCut δ) v ≤ 0 := by
      set e := fun w => Real.smoothTransition ((w ^ 2 - δ ^ 2) / (3 * δ ^ 2))
      have hm : MonotoneOn e (Ioi 0) := fun a ha c _ hac => by
        refine Real.smoothTransition.monotone (div_le_div_of_nonneg_right ?_ (by positivity))
        nlinarith [mem_Ioi.1 ha]
      have hd : DifferentiableAt ℝ e v :=
        (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
          : ContDiff ℝ ∞ e).differentiable (by simp) v
      rw [show bandCut δ = fun w => 1 - e w from rfl, deriv_const_sub]
      have := hm.derivWithin_nonneg (x := v)
      rw [derivWithin_of_isOpen isOpen_Ioi hv] at this
      linarith
    set f := expNegInvGlue v with hf
    set f' := expNegInvGlue v * (v ^ 2)⁻¹ with hf'
    have hd : HasDerivAt (fun w => w + bandCut δ w * (expNegInvGlue w - w))
        (1 + (deriv (bandCut δ) v * (f - v) + bandCut δ v * (f' - 1))) v :=
      (hasDerivAt_id v).add (((contDiff_bandCut.differentiable (by simp) v).hasDerivAt).mul
        ((expNegInvGlue_hasDerivAt_of_pos hv).sub (hasDerivAt_id v)))
    rw [he.deriv_eq, he.eq_of_nhds, hd.deriv]
    have hfv := expNegInvGlue_le_self hv.le
    have hfp := expNegInvGlue.pos_of_pos hv
    have hgrow : f < (1 + v) * f' := by
      have h1 : (1 : ℝ) < (1 + v) * (v ^ 2)⁻¹ := by
        rw [lt_mul_inv_iff₀ (by positivity)]
        nlinarith
      nlinarith
    obtain ⟨h0, h1⟩ := bandCut_mem (δ := δ) v
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2]
      nlinarith [mul_nonneg (neg_nonneg.2 hχ) (sub_nonneg.2 hfv)]
    · nlinarith [mul_nonneg (neg_nonneg.2 hχ) (sub_nonneg.2 hfv), mul_pos h2 (sub_pos.2 hgrow)]

end FloerLinks.Sweep
