/-
The plane maps of the model of a slam dunk about the holes of a rectangle.
-/
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Manifold.CapDomain
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold3.SlamDunk.Squash
import Canon.Lemmas.Port.Analysis.FibreDiffeomorph

/-!
# Plane maps about a hole

The chart of an oval about the centre of a hole, a radius that grows from above a given bound and
is the coordinate from a second one on, and the diffeomorphisms of the line and of the plane that
the model of a slam dunk about the holes of a rectangle uses.

## Main definitions

* `FieldTheoryResults.Orbifold.ovalChart η k v`: the oval with the half axes `1/2 - η`, `1/2 + η` about
  `k` as a copy of the plane.

## Main results

* `FieldTheoryResults.Orbifold.exists_ringProfile`: the radius.
* `FieldTheoryResults.Orbifold.exists_flatten`: the shear that makes a circle upright near a point.
* `FieldTheoryResults.Orbifold.exists_squeeze`: squeezing the line onto the surroundings of an interval.
* `FieldTheoryResults.Orbifold.exists_push`: translations of a disc with compact support.
* `FieldTheoryResults.Orbifold.exists_plug`: one diffeomorphism in several charts.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Complex (I)
open Knot (radialShrink radialGrow)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The point of the oval with the half axes `1/2 - η`, `1/2 + η` about `k` that has the
coordinate `v`. -/
def ovalChart (η : ℝ) (k v : ℂ) : ℂ :=
  k + ((((1 / 2 - η) * (radialShrink 1 v).re : ℝ) : ℂ) +
    (((1 / 2 + η) * (radialShrink 1 v).im : ℝ) : ℂ) * I)

variable {η : ℝ} {k v : ℂ}

/-- The first coordinate in the plane. -/
theorem ovalChart_re : (ovalChart η k v).re = k.re + (1 / 2 - η) * (radialShrink 1 v).re := by
  simp [ovalChart]

/-- The second coordinate in the plane. -/
theorem ovalChart_im : (ovalChart η k v).im = k.im + (1 / 2 + η) * (radialShrink 1 v).im := by
  simp [ovalChart]

/-- The centre. -/
theorem ovalChart_zero : ovalChart η k 0 = k := by
  simp [ovalChart]

/-- The shrunk coordinate lies in the open unit disc. -/
theorem normSq_shrink_lt (v : ℂ) : Complex.normSq (radialShrink 1 v) < 1 := by
  simpa using Knot.mul_normSq_radialShrink_lt zero_le_one v

/-- The shrunk coordinate has a first part below `1`. -/
theorem abs_shrink_re_lt (v : ℂ) : |(radialShrink 1 v).re| < 1 := by
  have h := normSq_shrink_lt v
  rw [Complex.normSq_apply] at h
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [sq_nonneg (radialShrink 1 v).im]

/-- The shrunk coordinate has a second part below `1`. -/
theorem abs_shrink_im_lt (v : ℂ) : |(radialShrink 1 v).im| < 1 := by
  have h := normSq_shrink_lt v
  rw [Complex.normSq_apply] at h
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [sq_nonneg (radialShrink 1 v).re]

/-- The chart is smooth. -/
theorem contDiff_ovalChart : ContDiff ℝ ∞ (ovalChart η k) := by
  have h : ContDiff ℝ ∞ (radialShrink 1) :=
    Knot.contDiff_radialShrink (g := fun _ : ℂ => (1 : ℝ)) contDiff_const contDiff_id
      fun _ => zero_le_one
  exact contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Complex.reCLM.contDiff.comp h))).add
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Complex.imCLM.contDiff.comp h))).mul contDiff_const))

/-- The differentials of the chart are positive. -/
theorem det_fderiv_ovalChart_pos (hη : |η| < 1 / 2) (v : ℂ) :
    0 < (fderiv ℝ (ovalChart η k) v).det := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hη
  set A' : ℂ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp
    (((1 / 2 - η) • Complex.reCLM).prod ((1 / 2 + η) • Complex.imCLM)) with hA'
  have hshr : ContDiff ℝ ∞ (radialShrink 1) :=
    Knot.contDiff_radialShrink (g := fun _ : ℂ => (1 : ℝ)) contDiff_const contDiff_id
      fun _ => zero_le_one
  have hd : HasFDerivAt (ovalChart η k) (A'.comp (fderiv ℝ (radialShrink 1) v)) v := by
    have h := (A'.hasFDerivAt.comp v (hshr.differentiable (by simp) v).hasFDerivAt).const_add k
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    apply Complex.ext <;> simp [ovalChart, hA']
  have hA : A'.det = (1 / 2 - η) * (1 / 2 + η) := by
    rw [Manifold.det_eq_complexCross]
    simp [Manifold.complexCross, hA']
  rw [hd.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine mul_pos ?_ (Knot.det_fderiv_radialShrink_pos zero_le_one v)
  rw [← ContinuousLinearMap.det, hA]
  exact mul_pos (by linarith) (by linarith)

/-- The differentials of the chart are bijective. -/
theorem bijective_fderiv_ovalChart (hη : |η| < 1 / 2) (v : ℂ) :
    Bijective (fderiv ℝ (ovalChart η k) v) :=
  (LinearMap.equivOfDetNeZero _ (det_fderiv_ovalChart_pos hη v).ne').bijective

/-- The chart about the centres `0, …, g - 1` is injective in the centre and the coordinate. -/
theorem ovalChart_injective (hη₀ : 0 ≤ η) (hη : η < 1 / 2) {i j : ℕ} {v w : ℂ}
    (h : ovalChart η i v = ovalChart η j w) : i = j ∧ v = w := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [ovalChart_re, ovalChart_im, Complex.natCast_re, Complex.natCast_im, zero_add]
    at hre him
  have hij : i = j := by
    obtain ⟨a, b⟩ := abs_lt.1 (abs_shrink_re_lt v)
    obtain ⟨c, d⟩ := abs_lt.1 (abs_shrink_re_lt w)
    have h1 : (i : ℝ) < j + 1 := by nlinarith
    have h2 : (j : ℝ) < i + 1 := by nlinarith
    have h1' : i < j + 1 := by exact_mod_cast h1
    have h2' : j < i + 1 := by exact_mod_cast h2
    omega
  subst hij
  refine ⟨rfl, Knot.radialShrink_injective zero_le_one (Complex.ext ?_ ?_)⟩
  · exact mul_left_cancel₀ (by linarith) (add_left_cancel hre)
  · exact mul_left_cancel₀ (by linarith) him

/-- Each chart is an open embedding. -/
theorem isOpenEmbedding_ovalChart (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (i : ℕ) :
    IsOpenEmbedding (ovalChart η (i : ℂ)) := by
  refine .of_continuous_injective_isOpenMap contDiff_ovalChart.continuous
    (fun v w h => (ovalChart_injective hη₀ hη h).2) ?_
  refine Manifold.isOpenMap_of_bijective_mfderiv
    (contDiff_ovalChart.contMDiff.of_le (by simp)) fun x => ?_
  rw [mfderiv_eq_fderiv]
  exact bijective_fderiv_ovalChart (abs_lt.2 ⟨by linarith, hη⟩) x

/-- The points of the open oval have a coordinate. -/
theorem exists_ovalChart_eq (hη₀ : 0 ≤ η) (hη : η < 1 / 2) {z : ℂ}
    (h : ((z.re - k.re) / (1 / 2 - η)) ^ 2 + ((z.im - k.im) / (1 / 2 + η)) ^ 2 < 1) :
    ∃ v, ovalChart η k v = z := by
  set u : ℂ := ⟨(z.re - k.re) / (1 / 2 - η), (z.im - k.im) / (1 / 2 + η)⟩ with hu
  have hu1 : Complex.normSq u < 1 := by
    rw [Complex.normSq_apply, hu]
    nlinarith [h]
  have hs : radialShrink 1 (radialGrow 1 u) = u := by
    have h0 : 0 < 1 - Complex.normSq u := by linarith
    have h1 : 1 + Complex.normSq (radialGrow 1 u) = (1 - Complex.normSq u)⁻¹ := by
      rw [radialGrow, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, one_mul, ← sq,
        inv_pow, Real.sq_sqrt h0.le]
      field_simp
      ring
    rw [radialShrink, one_mul, h1, radialGrow, one_mul, Real.sqrt_inv, inv_inv, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne', one_smul]
  refine ⟨radialGrow 1 u, Complex.ext ?_ ?_⟩
  · rw [ovalChart_re, hs, hu, mul_div_cancel₀ _ (by linarith)]
    ring
  · rw [ovalChart_im, hs, hu, mul_div_cancel₀ _ (by linarith)]
    ring

/-- The squared distance to the centre lies between those of the two half axes. -/
theorem normSq_ovalChart_sub (hη₀ : 0 ≤ η) (v : ℂ) :
    (1 / 2 - η) ^ 2 * Complex.normSq (radialShrink 1 v) ≤
        Complex.normSq (ovalChart η k v - k) ∧
      Complex.normSq (ovalChart η k v - k) ≤
        (1 / 2 + η) ^ 2 * Complex.normSq (radialShrink 1 v) := by
  set u := radialShrink 1 v
  have e : Complex.normSq (ovalChart η k v - k) =
      (1 / 2 - η) ^ 2 * u.re ^ 2 + (1 / 2 + η) ^ 2 * u.im ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ovalChart_re, ovalChart_im]
    ring
  rw [e, Complex.normSq_apply]
  constructor <;> nlinarith [mul_nonneg hη₀ (sq_nonneg u.re), mul_nonneg hη₀ (sq_nonneg u.im)]

/-- The squared norm of the shrunk coordinate grows with that of the coordinate. -/
theorem le_normSq_iff_shrink {c : ℝ} (hc : c < 1) (v : ℂ) :
    c / (1 - c) ≤ Complex.normSq v ↔ c ≤ Complex.normSq (radialShrink 1 v) := by
  have hN := Complex.normSq_nonneg v
  rw [Knot.normSq_radialShrink zero_le_one, one_mul, div_le_iff₀ (by linarith),
    le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith [h]

/-- **A radius above `l` that is the coordinate from `m` on.** -/
theorem exists_ringProfile {l m : ℝ} (hl : 0 < l) (hlm : l < m) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, l < H x) ∧ (∀ x, 0 < deriv H x) ∧
      (∀ x, m ≤ x → H x = x) ∧ H 0 < m := by
  set m₂ : ℝ := (l + m) / 2 with hm₂
  set δ : ℝ := (m₂ - l) / Real.exp m with hδ
  have hδ0 : 0 < δ := div_pos (by simp only [hm₂]; linarith) (Real.exp_pos m)
  let E : ℝ → ℝ := fun x => l + δ * Real.exp x
  let w : ℝ → ℝ := fun x => Real.smoothTransition ((x - m₂) / (m - m₂))
  have hw : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hmm : 0 < m - m₂ := by simp only [hm₂]; linarith
  refine ⟨fun x => (1 - w x) * E x + w x * x, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩
  · exact ((contDiff_const.sub hw).mul
      (contDiff_const.add (contDiff_const.mul Real.contDiff_exp))).add (hw.mul contDiff_id)
  · have h0 := Real.smoothTransition.nonneg ((x - m₂) / (m - m₂))
    have h1 := Real.smoothTransition.le_one ((x - m₂) / (m - m₂))
    have hE : l < E x := by simp only [E]; nlinarith [Real.exp_pos x]
    rcases le_or_gt x m₂ with hx | hx
    · have : w x = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hmm.le)
      simp [this, hE]
    · have hx' : l < x := by simp only [hm₂] at hx; linarith
      show l < (1 - w x) * E x + w x * x
      rcases eq_or_lt_of_le h1 with h | h
      · simp only [w, h]; linarith
      · simp only [w] at *
        nlinarith [mul_lt_mul_of_pos_left hE (sub_pos.2 h), mul_le_mul_of_nonneg_left hx'.le h0]
  · have hwd : HasDerivAt w (deriv w x) x := (hw.differentiable (by simp) x).hasDerivAt
    have hE : HasDerivAt E (δ * Real.exp x) x :=
      ((Real.hasDerivAt_exp x).const_mul δ).const_add l
    have hd : HasDerivAt (fun y => (1 - w y) * E y + w y * y)
        ((1 - w x) * (δ * Real.exp x) + w x + deriv w x * (x - E x)) x := by
      refine (((hwd.const_sub 1).mul hE).add (hwd.mul (hasDerivAt_id x))).congr_deriv ?_
      simp only [id]
      ring
    rw [hd.deriv]
    have h0 := Real.smoothTransition.nonneg ((x - m₂) / (m - m₂))
    have h1 := Real.smoothTransition.le_one ((x - m₂) / (m - m₂))
    have hpos : 0 < δ * Real.exp x := by positivity
    have hlast : 0 ≤ deriv w x * (x - E x) := by
      by_cases hx : m₂ ≤ x ∧ x ≤ m
      · refine mul_nonneg ?_ ?_
        · exact Monotone.deriv_nonneg (fun a b hab => Real.smoothTransition.monotone
            ((div_le_div_iff_of_pos_right hmm).2 (by linarith)))
        · have hb : δ * Real.exp x ≤ δ * Real.exp m :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx.2) hδ0.le
          have hδm : δ * Real.exp m = m₂ - l := div_mul_cancel₀ _ (Real.exp_ne_zero m)
          simp only [E]
          linarith [hx.1]
      · have : deriv w x = 0 := by
          rcases not_and_or.1 hx with hx | hx <;> push Not at hx
          · refine (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const x (0 : ℝ)) ?_).deriv
            filter_upwards [eventually_lt_nhds hx] with y hy
            exact Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hmm.le)
          · refine (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const x (1 : ℝ)) ?_).deriv
            filter_upwards [eventually_gt_nhds hx] with y hy
            exact Real.smoothTransition.one_of_one_le ((one_le_div hmm).2 (by linarith))
        simp [this]
    simp only [w] at *
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]; linarith
    · nlinarith [mul_pos (sub_pos.2 h) hpos]
  · have : w x = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hmm).2 (by linarith))
    simp [this]
  · have : w 0 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by simp only [hm₂]; linarith) hmm.le)
    have hδm : δ * Real.exp m = m₂ - l := div_mul_cancel₀ _ (Real.exp_ne_zero m)
    have h1 : δ * 1 ≤ δ * Real.exp m :=
      mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) hδ0.le
    simp only [this, sub_zero, one_mul, zero_mul, add_zero, E, Real.exp_zero]
    linarith

/-- **The shear that makes the circle of radius `a` upright near `a`.** -/
theorem exists_flatten {a : ℝ} (ha : 0 < a) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ κ 0 = 0 ∧
      ∀ y, |y| ≤ a / 2 → κ y = a - √(a ^ 2 - y ^ 2) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let τ : ℝ → ℝ := fun u => u * φ u
  have hτ : ∀ u, |τ u| < 1 := fun u => by
    rcases lt_or_ge |u| (3 / 4 : ℝ) with hu | hu
    · have h1 : |φ u| ≤ 1 := abs_le.2 ⟨by linarith [φ.nonneg (x := u)], φ.le_one⟩
      calc |τ u| = |u| * |φ u| := abs_mul _ _
        _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg u)
        _ < 1 := by linarith
    · have : φ u = 0 := φ.zero_of_le_dist (by simpa [dist_eq_norm] using hu)
      simp [τ, this]
  have hpos : ∀ y, 0 < a ^ 2 - (a * τ (y / a)) ^ 2 := fun y => by
    have h := (sq_lt_one_iff_abs_lt_one _).2 (hτ (y / a))
    nlinarith [mul_lt_mul_of_pos_left h (pow_pos ha 2)]
  refine ⟨fun y => a - √(a ^ 2 - (a * τ (y / a)) ^ 2), ?_, ?_, fun y hy => ?_⟩
  · exact contDiff_const.sub ((contDiff_const.sub ((contDiff_const.mul
      ((contDiff_id.div_const a).mul (φ.contDiff.comp (contDiff_id.div_const a)))).pow 2)).sqrt
        fun y => (hpos y).ne')
  · simp [τ, Real.sqrt_sq ha.le]
  · have : φ (y / a) = 1 := φ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos ha,
        div_le_iff₀ ha]
      show |y| ≤ 1 / 2 * a
      linarith)
    simp only [τ, this, mul_one]
    rw [mul_div_cancel₀ _ ha.ne']

/-- **Squeezing the line onto the surroundings of an interval.** -/
theorem exists_squeeze {A B : ℝ} (hAB : A ≤ B) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ q : ℝ ≃ₘ[ℝ] ℝ, (∀ x ∈ Icc A B, q x = x) ∧
      ∀ x ∈ Icc (A - L) (B + L), q x ∈ Icc (A - δ) (B + δ) := by
  let p : ℝ → ℝ := fun y =>
    y + L * Real.smoothTransition ((y - B) / δ) - L * Real.smoothTransition ((A - y) / δ)
  have hp : ContDiff ℝ ∞ p :=
    (contDiff_id.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))).sub
      (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)))
  have hmono : Monotone fun y => p y - y := fun x y hxy => by
    simp only [p]
    have h1 := Real.smoothTransition.monotone
      ((div_le_div_iff_of_pos_right hδ).2 (sub_le_sub_right hxy B))
    have h2 := Real.smoothTransition.monotone
      ((div_le_div_iff_of_pos_right hδ).2 (sub_le_sub_left hxy A))
    nlinarith [mul_le_mul_of_nonneg_left h1 hL, mul_le_mul_of_nonneg_left h2 hL]
  have hsm : StrictMono p := fun x y hxy => by
    have := hmono hxy.le
    simp only at this
    linarith
  have hd : ∀ y, Injective (fderiv ℝ p y) := fun y => by
    have h1 : HasDerivAt (fun z => p z - z) (deriv p y - 1) y :=
      (hp.differentiable (by simp) y).hasDerivAt.sub (hasDerivAt_id y)
    have h2 : 0 ≤ deriv p y - 1 := h1.deriv ▸ hmono.deriv_nonneg
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [fderiv_eq_deriv_mul] at hw
    exact (mul_eq_zero.1 hw).resolve_left (by linarith)
  have hbd : ∀ y, y - L ≤ p y ∧ p y ≤ y + L := fun y => by
    have a1 := Real.smoothTransition.nonneg ((y - B) / δ)
    have a2 := Real.smoothTransition.le_one ((y - B) / δ)
    have a3 := Real.smoothTransition.nonneg ((A - y) / δ)
    have a4 := Real.smoothTransition.le_one ((A - y) / δ)
    simp only [p]
    constructor <;> nlinarith
  have hsurj : Surjective p := fun c => by
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (by linarith : c - L - 1 ≤ c + L + 1)
      hp.continuous.continuousOn
      (show c ∈ Icc (p (c - L - 1)) (p (c + L + 1)) from
        ⟨by linarith [(hbd (c - L - 1)).2], by linarith [(hbd (c + L + 1)).1]⟩)
    exact ⟨y, hy⟩
  obtain ⟨Φ, hΦ⟩ := Port.exists_diffeomorph_of_bijective hp ⟨hsm.injective, hsurj⟩ hd
  have hΦ' : ∀ y, Φ y = p y := fun y => congrFun hΦ y
  have hA : p (A - δ) = A - δ - L := by
    have h1 : Real.smoothTransition ((A - δ - B) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    have h2 : Real.smoothTransition ((A - (A - δ)) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
    simp only [p, h1, h2]
    ring
  have hB : p (B + δ) = B + δ + L := by
    have h1 : Real.smoothTransition ((B + δ - B) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
    have h2 : Real.smoothTransition ((A - (B + δ)) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    simp only [p, h1, h2]
    ring
  refine ⟨Φ.symm, fun x hx => ?_, fun x hx => ?_⟩
  · have : p x = x := by
      have h1 : Real.smoothTransition ((x - B) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hδ.le)
      have h2 : Real.smoothTransition ((A - x) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hδ.le)
      simp [p, h1, h2]
    conv_lhs => rw [← this, ← hΦ']
    exact Φ.symm_apply_apply x
  · have e : p (Φ.symm x) = x := (hΦ' _).symm.trans (Φ.apply_symm_apply x)
    constructor
    · exact hsm.le_iff_le.1 (by rw [hA, e]; linarith [hx.1])
    · exact hsm.le_iff_le.1 (by rw [hB, e]; linarith [hx.2])

/-- **Translations of a disc with compact support.** -/
theorem exists_push (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ (ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (R : ℝ), (∀ z, R < ‖z‖ → ψ z = z) ∧
      (∀ z, 0 < (fderiv ℝ ψ z).det) ∧ ∀ z, ‖z‖ ≤ r → ψ z = z + c := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    e.toContinuousLinearEquiv.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne'))
  have hA : ∀ x, ‖A x‖ = r * ‖x‖ := fun x => by
    show ‖(r : ℝ) • e x‖ = _
    rw [norm_smul, Real.norm_of_nonneg hr.le, e.norm_map]
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => x + A.symm c
  have hf : ∀ x, HasFDerivAt f (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := fun x =>
    (hasFDerivAt_id x).add_const _
  obtain ⟨h, C, hC, hfix, heq⟩ :=
    Manifold.exists_compactlySupported_diffeomorph_eqOn_ball (f := f) isOpen_univ
      (subset_univ _) (contDiff_id.add contDiff_const).contDiffOn
      (add_left_injective _).injOn
      (fun x _ => by rw [(hf x).fderiv]; exact bijective_id) (by
        rw [(hf 0).fderiv]
        show 0 < LinearMap.det (LinearMap.id : _ →ₗ[ℝ] _)
        rw [LinearMap.det_id]
        exact one_pos)
  obtain ⟨ψ, hor, hψ, hout⟩ := Manifold.exists_diffeomorph_extend_ball (I := 𝓘(ℝ, ℂ)) (i := A)
    A.toDiffeomorph.isLocalDiffeomorph A.injective h hC hfix
  obtain ⟨R, hR⟩ := (hC.image A.continuous).isBounded.subset_closedBall 0
  refine ⟨ψ, R, fun z hz => hout z fun hmem => not_le.2 hz (by simpa using hR hmem),
    fun z => ?_, fun z hz => ?_⟩
  · let o : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)) :=
      (Module.finBasis ℝ ℂ).orientation
    obtain ⟨L, hL, hLo⟩ := hor (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) z
    let L' : ℂ ≃ₗ[ℝ] ℂ := L
    have h1 : _root_.Orientation.map (Fin (Module.finrank ℝ ℂ)) L' o = o :=
      (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hLo
    have h2 : (L' : ℂ →ₗ[ℝ] ℂ) = (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) := LinearMap.ext fun v => by
      rw [← mfderiv_eq_fderiv]
      exact hL v
    show 0 < LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ)
    rw [← h2]
    exact (_root_.Orientation.map_eq_iff_det_pos o L' (by simp)).1 h1
  · have hz' : A.symm z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall, dist_zero_right]
      have := hA (A.symm z)
      rw [A.apply_symm_apply] at this
      nlinarith
    have := hψ (A.symm z)
    rw [A.apply_symm_apply, heq _ hz'] at this
    rw [this]
    simp [f]

/-- **One diffeomorphism in several charts with disjoint images.** -/
theorem exists_plug {ι : Type*} (s : Finset ι) (B : ι → ℂ → ℂ) (hB : ∀ i, IsOpenEmbedding (B i))
    (hBs : ∀ i, ContDiff ℝ ∞ (B i)) (hBd : ∀ i v, Bijective (fderiv ℝ (B i) v))
    (hdisj : ∀ i j v w, B i v = B j w → i = j) (χ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {C : Set ℂ}
    (hC : IsCompact C) (hχ : ∀ v ∉ C, χ v = v) :
    ∃ β : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ i ∈ s, ∀ v, β (B i v) = B i (χ v)) ∧
      ∀ z, (∀ i ∈ s, z ∉ B i '' C) → β z = z := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Diffeomorph.refl _ _ _, by simp, fun _ _ => rfl⟩
  | insert j s hj ih =>
    obtain ⟨β, hβ, hout⟩ := ih
    obtain ⟨Φ, -, hΦ, -, hΦout⟩ := Port.exists_diffeomorph_extend (P := ℝ) (hB j)
      (hBs j).contMDiff (fun v => by rw [mfderiv_eq_fderiv]; exact hBd j v)
      (g := fun _ => χ) (χ.contMDiff.comp contMDiff_snd) (fun _ => χ.bijective)
      (fun _ v => ((χ.isLocalDiffeomorph v).mfderivToContinuousLinearEquiv (by simp)).bijective)
      hC fun _ v hv => hχ v hv
    refine ⟨β.trans (Φ 0), fun i hi v => ?_, fun z hz => ?_⟩
    · show Φ 0 (β (B i v)) = _
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [hout _ fun m hm => ?_, hΦ]
        rintro ⟨w, -, e⟩
        exact hj (hdisj _ _ _ _ e ▸ hm)
      · rw [hβ i hi', hΦout]
        rintro ⟨w, -, e⟩
        exact hj ((hdisj _ _ _ _ e).symm ▸ hi')
    · show Φ 0 (β z) = _
      rw [hout z fun i hi => hz i (Finset.mem_insert_of_mem hi),
        hΦout 0 z (hz j (Finset.mem_insert_self j s))]

end FieldTheoryResults.Orbifold

end
