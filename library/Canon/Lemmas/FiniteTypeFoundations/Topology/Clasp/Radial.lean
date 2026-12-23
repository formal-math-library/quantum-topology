/-
Pinches along the rays of a gauge.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Pinch

/-!
# Pinches along rays

For a positive homogeneous gauge on a vector space, pinching along each ray is a homeomorphism,
also when the knots depend on the ray and on a further parameter.

## Main results

* `FiniteTypeFoundations.Clasp.RadialPinch.exists_homeomorph`: the homeomorphism.
-/

open Set Topology Filter

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- The factor by which a pinch multiplies the positive number `P`. -/
def pinchFactor (a b c d P : ℝ) : ℝ :=
  1 + (c - b) * max 0 (min ((P - a) / P / (b - a)) ((d - P) / P / (d - b)))

variable {a b c d P : ℝ}

theorem pinchFactor_mul (hP : 0 < P) : pinchFactor a b c d P * P = pinch a b c d P := by
  have h : ∀ x y : ℝ, x / P / y * P = x / y := fun x y => by field_simp
  rw [pinchFactor, pinch, add_mul, one_mul, mul_assoc, max_mul_of_nonneg _ _ hP.le, zero_mul,
    min_mul_of_nonneg _ _ hP.le, h, h]

theorem abs_pinchFactor_le {δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hP : 0 ≤ P) (hb : a + δ ≤ b)
    (hb' : b ≤ d - δ) (hc : a ≤ c) (hc' : c ≤ d) :
    |pinchFactor a b c d P| ≤ 1 + (d - a) / δ := by
  have hh : max 0 (min ((P - a) / P / (b - a)) ((d - P) / P / (d - b))) ≤ 1 / δ := by
    refine max_le (by positivity) ((min_le_left _ _).trans ?_)
    have h1 : (P - a) / P ≤ 1 := by
      rcases hP.eq_or_lt with rfl | hP
      · simp
      · rw [div_le_one hP]; linarith
    calc (P - a) / P / (b - a) ≤ 1 / (b - a) := div_le_div_of_nonneg_right h1 (by linarith)
      _ ≤ 1 / δ := one_div_le_one_div_of_le hδ (by linarith)
  rw [pinchFactor]
  refine (abs_add_le _ _).trans (add_le_add (by simp) ?_)
  rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
  calc |c - b| * max 0 (min ((P - a) / P / (b - a)) ((d - P) / P / (d - b)))
      ≤ (d - a) * (1 / δ) := mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hh
        (le_max_left _ _) (by linarith)
    _ = _ := by ring

/-- A gauge with knots for pinching along its rays. -/
structure RadialPinch (E : Type*) (Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] where
  /-- The gauge. -/
  gauge : E → ℝ
  /-- The knot before. -/
  knot : E → Y → ℝ
  /-- The knot after. -/
  image : E → Y → ℝ
  /-- Up to here nothing is moved. -/
  start : ℝ
  /-- From here nothing is moved. -/
  stop : ℝ
  /-- The room between the knots and the two ends. -/
  room : ℝ
  continuous_gauge : Continuous gauge
  gauge_nonneg : ∀ v, 0 ≤ gauge v
  eq_zero_of_gauge : ∀ v, gauge v = 0 → v = 0
  gauge_smul : ∀ (k : ℝ) (v : E), 0 < k → gauge (k • v) = k * gauge v
  continuousOn_knot : ContinuousOn (fun q : E × Y => knot q.1 q.2) {q | q.1 ≠ 0}
  continuousOn_image : ContinuousOn (fun q : E × Y => image q.1 q.2) {q | q.1 ≠ 0}
  knot_smul : ∀ (k : ℝ) (v : E) (y : Y), 0 < k → knot (k • v) y = knot v y
  image_smul : ∀ (k : ℝ) (v : E) (y : Y), 0 < k → image (k • v) y = image v y
  start_nonneg : 0 ≤ start
  room_pos : 0 < room
  knot_mem : ∀ v y, knot v y ∈ Icc (start + room) (stop - room)
  image_mem : ∀ v y, image v y ∈ Icc (start + room) (stop - room)

namespace RadialPinch

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
  (R : RadialPinch E Y)

/-- The opposite pinch. -/
def reverse : RadialPinch E Y where
  __ := R
  knot := R.image
  image := R.knot
  continuousOn_knot := R.continuousOn_image
  continuousOn_image := R.continuousOn_knot
  knot_smul := R.image_smul
  image_smul := R.knot_smul
  knot_mem := R.image_mem
  image_mem := R.knot_mem

/-- The map. -/
def toFun (q : E × Y) : E × Y :=
  (pinchFactor R.start (R.knot q.1 q.2) (R.image q.1 q.2) R.stop (R.gauge q.1) • q.1, q.2)

theorem gauge_zero : R.gauge 0 = 0 := by
  have h := R.gauge_smul 2 0 two_pos
  rw [smul_zero] at h
  linarith

theorem gauge_pos {v : E} (hv : v ≠ 0) : 0 < R.gauge v :=
  (R.gauge_nonneg v).lt_of_ne fun h => hv (R.eq_zero_of_gauge v h.symm)

theorem toFun_snd (q : E × Y) : (R.toFun q).2 = q.2 := rfl

/-- The factor is positive away from zero. -/
theorem factor_pos (q : E × Y) (hq : q.1 ≠ 0) :
    0 < pinchFactor R.start (R.knot q.1 q.2) (R.image q.1 q.2) R.stop (R.gauge q.1) := by
  have hP := R.gauge_pos hq
  obtain ⟨hb, hb'⟩ := R.knot_mem q.1 q.2
  obtain ⟨hc, hc'⟩ := R.image_mem q.1 q.2
  have hr := R.room_pos
  refine pos_of_mul_pos_left ?_ hP.le
  rw [pinchFactor_mul hP]
  rcases le_or_gt (R.gauge q.1) R.start with h | h
  · rw [pinch_of_le h (by linarith)]; exact hP
  · have := strictMono_pinch (a := R.start) (b := R.knot q.1 q.2) (c := R.image q.1 q.2)
      (d := R.stop) (by linarith) (by linarith) (by linarith) (by linarith) h
    rw [pinch_of_le le_rfl (by linarith)] at this
    linarith [R.start_nonneg]

theorem gauge_toFun (q : E × Y) :
    R.gauge (R.toFun q).1 =
      pinch R.start (R.knot q.1 q.2) (R.image q.1 q.2) R.stop (R.gauge q.1) := by
  by_cases hq : q.1 = 0
  · have h := R.knot_mem q.1 q.2
    rw [pinch_of_le (by rw [hq, R.gauge_zero]; exact R.start_nonneg)
      (by linarith [h.1, R.room_pos]), toFun, hq]
    simp
  · rw [toFun, R.gauge_smul _ _ (R.factor_pos q hq), pinchFactor_mul (R.gauge_pos hq)]

theorem leftInverse (q : E × Y) : R.reverse.toFun (R.toFun q) = q := by
  by_cases hq : q.1 = 0
  · simp [toFun, reverse, hq, Prod.ext_iff]
  have hκ := R.factor_pos q hq
  have hP := R.gauge_pos hq
  have e := R.gauge_toFun q
  simp only [toFun] at e
  refine Prod.ext ?_ rfl
  simp only [toFun, reverse, R.knot_smul _ _ _ hκ, R.image_smul _ _ _ hκ, smul_smul, e]
  conv_rhs => rw [← one_smul ℝ q.1]
  congr 1
  obtain ⟨hb, hb'⟩ := R.knot_mem q.1 q.2
  obtain ⟨hc, hc'⟩ := R.image_mem q.1 q.2
  have hr := R.room_pos
  have hpos : 0 < pinch R.start (R.knot q.1 q.2) (R.image q.1 q.2) R.stop (R.gauge q.1) := by
    rw [← pinchFactor_mul hP]; exact mul_pos hκ hP
  refine mul_right_cancel₀ hP.ne' ?_
  rw [mul_assoc, pinchFactor_mul hP, pinchFactor_mul hpos, pinch_pinch (by linarith) (by linarith)
    (by linarith) (by linarith), one_mul]

theorem norm_toFun_le (q : E × Y) :
    ‖(R.toFun q).1‖ ≤ (1 + (R.stop - R.start) / R.room) * ‖q.1‖ := by
  obtain ⟨hb, hb'⟩ := R.knot_mem q.1 q.2
  obtain ⟨hc, hc'⟩ := R.image_mem q.1 q.2
  rw [toFun, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_pinchFactor_le R.room_pos R.start_nonneg
    (R.gauge_nonneg _) hb hb' (by linarith [R.room_pos]) (by linarith [R.room_pos]))
    (norm_nonneg _)

theorem continuous_toFun : Continuous R.toFun := by
  refine (continuous_iff_continuousAt.2 fun q => ?_).prodMk continuous_snd
  by_cases hq : q.1 = 0
  · rw [ContinuousAt, hq, smul_zero]
    refine squeeze_zero_norm (fun x => R.norm_toFun_le x) ?_
    have h : Tendsto (fun x : E × Y => (1 + (R.stop - R.start) / R.room) * ‖x.1‖) (𝓝 q)
        (𝓝 ((1 + (R.stop - R.start) / R.room) * ‖q.1‖)) :=
      ((continuous_const.mul continuous_fst.norm).tendsto q)
    simpa [hq] using h
  · have hopen : IsOpen {x : E × Y | x.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    have hb := R.continuousOn_knot.continuousAt (hopen.mem_nhds hq)
    have hc := R.continuousOn_image.continuousAt (hopen.mem_nhds hq)
    have hP : ContinuousAt (fun x : E × Y => R.gauge x.1) q :=
      (R.continuous_gauge.comp continuous_fst).continuousAt
    obtain ⟨hb₁, hb₂⟩ := R.knot_mem q.1 q.2
    have hr := R.room_pos
    refine ContinuousAt.smul ?_ continuous_fst.continuousAt
    exact continuousAt_const.add ((hc.sub hb).mul (continuousAt_const.max
      ((((hP.sub continuousAt_const).div hP (R.gauge_pos hq).ne').div (hb.sub continuousAt_const)
        (show R.knot q.1 q.2 - R.start ≠ 0 by linarith)).min
      (((continuousAt_const.sub hP).div hP (R.gauge_pos hq).ne').div (continuousAt_const.sub hb)
        (show R.stop - R.knot q.1 q.2 ≠ 0 by linarith)))))

/-- **Pinching along the rays is a homeomorphism.** -/
theorem exists_homeomorph : ∃ φ : E × Y ≃ₜ E × Y,
    ∀ q, φ q = R.toFun q ∧
      R.gauge (φ q).1 = pinch R.start (R.knot q.1 q.2) (R.image q.1 q.2) R.stop (R.gauge q.1) :=
  ⟨{ toFun := R.toFun
     invFun := R.reverse.toFun
     left_inv := R.leftInverse
     right_inv := R.reverse.leftInverse
     continuous_toFun := R.continuous_toFun
     continuous_invFun := R.reverse.continuous_toFun }, fun q => ⟨rfl, R.gauge_toFun q⟩⟩

theorem toFun_of_gauge_le {q : E × Y} (h : R.gauge q.1 ≤ R.start) : R.toFun q = q := by
  by_cases hq : q.1 = 0
  · simp [toFun, hq, Prod.ext_iff]
  obtain ⟨hb, hb'⟩ := R.knot_mem q.1 q.2
  have e := pinch_of_le (c := R.image q.1 q.2) (d := R.stop) h
    (show R.start < R.knot q.1 q.2 by linarith [R.room_pos])
  rw [← pinchFactor_mul (R.gauge_pos hq)] at e
  refine Prod.ext ?_ rfl
  rw [toFun, mul_eq_right₀ (R.gauge_pos hq).ne' |>.1 e, one_smul]

theorem toFun_of_le_gauge {q : E × Y} (h : R.stop ≤ R.gauge q.1) : R.toFun q = q := by
  obtain ⟨hb, hb'⟩ := R.knot_mem q.1 q.2
  have hr := R.room_pos
  have hP : 0 < R.gauge q.1 := by linarith [R.start_nonneg]
  have e := pinch_of_ge (a := R.start) (c := R.image q.1 q.2) h
    (show R.knot q.1 q.2 < R.stop by linarith)
  rw [← pinchFactor_mul hP] at e
  refine Prod.ext ?_ rfl
  rw [toFun, mul_eq_right₀ hP.ne' |>.1 e, one_smul]

theorem toFun_of_knot_eq {q : E × Y} (h : R.image q.1 q.2 = R.knot q.1 q.2) : R.toFun q = q := by
  simp [toFun, pinchFactor, h]

/-- Up to the knot the map is linear when nothing is fixed at the centre. -/
theorem toFun_of_start_zero (h0 : R.start = 0) {q : E × Y}
    (h : R.gauge q.1 ≤ R.knot q.1 q.2) :
    R.toFun q = ((R.image q.1 q.2 / R.knot q.1 q.2) • q.1, q.2) := by
  by_cases hq : q.1 = 0
  · simp [toFun, hq]
  obtain ⟨hb, hb'⟩ := R.knot_mem q.1 q.2
  have hr := R.room_pos
  have hP := R.gauge_pos hq
  refine Prod.ext ?_ rfl
  show _ • q.1 = _
  congr 1
  refine mul_right_cancel₀ hP.ne' ?_
  rw [pinchFactor_mul hP, pinch_left (by linarith) (by linarith) ⟨by rw [h0]; linarith, h⟩, h0]
  ring

end RadialPinch

end Clasp

end FiniteTypeFoundations

end
