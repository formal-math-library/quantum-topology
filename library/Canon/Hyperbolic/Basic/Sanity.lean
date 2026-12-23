import Canon.Hyperbolic.Basic
import Canon.Lemmas.Hyperbolic.HalfSpaceAux
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Canon.Lemmas.Links2.Hyperbolic.RightAngledSimplex
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Tests for the upper half-space model in coordinates
-/

namespace Hyperbolic.BasicSanity

open ComplexConjugate MeasureTheory UpperHalfSpace Filter Topology

/-! ### Points -/

/-- The point `(z, t)` of the upper half-space. -/
noncomputable def pt (z : ℂ) (t : ℝ) (ht : 0 < t) : UpperHalfSpace :=
  ⟨(z, t), ht⟩

/-- The height of a point of the upper half-space is positive. -/
theorem t_pos (p : UpperHalfSpace) : 0 < p.t :=
  p.2

/-- The `ℂ`-coordinate of the point `(z, t)`. -/
theorem pt_z (z : ℂ) (t : ℝ) (ht : 0 < t) : (pt z t ht).z = z :=
  rfl

/-- The height of the point `(z, t)`. -/
theorem pt_t (z : ℂ) (t : ℝ) (ht : 0 < t) : (pt z t ht).t = t :=
  rfl

/-- A point of the upper half-space is determined by its two coordinates. -/
theorem eq_of_z_eq_of_t_eq {p q : UpperHalfSpace} (hz : p.z = q.z) (ht : p.t = q.t) : p = q :=
  Subtype.ext (Prod.ext hz ht)

/-! ### The hyperbolic distance -/

/-- The closed formula for the hyperbolic distance of the upper half-space. -/
theorem cosh_hyperbolicDist (p q : UpperHalfSpace) :
    Real.cosh (hyperbolicDist p q) =
      1 + (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * p.t * q.t) :=
  HalfSpaceAux.cosh_rawDist p.z q.z (t_pos p) (t_pos q)

/-- The hyperbolic distance is nonnegative. -/
theorem hyperbolicDist_nonneg (p q : UpperHalfSpace) : 0 ≤ hyperbolicDist p q :=
  HalfSpaceAux.rawDist_nonneg p.z p.t q.z q.t

/-- The hyperbolic distance from a point to itself is zero. -/
theorem hyperbolicDist_self (p : UpperHalfSpace) : hyperbolicDist p p = 0 :=
  HalfSpaceAux.arsinh_self p.z p.t

/-- The hyperbolic distance is symmetric. -/
theorem hyperbolicDist_comm (p q : UpperHalfSpace) : hyperbolicDist p q = hyperbolicDist q p :=
  HalfSpaceAux.arsinh_comm p.z q.z p.t q.t

/-- The hyperbolic distance satisfies the triangle inequality. -/
theorem hyperbolicDist_triangle (p q r : UpperHalfSpace) :
    hyperbolicDist p r ≤ hyperbolicDist p q + hyperbolicDist q r :=
  HalfSpaceAux.arsinh_triangle p.z q.z r.z (t_pos p) (t_pos q) (t_pos r)

/-- Two points at hyperbolic distance zero are equal. -/
theorem eq_of_hyperbolicDist_eq_zero {p q : UpperHalfSpace} (h : hyperbolicDist p q = 0) :
    p = q :=
  eq_of_z_eq_of_t_eq (HalfSpaceAux.eq_of_arsinh_eq_zero (t_pos p) (t_pos q) h).1
    (HalfSpaceAux.eq_of_arsinh_eq_zero (t_pos p) (t_pos q) h).2

/-- Two points on a vertical line are at distance the difference of the logarithms of their
heights. -/
theorem hyperbolicDist_vertical (z : ℂ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    hyperbolicDist (pt z t ht) (pt z s hs) = |Real.log t - Real.log s| :=
  HalfSpaceAux.rawDist_vertical z ht hs

/-- The points `(0, 1)` and `(0, e)` are at hyperbolic distance one. -/
theorem hyperbolicDist_one_exp :
    hyperbolicDist (pt 0 1 one_pos) (pt 0 (Real.exp 1) (Real.exp_pos 1)) = 1 := by
  rw [hyperbolicDist_vertical, Real.log_one, Real.log_exp]
  norm_num

/-- The points `(0, 1)` and `(1, 1)`, at Euclidean distance one on the horosphere of height one,
are at hyperbolic distance `d` with `cosh d = 3 / 2`. -/
theorem cosh_hyperbolicDist_horizontal :
    Real.cosh (hyperbolicDist (pt 0 1 one_pos) (pt 1 1 one_pos)) = 3 / 2 := by
  rw [cosh_hyperbolicDist]
  simp only [pt_z, pt_t]
  norm_num

/-- Vertical lines are geodesics: the distance is additive along them. -/
theorem hyperbolicDist_vertical_add (z : ℂ) {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ ≤ t₃) :
    hyperbolicDist (pt z t₁ h₁) (pt z t₃ (h₁.trans_le (h₁₂.trans h₂₃))) =
      hyperbolicDist (pt z t₁ h₁) (pt z t₂ (h₁.trans_le h₁₂)) +
        hyperbolicDist (pt z t₂ (h₁.trans_le h₁₂)) (pt z t₃ (h₁.trans_le (h₁₂.trans h₂₃))) := by
  have h₂ : 0 < t₂ := h₁.trans_le h₁₂
  rw [hyperbolicDist_vertical, hyperbolicDist_vertical, hyperbolicDist_vertical,
    abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log h₁ (h₁₂.trans h₂₃))),
    abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log h₁ h₁₂)),
    abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log h₂ h₂₃))]
  ring

/-- A point `r` is at least as far from a point of a vertical line as the point of this line at
the height of `r`, and farther unless `r` lies on the line: the distances are equal exactly when
`r` is on the line. -/
theorem hyperbolicDist_vertical_le (z : ℂ) {a : ℝ} (ha : 0 < a) (r : UpperHalfSpace) :
    hyperbolicDist (pt z a ha) (pt z r.t (t_pos r)) ≤ hyperbolicDist (pt z a ha) r ∧
      (hyperbolicDist (pt z a ha) (pt z r.t (t_pos r)) = hyperbolicDist (pt z a ha) r ↔
        r.z = z) := by
  have ht := t_pos r
  have h0 := hyperbolicDist_nonneg (pt z a ha) (pt z r.t ht)
  have h1 := hyperbolicDist_nonneg (pt z a ha) r
  have hc : Real.cosh (hyperbolicDist (pt z a ha) r) =
      Real.cosh (hyperbolicDist (pt z a ha) (pt z r.t ht)) +
        Complex.normSq (z - r.z) / (2 * a * r.t) := by
    rw [cosh_hyperbolicDist, cosh_hyperbolicDist]
    simp only [pt_z, pt_t, sub_self, map_zero]
    field_simp
    ring
  have hn := Complex.normSq_nonneg (z - r.z)
  have hd : 0 < 2 * a * r.t := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h : Real.cosh (hyperbolicDist (pt z a ha) (pt z r.t ht)) ≤
        Real.cosh (hyperbolicDist (pt z a ha) r) := by
      rw [hc]
      exact le_add_of_nonneg_right (div_nonneg hn hd.le)
    rwa [Real.cosh_le_cosh, abs_of_nonneg h0, abs_of_nonneg h1] at h
  · intro h
    rw [h] at hc
    have h2 : Complex.normSq (z - r.z) / (2 * a * r.t) = 0 := by linarith
    have h3 : Complex.normSq (z - r.z) = 0 := by
      rcases div_eq_zero_iff.mp h2 with h | h
      · exact h
      · exact absurd h hd.ne'
    exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h3)).symm
  · intro h
    have : r = pt z r.t ht := eq_of_z_eq_of_t_eq (by rw [pt_z, h]) (by rw [pt_t])
    rw [← this]

/-- The vertical segment is the only shortest path between two points of a vertical line: for
`a ≤ b` the distances from a point `r` to `(z, a)` and to `(z, b)` add up to the distance of
these two points exactly when `r` lies on the vertical line through them, at a height between
`a` and `b`. So the vertical lines are geodesics, and a curve that leaves the line is longer. -/
theorem hyperbolicDist_add_eq_vertical_iff (z : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (r : UpperHalfSpace) :
    hyperbolicDist (pt z a ha) r + hyperbolicDist r (pt z b (ha.trans_le hab)) =
        hyperbolicDist (pt z a ha) (pt z b (ha.trans_le hab)) ↔
      r.z = z ∧ a ≤ r.t ∧ r.t ≤ b := by
  have hb : 0 < b := ha.trans_le hab
  have ht := t_pos r
  obtain ⟨hle1, heq1⟩ := hyperbolicDist_vertical_le z ha r
  obtain ⟨hle2, heq2⟩ := hyperbolicDist_vertical_le z hb r
  rw [hyperbolicDist_comm r (pt z b hb)]
  have e1 : hyperbolicDist (pt z a ha) (pt z r.t ht) = |Real.log a - Real.log r.t| :=
    hyperbolicDist_vertical z ha ht
  have e2 : hyperbolicDist (pt z b hb) (pt z r.t ht) = |Real.log b - Real.log r.t| :=
    hyperbolicDist_vertical z hb ht
  have e3 : hyperbolicDist (pt z a ha) (pt z b hb) = Real.log b - Real.log a := by
    rw [hyperbolicDist_vertical z ha hb, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha hab))]
    ring
  rw [e3]
  rw [e1] at hle1 heq1
  rw [e2] at hle2 heq2
  have k1 := le_abs_self (Real.log r.t - Real.log a)
  have k2 := le_abs_self (Real.log b - Real.log r.t)
  rw [abs_sub_comm] at k1
  constructor
  · intro h
    have hz : r.z = z := heq1.mp (by linarith)
    have g1 : |Real.log a - Real.log r.t| = Real.log r.t - Real.log a := by linarith
    have g2 : |Real.log b - Real.log r.t| = Real.log b - Real.log r.t := by linarith
    have g1' : Real.log a ≤ Real.log r.t := by
      have := abs_nonneg (Real.log a - Real.log r.t)
      linarith
    have g2' : Real.log r.t ≤ Real.log b := by
      have := abs_nonneg (Real.log b - Real.log r.t)
      linarith
    exact ⟨hz, (Real.log_le_log_iff ha ht).mp g1', (Real.log_le_log_iff ht hb).mp g2'⟩
  · rintro ⟨hz, h1, h2⟩
    rw [← heq1.mpr hz, ← heq2.mpr hz,
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha h1)),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ht h2))]
    ring

/-- The unit semicircle over the real axis, which meets the boundary plane at right angles, is a
geodesic: `s ↦ (tanh s, 1 / cosh s)` parametrises it by arc length. -/
theorem hyperbolicDist_semicircle (s u : ℝ) :
    hyperbolicDist (pt (Real.tanh s) (1 / Real.cosh s) (one_div_pos.mpr (Real.cosh_pos s)))
      (pt (Real.tanh u) (1 / Real.cosh u) (one_div_pos.mpr (Real.cosh_pos u))) = |s - u| :=
  HalfSpaceAux.rawDist_semicircle s u

/-- The hyperbolic distance is infinitesimally the Euclidean distance divided by the height, as
for the Riemannian metric `(dx² + dy² + dt²) / t²`: the quotient of the hyperbolic by the Euclidean
distance from `p` tends to `1 / t` at `p`. -/
theorem tendsto_hyperbolicDist_div (p : UpperHalfSpace) :
    Tendsto (fun q : UpperHalfSpace =>
        hyperbolicDist p q / √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2))
      (𝓝[≠] p) (𝓝 (1 / p.t)) :=
  HalfSpaceAux.tendsto_rawDist_div p

/-- Horizontal translations preserve the hyperbolic distance. -/
theorem hyperbolicDist_translate (b : ℂ) (p q : UpperHalfSpace) :
    hyperbolicDist (pt (p.z + b) p.t (t_pos p)) (pt (q.z + b) q.t (t_pos q)) =
      hyperbolicDist p q := by
  simp only [hyperbolicDist, pt_z, pt_t, add_sub_add_right_eq_sub]

/-- The similarities `(z, t) ↦ (a z, |a| t)` with `a ≠ 0`, composed of a rotation about the
vertical line over `0` and a homothety, preserve the hyperbolic distance. -/
theorem hyperbolicDist_similarity {a : ℂ} (ha : a ≠ 0) (p q : UpperHalfSpace) :
    hyperbolicDist (pt (a * p.z) (‖a‖ * p.t) (mul_pos (norm_pos_iff.mpr ha) (t_pos p)))
      (pt (a * q.z) (‖a‖ * q.t) (mul_pos (norm_pos_iff.mpr ha) (t_pos q))) =
      hyperbolicDist p q := by
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hp := t_pos p
  have hq := t_pos q
  have h := Complex.normSq_nonneg (p.z - q.z)
  simp only [hyperbolicDist, pt_z, pt_t]
  rw [HalfSpaceAux.sqrt_div_two_sqrt _ (mul_pos hr hp) (mul_pos hr hq),
    HalfSpaceAux.sqrt_div_two_sqrt _ hp hq]
  congr 4
  rw [← mul_sub, ← mul_sub, Complex.normSq_mul, Complex.normSq_eq_norm_sq a]
  field_simp

/-- The reflection `(z, t) ↦ (conj z, t)` in the vertical plane over the real axis preserves the
hyperbolic distance. -/
theorem hyperbolicDist_reflection (p q : UpperHalfSpace) :
    hyperbolicDist (pt (conj p.z) p.t (t_pos p)) (pt (conj q.z) q.t (t_pos q)) =
      hyperbolicDist p q := by
  simp only [hyperbolicDist, pt_z, pt_t]
  rw [← map_sub, Complex.normSq_conj]

/-- The inversion `(z, t) ↦ (z, t) / (|z|² + t²)` in the unit sphere, the reflection in the
hemisphere over the unit circle, preserves the hyperbolic distance. -/
theorem hyperbolicDist_inversion (p q : UpperHalfSpace) :
    hyperbolicDist
        (pt (p.z / ((Complex.normSq p.z + p.t ^ 2 : ℝ) : ℂ)) (p.t / (Complex.normSq p.z + p.t ^ 2))
          (div_pos (t_pos p) (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
            (pow_pos (t_pos p) 2))))
        (pt (q.z / ((Complex.normSq q.z + q.t ^ 2 : ℝ) : ℂ)) (q.t / (Complex.normSq q.z + q.t ^ 2))
          (div_pos (t_pos q) (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
            (pow_pos (t_pos q) 2)))) =
      hyperbolicDist p q := by
  have h := HalfSpaceAux.mob_dist (a := 0) (b := -1) (c := 1) (d := 0) (by ring)
    (-conj p.z) (-conj q.z) (t_pos p) (t_pos q)
  have e1 : ∀ (z : ℂ) (t : ℝ), HalfSpaceAux.mobZ 0 (-1) 1 0 (-conj z) t =
      z / ((Complex.normSq z + t ^ 2 : ℝ) : ℂ) := fun z t => by
    simp [HalfSpaceAux.mobZ]
  have e2 : ∀ (z : ℂ) (t : ℝ), HalfSpaceAux.mobT 1 0 (-conj z) t =
      t / (Complex.normSq z + t ^ 2) := fun z t => by
    simp [HalfSpaceAux.mobT]
  have e3 : Complex.normSq (-conj p.z - -conj q.z) = Complex.normSq (p.z - q.z) := by
    rw [← neg_sub', Complex.normSq_neg, ← map_sub, Complex.normSq_conj]
  rw [e1, e1, e2, e2, e3] at h
  exact h

/-- On the vertical half-plane over the real axis the hyperbolic distance of the upper half-space
is the hyperbolic distance of Mathlib's upper half-plane `ℍ`, where the point `x + i t` of `ℍ`
corresponds to `(x, t)`. -/
theorem hyperbolicDist_upperHalfPlane (w w' : UpperHalfPlane) :
    hyperbolicDist (pt (w.re : ℂ) w.im w.im_pos) (pt (w'.re : ℂ) w'.im w'.im_pos) = dist w w' := by
  rw [UpperHalfPlane.dist_eq, hyperbolicDist]
  have h : Complex.normSq ((pt (w.re : ℂ) w.im w.im_pos).z - (pt (w'.re : ℂ) w'.im w'.im_pos).z) +
      ((pt (w.re : ℂ) w.im w.im_pos).t - (pt (w'.re : ℂ) w'.im w'.im_pos).t) ^ 2 =
      dist (w : ℂ) w' ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [pt_z, pt_t]
    ring
  rw [h, Real.sqrt_sq dist_nonneg]
  rfl

/-! ### The hyperbolic volume -/

/-- The `volume` of the upper half-space is the hyperbolic volume. -/
theorem volume_eq_hyperbolicVolume : (volume : Measure UpperHalfSpace) = hyperbolicVolume :=
  rfl

/-- The region over a measurable set `A` of the boundary plane between the heights `a` and `b` has
hyperbolic volume `area(A) (1 / (2 a²) - 1 / (2 b²))`. -/
theorem hyperbolicVolume_slab {A : Set ℂ} (hA : MeasurableSet A) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    hyperbolicVolume {p | p.z ∈ A ∧ a ≤ p.t ∧ p.t ≤ b} =
      volume A * ENNReal.ofReal (1 / (2 * a ^ 2) - 1 / (2 * b ^ 2)) := by
  have h := HalfSpaceAux.comap_withDensity_prod
    (f := fun t => ENNReal.ofReal (1 / t ^ 3))
    (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const 3)))
    hA (measurableSet_Icc (a := a) (b := b)) (fun t ht => ha.trans_le ht.1)
  have e : (1 / (2 * a ^ 2) - 1 / (2 * b ^ 2) : ℝ) =
      1 / ((((1 : ℕ) : ℝ) + 1) * a ^ (1 + 1)) - 1 / ((((1 : ℕ) : ℝ) + 1) * b ^ (1 + 1)) := by
    norm_num
  rw [e, ← HalfSpaceAux.lintegral_Icc_one_div_pow 1 ha hab]
  exact h

/-- A cusp: the region over a measurable set `A` of the boundary plane above height one has
hyperbolic volume half the area of `A`. -/
theorem hyperbolicVolume_cusp {A : Set ℂ} (hA : MeasurableSet A) :
    hyperbolicVolume {p | p.z ∈ A ∧ 1 ≤ p.t} = volume A / 2 := by
  have h := HalfSpaceAux.comap_withDensity_prod
    (f := fun t => ENNReal.ofReal (1 / t ^ 3))
    (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const 3)))
    hA (measurableSet_Ici (a := (1 : ℝ))) (fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos ht))
  have e : ∫⁻ t in Set.Ici (1 : ℝ), ENNReal.ofReal (1 / t ^ 3) = 2⁻¹ := by
    rw [HalfSpaceAux.lintegral_Ici_one_div_pow 1 one_pos]
    norm_num
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [ENNReal.div_eq_inv_mul, mul_comm, ← e]
  exact h

/-- The region over the unit disc above height one has hyperbolic volume `π / 2`. -/
theorem hyperbolicVolume_cusp_disc :
    hyperbolicVolume {p | p.z ∈ Metric.ball (0 : ℂ) 1 ∧ 1 ≤ p.t} =
      ENNReal.ofReal (Real.pi / 2) := by
  rw [hyperbolicVolume_cusp measurableSet_ball, Complex.volume_ball,
    ENNReal.ofReal_div_of_pos two_pos, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  simp

/-- A chimney: the region over a measurable set `T` of the boundary plane on or above the graph
of a measurable function `h`, positive on `T`, has hyperbolic volume the integral of
`1 / (2 h²)` over `T`. -/
theorem hyperbolicVolume_chimney {T : Set ℂ} (hT : MeasurableSet T) {h : ℂ → ℝ}
    (hh : Measurable h) (hpos : ∀ w ∈ T, 0 < h w) :
    hyperbolicVolume {p | p.z ∈ T ∧ h p.z ≤ p.t} =
      ∫⁻ w in T, ENNReal.ofReal (1 / (2 * h w ^ 2)) := by
  have hE : MeasurableSet {q : ℂ × ℝ | q.1 ∈ T ∧ h q.1 ≤ q.2} :=
    (measurable_fst hT).inter (measurableSet_le (hh.comp measurable_fst) measurable_snd)
  have himg : (Subtype.val : UpperHalfSpace → ℂ × ℝ) ''
      {p : UpperHalfSpace | p.z ∈ T ∧ h p.z ≤ p.t} = {q : ℂ × ℝ | q.1 ∈ T ∧ h q.1 ≤ q.2} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      exact ⟨⟨q, (hpos _ hq.1).trans_le hq.2⟩, hq, rfl⟩
  have hf : Measurable fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 3))
  have key : hyperbolicVolume {p | p.z ∈ T ∧ h p.z ≤ p.t} =
      ((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3))
        {q : ℂ × ℝ | q.1 ∈ T ∧ h q.1 ≤ q.2} :=
    (HalfSpaceAux.measurableEmbedding_val.comap_apply _ _).trans (congrArg _ himg)
  rw [key, withDensity_apply _ hE, Measure.volume_eq_prod, ← lintegral_indicator hE,
    lintegral_prod _ (hf.indicator hE).aemeasurable, ← lintegral_indicator hT]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ T
  · rw [Set.indicator_of_mem hw]
    have e : (fun t : ℝ => Set.indicator {q : ℂ × ℝ | q.1 ∈ T ∧ h q.1 ≤ q.2}
        (fun q => ENNReal.ofReal (1 / q.2 ^ 3)) (w, t)) =
        Set.indicator (Set.Ici (h w)) fun t => ENNReal.ofReal (1 / t ^ 3) := by
      funext t
      by_cases ht : h w ≤ t
      · rw [Set.indicator_of_mem (show (w, t) ∈ {q : ℂ × ℝ | q.1 ∈ T ∧ h q.1 ≤ q.2} from ⟨hw, ht⟩),
          Set.indicator_of_mem (show t ∈ Set.Ici (h w) from ht)]
      · rw [Set.indicator_of_notMem (fun hq : (w, t) ∈ {q : ℂ × ℝ | q.1 ∈ T ∧ h q.1 ≤ q.2} =>
          ht hq.2), Set.indicator_of_notMem (fun hq : t ∈ Set.Ici (h w) => ht hq)]
    rw [e, lintegral_indicator measurableSet_Ici,
      HalfSpaceAux.lintegral_Ici_one_div_pow 1 (hpos w hw)]
    norm_num
  · rw [Set.indicator_of_notMem hw]
    have e : (fun t : ℝ => Set.indicator {q : ℂ × ℝ | q.1 ∈ T ∧ h q.1 ≤ q.2}
        (fun q => ENNReal.ofReal (1 / q.2 ^ 3)) (w, t)) = fun _ => 0 := by
      funext t
      exact Set.indicator_of_notMem (fun hq : (w, t) ∈ {q : ℂ × ℝ | q.1 ∈ T ∧ h q.1 ≤ q.2} =>
        hw hq.1) _
    rw [e, lintegral_zero]

/-- The region over a measurable subset `T` of the open unit disc that lies on or above the unit
hemisphere has hyperbolic volume the integral of `1 / (2 (1 - |w|²))` over `T`. -/
theorem hyperbolicVolume_above_hemisphere {T : Set ℂ} (hT : MeasurableSet T)
    (h1 : T ⊆ Metric.ball 0 1) :
    hyperbolicVolume {p | p.z ∈ T ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2} =
      ∫⁻ w in T, ENNReal.ofReal (1 / (2 * (1 - Complex.normSq w))) := by
  have hlt : ∀ w ∈ T, 0 < 1 - Complex.normSq w := fun w hw => by
    have h := h1 hw
    rw [mem_ball_zero_iff] at h
    have h2 : Complex.normSq w < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    linarith
  have hset : {p : UpperHalfSpace | p.z ∈ T ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2} =
      {p | p.z ∈ T ∧ √(1 - Complex.normSq p.z) ≤ p.t} := by
    ext p
    refine and_congr_right fun _ => ?_
    have hp : (0 : ℝ) ≤ p.t := p.2.le
    rw [Real.sqrt_le_left hp]
    constructor <;> intro h <;> linarith
  have hm : Measurable fun w : ℂ => √(1 - Complex.normSq w) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub Complex.continuous_normSq.measurable)
  rw [hset, hyperbolicVolume_chimney hT hm fun w hw => Real.sqrt_pos.mpr (hlt w hw)]
  refine setLIntegral_congr_fun hT fun w hw => ?_
  rw [Real.sq_sqrt (hlt w hw).le]

/-- **Lobachevsky's simplex:** the part above the unit hemisphere and over a right-angled triangle
with the angle `α` at the origin and the leg `cos γ` has the volume
`¼ (Λ(α + γ) + Λ(α - γ) + 2 Λ(π/2 - α))`. -/
theorem hyperbolicVolume_rightAngledSimplex {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ)
    (hγ : γ < Real.pi / 2) :
    hyperbolicVolume {p | (0 ≤ p.z.re ∧ p.z.re ≤ Real.cos γ) ∧
        (0 ≤ p.z.im ∧ p.z.im ≤ p.z.re * Real.tan α) ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2} =
      ENNReal.ofReal (1 / 4 * (lobachevsky (α + γ) + lobachevsky (α - γ) +
        2 * lobachevsky (Real.pi / 2 - α))) := by
  rw [← volume_eq_hyperbolicVolume]
  exact Published2.Hyperbolic.volume_rightAngledSimplex hα hαγ hγ

/-- Hyperbolic space has infinite volume. -/
theorem hyperbolicVolume_univ : hyperbolicVolume Set.univ = ⊤ := by
  refine top_unique ?_
  have h := hyperbolicVolume_cusp (A := Set.univ) MeasurableSet.univ
  rw [MeasureTheory.measure_univ_of_isAddLeftInvariant] at h
  calc (⊤ : ENNReal) = ⊤ / 2 := (ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top).symm
    _ = hyperbolicVolume {p | p.z ∈ Set.univ ∧ 1 ≤ p.t} := h.symm
    _ ≤ hyperbolicVolume Set.univ := measure_mono (Set.subset_univ _)

/-- Horizontal translations preserve the hyperbolic volume. -/
theorem hyperbolicVolume_image_translate (b : ℂ) (S : Set UpperHalfSpace) :
    hyperbolicVolume ((fun p => pt (p.z + b) p.t (t_pos p)) '' S) = hyperbolicVolume S :=
  HalfSpaceAux.comap_withDensity_image_add b S

/-- The homotheties `(z, t) ↦ (r z, r t)` with `r > 0` preserve the hyperbolic volume. -/
theorem hyperbolicVolume_image_dilate {r : ℝ} (hr : 0 < r) (S : Set UpperHalfSpace) :
    hyperbolicVolume ((fun p => pt (r * p.z) (r * p.t) (mul_pos hr (t_pos p))) '' S) =
      hyperbolicVolume S :=
  HalfSpaceAux.comap_withDensity_image_smul hr S

/-- The hyperbolic volume is determined by the hyperbolic distance: a map that preserves the
hyperbolic distances between the points of a set `A` carries `A` to a set of the same hyperbolic
volume. In particular every isometry preserves the hyperbolic volume. -/
theorem hyperbolicVolume_image_of_hyperbolicDist_eq {A : Set UpperHalfSpace}
    {f : UpperHalfSpace → UpperHalfSpace}
    (hf : ∀ x ∈ A, ∀ y ∈ A, hyperbolicDist (f x) (f y) = hyperbolicDist x y) :
    hyperbolicVolume (f '' A) = hyperbolicVolume A :=
  UpperHalfSpace.volume_image_of_dist_eq hf

end Hyperbolic.BasicSanity
