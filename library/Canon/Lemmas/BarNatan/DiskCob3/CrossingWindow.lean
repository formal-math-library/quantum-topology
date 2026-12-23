/-
Coordinates in which the two smoothings of a crossing are made of straight lines.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.BarNatan.DiskCob3.CrossingFunction
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Straight coordinates at a crossing

There are coordinates of the plane in which one smoothing of a crossing consists of two vertical
lines, and the other one of the same lines, cut off at the height one and joined by horizontal
segments.

## Main results

* `BarNatan.DiskCob3.exists_crossingWindow`
-/

open Set Metric Topology Real

namespace BarNatan.DiskCob3

/-- A function that grows along the rays from the origin is the larger coordinate of a homeomorphism
of the plane that keeps the rays. -/
theorem exists_homeomorph_ray {N : ℂ → ℝ} (hN : Continuous N) (h0 : N 0 = 0)
    (hm : ∀ z ≠ 0, ∀ s t : ℝ, 0 ≤ s → s < t → N (s * z) < N (t * z)) (hle : ∀ z, ‖z‖ ^ 2 ≤ N z)
    (hneg : ∀ z, N (-z) = N z) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ z, ∃ c : ℝ, 0 < c ∧ h z = c * z ∧ max |(h z).re| |(h z).im| = N z) ∧
      ∀ z, h (-z) = -h z := by
  let ν : ℂ → ℝ := fun z => max |z.re| |z.im|
  have hν : Continuous ν := by fun_prop
  have hνmul : ∀ (t : ℝ) (z : ℂ), 0 ≤ t → ν (t * z) = t * ν z := fun t z ht => by
    simp only [ν, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg ht,
      mul_max_of_nonneg _ _ ht]
  have hν0 : ∀ z, ‖z‖ ≤ 2 * ν z := fun z => by
    have h1 := le_max_left |z.re| |z.im|
    have h2 := le_max_right |z.re| |z.im|
    change ‖z‖ ≤ 2 * max |z.re| |z.im|
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hνpos : ∀ z ≠ 0, 0 < ν z := fun z hz => by
    linarith [hν0 z, norm_pos_iff.2 hz]
  have hNpos : ∀ z ≠ 0, 0 < N z := fun z hz => by
    have := hm z hz 0 1 le_rfl one_pos
    rwa [Complex.ofReal_zero, zero_mul, h0, Complex.ofReal_one, one_mul] at this
  let f : ℂ → ℂ := fun z => ((N z / ν z : ℝ) : ℂ) * z
  have hf0 : f 0 = 0 := mul_zero _
  have hfν : ∀ z, ν (f z) = N z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [hf0, h0]
      simp [ν]
    · rw [hνmul _ _ (div_nonneg (hNpos z hz).le (hνpos z hz).le),
        div_mul_cancel₀ _ (hνpos z hz).ne']
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, hf0]
      refine squeeze_zero_norm (a := fun z => 2 * N z) (fun z => (hν0 _).trans_eq (by rw [hfν])) ?_
      have := (hN.tendsto 0).const_mul 2
      rwa [h0, mul_zero] at this
    · exact (Complex.continuous_ofReal.continuousAt.comp (hN.continuousAt.div hν.continuousAt
        (hνpos z hz).ne')).mul continuousAt_id
  have hinj : Function.Injective f := by
    intro z w h
    have h1 : N z = N w := by rw [← hfν z, ← hfν w, h]
    rcases eq_or_ne z 0 with rfl | hz
    · by_contra hw
      exact (hNpos w (Ne.symm hw)).ne (h0 ▸ h1)
    have hw : w ≠ 0 := by
      rintro rfl
      exact (hNpos z hz).ne' (h1.trans h0)
    have hzc := div_pos (hNpos z hz) (hνpos z hz)
    have hwc := div_pos (hNpos w hw) (hνpos w hw)
    have h2 : w = ((N z / ν z / (N w / ν w) : ℝ) : ℂ) * z := by
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hwc.ne') (h.symm.trans ?_)
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hwc.ne']
    set t : ℝ := N z / ν z / (N w / ν w) with ht
    have ht0 : 0 < t := div_pos hzc hwc
    rcases lt_trichotomy t 1 with h3 | h3 | h3
    · have := hm z hz t 1 ht0.le h3
      rw [← h2, Complex.ofReal_one, one_mul, h1] at this
      exact absurd this (lt_irrefl _)
    · rw [h2, h3, Complex.ofReal_one, one_mul]
    · have := hm z hz 1 t zero_le_one h3
      rw [← h2, Complex.ofReal_one, one_mul, h1] at this
      exact absurd this (lt_irrefl _)
  have hsurj : Function.Surjective f := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, hf0⟩
    have hw' : 0 < ‖w‖ ^ 2 := by positivity
    have hν' := hνpos w hw
    have h1 : ν w ≤ N ((1 + ν w / ‖w‖ ^ 2 : ℝ) * w) := by
      refine le_trans ?_ (hle _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      have h2 : 0 < ν w / ‖w‖ ^ 2 := by positivity
      refine (div_mul_cancel₀ _ hw'.ne').symm.le.trans (mul_le_mul_of_nonneg_right ?_ hw'.le)
      nlinarith
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (a := 0) (b := 1 + ν w / ‖w‖ ^ 2)
      (f := fun t : ℝ => N (t * w)) (by positivity) (by fun_prop) (show ν w ∈ Icc _ _ from ⟨by
        rw [Complex.ofReal_zero, zero_mul, h0]
        exact hν'.le, h1⟩)
    have h2 : N (t * w) = ν w := ht'
    have ht0 : 0 < t := ht.1.lt_of_ne fun h => hν'.ne (by
      rw [← h2, ← h, Complex.ofReal_zero, zero_mul, h0])
    refine ⟨t * w, ?_⟩
    change ((N (t * w) / ν (t * w) : ℝ) : ℂ) * (t * w) = w
    have h3 : ν w / (t * ν w) * t = 1 := by field_simp
    rw [h2, hνmul t w ht0.le, ← mul_assoc, ← Complex.ofReal_mul, h3, Complex.ofReal_one, one_mul]
  refine ⟨(IsHomeomorph.mk hc (fun U hU =>
    Complex.isOpen_image_of_continuousOn_of_injOn hU hc.continuousOn hinj.injOn)
    ⟨hinj, hsurj⟩).homeomorph, fun z => ?_, fun z => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨1, one_pos, by simpa using hf0, hfν 0⟩
    · exact ⟨_, div_pos (hNpos z hz) (hνpos z hz), rfl, hfν z⟩
  · change ((N (-z) / ν (-z) : ℝ) : ℂ) * -z = -(((N z / ν z : ℝ) : ℂ) * z)
    have h1 : ν (-z) = ν z := by simp only [ν, Complex.neg_re, Complex.neg_im, abs_neg]
    rw [hneg, h1, mul_neg]

/-- A homeomorphism of the line that takes the ends of an interval to `-1` and `1`, and a bounded
set close to the interval between. -/
theorem exists_homeomorph_interval {p q : ℝ} (h : p < q) (R : ℝ) :
    ∃ l : ℝ ≃ₜ ℝ, StrictMono l ∧ l p = -1 ∧ l q = 1 ∧ l ((p + q) / 2) = 0 ∧
      ∀ x, |x| ≤ R → |l x| < 5 / 4 := by
  let c : ℝ → ℝ := fun x => max p (min x q)
  let e : ℝ := 1 / (8 * (|R| + |p| + |q| + 1))
  have he : 0 < e := by positivity
  have hd : 0 < 2 / (q - p) := div_pos two_pos (sub_pos.2 h)
  let f : ℝ → ℝ := fun x => e * (x - c x) + (2 / (q - p) * (c x - p) - 1)
  have hpc : ∀ x, p ≤ c x := fun x => le_max_left _ _
  have hcq : ∀ x, c x ≤ q := fun x => max_le h.le (min_le_right _ _)
  have hc1 : ∀ x, 2 / (q - p) * (c x - p) ≤ 2 := fun x => by
    have h1 : 2 / (q - p) * (q - p) = 2 := div_mul_cancel₀ _ (sub_pos.2 h).ne'
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_right (hcq x) p) hd.le).trans h1.le
  have hc0 : ∀ x, 0 ≤ 2 / (q - p) * (c x - p) := fun x => mul_nonneg hd.le (sub_nonneg.2 (hpc x))
  have hf : Continuous f := by fun_prop
  have hmono : StrictMono f := by
    intro x y hxy
    have h1 : c x ≤ c y := max_le_max le_rfl (min_le_min_right _ hxy.le)
    have h2 : c y - c x ≤ y - x := by
      simp only [c]
      rcases le_total x q with h1 | h1 <;> rcases le_total y q with h2 | h2 <;>
        rcases le_total p x with h3 | h3 <;> rcases le_total p y with h4 | h4 <;>
        simp [h1, h2, h3, h4, h.le] <;> linarith
    rcases h1.eq_or_lt with h3 | h3
    · have := mul_lt_mul_of_pos_left (show x - c x < y - c y by linarith) he
      rw [← h3] at this
      simp only [f, ← h3]
      linarith
    · have := mul_le_mul_of_nonneg_left (show x - c x ≤ y - c y by linarith) he.le
      have := mul_lt_mul_of_pos_left (show c x - p < c y - p by linarith) hd
      simp only [f]
      linarith
  have htop : Filter.Tendsto f Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (f := fun x => e * x + (-(e * q) - 1)) (fun x => ?_)
      (Filter.tendsto_atTop_add_const_right _ _ (Filter.tendsto_id.const_mul_atTop he))
    have := mul_le_mul_of_nonneg_left (hcq x) he.le
    simp only [f]
    linarith [hc0 x]
  have hbot : Filter.Tendsto f Filter.atBot Filter.atBot := by
    refine Filter.tendsto_atBot_mono (f := fun x => e * x + (-(e * p) + 1)) (fun x => ?_)
      (Filter.tendsto_atBot_add_const_right _ _ (Filter.tendsto_id.const_mul_atBot he))
    have := mul_le_mul_of_nonneg_left (hpc x) he.le
    simp only [f]
    linarith [hc1 x]
  refine ⟨(hmono.orderIsoOfSurjective f (hf.surjective htop hbot)).toHomeomorph, hmono, ?_, ?_, ?_,
    fun x hx => ?_⟩
  · have : c p = p := by simp [c, h.le]
    simp [f, this]
  · have : c q = q := by simp [c, h.le]
    change e * (q - c q) + (2 / (q - p) * (c q - p) - 1) = 1
    rw [this, div_mul_cancel₀ _ (sub_pos.2 h).ne']
    ring
  · have h1 : c ((p + q) / 2) = (p + q) / 2 := by
      simp only [c]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have h2 : 2 / (q - p) * (q - p) = 2 := div_mul_cancel₀ _ (sub_pos.2 h).ne'
    change e * ((p + q) / 2 - c ((p + q) / 2)) + (2 / (q - p) * (c ((p + q) / 2) - p) - 1) = 0
    rw [h1]
    linear_combination h2 / 2
  · have h1 : e * (8 * (|R| + |p| + |q| + 1)) = 1 := one_div_mul_cancel (by positivity)
    have h2 : |x - c x| ≤ |R| + |p| + |q| + 1 := by
      have := abs_le.1 hx
      rw [abs_le]
      constructor <;> linarith [le_abs_self R, le_abs_self q, neg_abs_le p, hpc x, hcq x,
        abs_nonneg p, abs_nonneg q]
    have h3 := abs_le.1 h2
    have h4 := mul_le_mul_of_nonneg_left h3.1 he.le
    have h5 := mul_le_mul_of_nonneg_left h3.2 he.le
    change |e * (x - c x) + (2 / (q - p) * (c x - p) - 1)| < 5 / 4
    rw [abs_lt]
    constructor <;> linarith [hc0 x, hc1 x]

/-- Coordinates in which one smoothing of a crossing consists of the sides of a double cone, cut off
by vertical segments, the other one of its sides, cut off by horizontal segments, and the unit disc
is a square. -/
theorem exists_crossingCoordinates : ∃ h : ℂ ≃ₜ ℂ,
    (∀ z, crossingFun 1 z = 0 ↔ |(h z).re| = max 1 |(h z).im|) ∧
    (∀ z, crossingFun (-1) z = 0 ↔ |(h z).im| = max 1 |(h z).re|) ∧
    (∀ z, ‖z‖ ≤ 1 ↔ max |(h z).re| |(h z).im| ≤ 2) ∧
    (∀ z, ‖z‖ < 1 ↔ max |(h z).re| |(h z).im| < 2) ∧ ∀ z, h (-z) = -h z := by
  let β : ℂ → ℝ := fun z => smoothTransition (1 - 2 * ‖z‖ ^ 2)
  have hβ0 : ∀ z, 0 ≤ β z := fun z => smoothTransition.nonneg _
  have hβz : ∀ z : ℂ, 1 ≤ 2 * ‖z‖ ^ 2 → β z = 0 := fun z hz =>
    smoothTransition.zero_of_nonpos (by linarith)
  let N : ℂ → ℝ := fun z => 1 + max (|(z ^ 2).re| - β z) (2 * ‖z‖ ^ 2 - 1)
  have hN : Continuous N := by
    have : Continuous smoothTransition := smoothTransition.continuous
    fun_prop
  have h0 : N 0 = 0 := by simp [N, β, smoothTransition.one_of_one_le]
  have hle : ∀ z, 2 * ‖z‖ ^ 2 ≤ N z := fun z => by
    have := le_max_right (|(z ^ 2).re| - β z) (2 * ‖z‖ ^ 2 - 1)
    simp only [N]
    linarith
  have hm : ∀ z ≠ 0, ∀ s t : ℝ, 0 ≤ s → s < t → N (s * z) < N (t * z) := by
    intro z hz s t hs hst
    have hr : ∀ r : ℝ, |((r * z) ^ 2).re| = r ^ 2 * |(z ^ 2).re| := fun r => by
      rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, abs_mul,
        abs_of_nonneg (sq_nonneg r)]
    have hn : ∀ r : ℝ, ‖(r * z : ℂ)‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := fun r => by
      rw [norm_mul, Complex.norm_real, norm_eq_abs, mul_pow, sq_abs]
    have hz2 : 0 < ‖z‖ ^ 2 := by positivity
    have hst2 : s ^ 2 < t ^ 2 := pow_lt_pow_left₀ hst hs two_ne_zero
    have h1 : s ^ 2 * ‖z‖ ^ 2 < t ^ 2 * ‖z‖ ^ 2 := mul_lt_mul_of_pos_right hst2 hz2
    refine add_lt_add_right (max_lt ?_ (lt_max_of_lt_right ?_)) _
    · rw [hr, hr, hn]
      rcases le_or_gt (2 * (t ^ 2 * ‖z‖ ^ 2)) 1 with h2 | h2
      · refine lt_max_of_lt_left ?_
        have h3 : β (t * z) < β (s * z) := by
          refine Real.smoothTransition_lt_of_lt ?_ ?_ ?_ <;> rw [hn]
          · linarith
          · nlinarith [sq_nonneg s]
          · rw [hn]
            linarith
        have := mul_le_mul_of_nonneg_right hst2.le (abs_nonneg (z ^ 2).re)
        linarith
      · rcases (abs_nonneg (z ^ 2).re).eq_or_lt with h3 | h3
        · refine lt_max_of_lt_right ?_
          rw [← h3]
          linarith [hβ0 (s * z)]
        · refine lt_max_of_lt_left ?_
          rw [hβz (t * z) (by rw [hn]; exact h2.le)]
          linarith [hβ0 (s * z), mul_lt_mul_of_pos_right hst2 h3]
    · rw [hn, hn]
      linarith
  obtain ⟨h, hh, hneg⟩ := exists_homeomorph_ray hN h0 hm
    (fun z => by linarith [hle z, sq_nonneg ‖z‖]) fun z => by simp only [N, β, neg_sq, norm_neg]
  have key : ∀ c x y b m : ℝ, 0 < c → 0 ≤ b → (1 ≤ m → b = 0) →
      max |c * x| |c * y| = 1 + max (|x ^ 2 - y ^ 2| - b) (m - 1) →
      (x ^ 2 - y ^ 2 = b ↔ |c * x| = max 1 |c * y|) := by
    intro c x y b m hc hb hbm hmax
    have hcx : |c * x| = c * |x| := by rw [abs_mul, abs_of_pos hc]
    have hcy : |c * y| = c * |y| := by rw [abs_mul, abs_of_pos hc]
    constructor
    · intro h1
      have h2 : |y| ≤ |x| := sq_le_sq.1 (by linarith)
      have h3 : |c * y| ≤ |c * x| := by
        rw [hcx, hcy]
        exact mul_le_mul_of_nonneg_left h2 hc.le
      rw [max_eq_left h3, h1, abs_of_nonneg hb, sub_self] at hmax
      rcases le_total m 1 with h4 | h4
      · rw [max_eq_left (by linarith), add_zero] at hmax
        rw [max_eq_left (hmax ▸ h3), hmax]
      · have h5 : |x| = |y| := (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith [hbm h4])
        rw [max_eq_right (by linarith)] at hmax
        rw [hcy, ← h5, ← hcx, hmax, max_eq_right (by linarith)]
    · intro h1
      have h3 : |c * y| ≤ |c * x| := h1 ▸ le_max_right _ _
      have h2 : |y| ≤ |x| := by
        rw [hcx, hcy] at h3
        exact le_of_mul_le_mul_left h3 hc
      have h4 : 0 ≤ x ^ 2 - y ^ 2 := sub_nonneg.2 (sq_le_sq.2 h2)
      rw [max_eq_left h3, abs_of_nonneg h4] at hmax
      rcases le_total |c * y| 1 with h5 | h5
      · rw [max_eq_left h5] at h1
        have h6 : max (x ^ 2 - y ^ 2 - b) (m - 1) = 0 := by linarith
        have h7 := le_max_left (x ^ 2 - y ^ 2 - b) (m - 1)
        rcases max_choice (x ^ 2 - y ^ 2 - b) (m - 1) with h8 | h8
        · linarith
        · linarith [hbm (by linarith)]
      · rw [max_eq_right h5, hcx, hcy] at h1
        have h6 := (sq_eq_sq_iff_abs_eq_abs _ _).2 (mul_left_cancel₀ hc.ne' h1)
        rw [← hcy] at h1
        rcases max_choice (x ^ 2 - y ^ 2 - b) (m - 1) with h8 | h8
        · linarith
        · linarith [hbm (by linarith)]
  have hre : ∀ z : ℂ, (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := fun z => by
    rw [sq, Complex.mul_re]
    ring
  have hsq : ∀ z : ℂ, |(z ^ 2).re| ≤ ‖z‖ ^ 2 := fun z =>
    (Complex.abs_re_le_norm _).trans_eq (norm_pow z 2)
  refine ⟨h, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, hneg⟩
  · obtain ⟨c, hc, h1, h2⟩ := hh z
    rw [h1, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h2 ⊢
    rw [← key c z.re z.im (β z) (2 * ‖z‖ ^ 2) hc (hβ0 z) (hβz z) (by rw [h2, ← hre]),
      crossingFun, one_mul, sub_eq_zero, hre]
  · obtain ⟨c, hc, h1, h2⟩ := hh z
    rw [h1, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h2 ⊢
    rw [← key c z.im z.re (β z) (2 * ‖z‖ ^ 2) hc (hβ0 z) (hβz z) (by
      rw [max_comm, h2, abs_sub_comm, ← hre]), crossingFun, hre]
    constructor <;> intro h3 <;> linarith
  · obtain ⟨c, hc, h1, h2⟩ := hh z
    rw [h2]
    constructor <;> intro h3
    · have h4 := pow_le_one₀ (n := 2) (norm_nonneg z) h3
      have : max (|(z ^ 2).re| - β z) (2 * ‖z‖ ^ 2 - 1) ≤ 1 :=
        max_le (by linarith [hsq z, hβ0 z]) (by linarith)
      simp only [N]
      linarith
    · exact (sq_le_one_iff₀ (norm_nonneg z)).1 (by linarith [hle z])
  · obtain ⟨c, hc, h1, h2⟩ := hh z
    rw [h2]
    constructor <;> intro h3
    · have h4 := pow_lt_one₀ (norm_nonneg z) h3 two_ne_zero
      have : max (|(z ^ 2).re| - β z) (2 * ‖z‖ ^ 2 - 1) < 1 :=
        max_lt (by linarith [hsq z, hβ0 z]) (by linarith)
      simp only [N]
      linarith
    · exact (sq_lt_one_iff₀ (norm_nonneg z)).1 (by linarith [hle z])

/-- In suitable coordinates of the plane one smoothing of a crossing consists of the lines
`|re w| = 2`, and the other one of these lines without their parts between two heights `p` and `q`,
and of the segments at these heights that join the lines. -/
theorem exists_crossingWindow {a : ℝ} (ha : a ^ 2 = 1) {p q : ℝ} (hpq : p < q) (R : ℝ) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ w, |w.re| ≤ R → |w.im| ≤ R → ‖φ w‖ < 1) ∧
      (∀ w, crossingFun a (φ w) = 0 ↔ |w.re| = 2) ∧
      (∀ w, crossingFun (-a) (φ w) = 0 ↔
        |w.re| = 2 ∧ w.im ∉ Ioo p q ∨ |w.re| ≤ 2 ∧ (w.im = p ∨ w.im = q)) ∧
      φ ⟨-2, (p + q) / 2⟩ = -φ ⟨2, (p + q) / 2⟩ ∧
      ∃ A < p, ∃ B > q, ∀ w, |w.re| = 2 → (‖φ w‖ ≤ 1 ↔ w.im ∈ Icc A B) := by
  obtain ⟨h, h1, h2, h3, h4, hneg⟩ := exists_crossingCoordinates
  obtain ⟨l, hl, hl1, hl2, -, hl3⟩ := exists_homeomorph_interval (show (-2 : ℝ) < 2 by norm_num) R
  obtain ⟨k, hk, hk1, hk2, hk0, hk3⟩ := exists_homeomorph_interval hpq R
  have hM : ∀ y : ℝ, 0 < max 1 |y| := fun y => lt_max_of_lt_left one_pos
  let ψ : ℂ ≃ₜ ℂ :=
    { toFun := fun w => ⟨l w.re * max 1 |k w.im|, k w.im⟩
      invFun := fun z => ⟨l.symm (z.re / max 1 |z.im|), k.symm z.im⟩
      left_inv := fun w => by
        apply Complex.ext
        · simp [mul_div_cancel_right₀ _ (hM (k w.im)).ne']
        · simp
      right_inv := fun z => by
        apply Complex.ext
        · simp [div_mul_cancel₀ _ (hM z.im).ne']
        · simp
      continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun w : ℂ => (l w.re * max 1 |k w.im|, k w.im)) (by fun_prop)
      continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun z : ℂ => (l.symm (z.re / max 1 |z.im|), k.symm z.im))
        (((l.symm.continuous.comp (Complex.continuous_re.div (by fun_prop) fun z =>
          (hM z.im).ne'))).prodMk (by fun_prop)) }
  have habs : ∀ {l : ℝ ≃ₜ ℝ} {p q : ℝ}, l p = -1 → l q = 1 → ∀ x, |l x| = 1 ↔ x = p ∨ x = q :=
    fun {l p q} hp hq x => by
      rw [abs_eq zero_le_one, or_comm, ← hp, ← hq, l.injective.eq_iff, l.injective.eq_iff]
  have habsl : ∀ x, |l x| = 1 ↔ |x| = 2 := fun x => by
    rw [habs hl1 hl2, abs_eq zero_le_two, or_comm]
  have hle : ∀ x, |l x| ≤ 1 ↔ |x| ≤ 2 := fun x => by
    rw [abs_le, abs_le, ← hl1, ← hl2, hl.le_iff_le, hl.le_iff_le]
  have hlt : ∀ y, |k y| < 1 ↔ y ∈ Ioo p q := fun y => by
    rw [abs_lt, ← hk1, ← hk2, hk.lt_iff_lt, hk.lt_iff_lt, mem_Ioo]
  have hre : ∀ w, |(ψ w).re| = |l w.re| * max 1 |k w.im| := fun w => by
    change |l w.re * max 1 (|k w.im|)| = _
    rw [abs_mul, abs_of_pos (hM _)]
  have him : ∀ w, |(ψ w).im| = |k w.im| := fun w => rfl
  have hφ1 : ∀ w, crossingFun 1 (h.symm (ψ w)) = 0 ↔ |w.re| = 2 := fun w => by
    rw [h1, h.apply_symm_apply, hre, him, mul_eq_right₀ (hM _).ne', habsl]
  have hφ2 : ∀ w, crossingFun (-1) (h.symm (ψ w)) = 0 ↔
      |w.re| = 2 ∧ w.im ∉ Ioo p q ∨ |w.re| ≤ 2 ∧ (w.im = p ∨ w.im = q) := fun w => by
    rw [h2, h.apply_symm_apply, hre, him, ← habsl, ← hle, ← hlt, ← habs hk1 hk2, not_lt]
    constructor
    · intro h5
      have h6 : 1 ≤ |k w.im| := h5 ▸ le_max_left _ _
      rw [max_eq_right h6] at h5
      rcases h6.eq_or_lt with h7 | h7
      · rw [← h7, mul_one] at h5
        exact Or.inr ⟨max_eq_left_iff.1 h5.symm, h7.symm⟩
      · rcases max_choice 1 (|l w.re| * |k w.im|) with h8 | h8 <;> rw [h8] at h5
        · exact absurd h5 h7.ne'
        · exact Or.inl ⟨(mul_eq_right₀ (one_pos.trans h7).ne').1 h5.symm, h6⟩
    · rintro (⟨h5, h6⟩ | ⟨h5, h6⟩)
      · rw [h5, one_mul, max_eq_right h6, max_eq_right h6]
      · rw [h6, max_self, mul_one, max_eq_left h5]
  have hR : ∀ w : ℂ, |w.re| ≤ R → |w.im| ≤ R → ‖h.symm (ψ w)‖ < 1 := fun w hw hw' => by
    rw [h4, h.apply_symm_apply, hre, him]
    have h5 := hk3 _ hw'
    refine max_lt ?_ (h5.trans (by norm_num))
    have h6 : max 1 |k w.im| ≤ 5 / 4 := max_le (by norm_num) h5.le
    nlinarith [mul_le_mul (hl3 _ hw).le h6 (hM _).le (by norm_num)]
  have hAB : ∀ w : ℂ, |w.re| = 2 → (‖h.symm (ψ w)‖ ≤ 1 ↔ w.im ∈ Icc (k.symm (-2)) (k.symm 2)) :=
    fun w hw => by
    rw [h3, h.apply_symm_apply, hre, him, (habsl _).2 hw, one_mul, max_assoc, max_self, max_le_iff,
      and_iff_right one_le_two, abs_le, mem_Icc, ← hk.le_iff_le (a := k.symm (-2)),
      ← hk.le_iff_le (b := k.symm 2), k.apply_symm_apply, k.apply_symm_apply]
  have hA : k.symm (-2) < p := hk.lt_iff_lt.1 (by rw [k.apply_symm_apply, hk1]; norm_num)
  have hB : q < k.symm 2 := hk.lt_iff_lt.1 (by rw [k.apply_symm_apply, hk2]; norm_num)
  have hopp : h.symm (ψ ⟨-2, (p + q) / 2⟩) = -h.symm (ψ ⟨2, (p + q) / 2⟩) := by
    rw [h.symm_apply_eq, hneg, h.apply_symm_apply]
    refine Complex.ext ?_ ?_
    · change l (-2) * max 1 |k ((p + q) / 2)| = -(l 2 * max 1 |k ((p + q) / 2)|)
      rw [hl1, hl2, neg_one_mul, one_mul]
    · change k ((p + q) / 2) = -k ((p + q) / 2)
      rw [hk0, neg_zero]
  rcases mul_self_eq_one_iff.1 ((sq a).symm.trans ha) with rfl | rfl
  · exact ⟨ψ.trans h.symm, hR, hφ1, hφ2, hopp, _, hA, _, hB, hAB⟩
  · have hI : ∀ c z, crossingFun (-c) (Complex.I * z) = -crossingFun c z := fun c z => by
      rw [crossingFun, crossingFun, mul_pow, Complex.I_sq, norm_mul, Complex.norm_I, one_mul]
      simp
      ring
    have hn : ∀ z : ℂ, ‖Complex.I * z‖ = ‖z‖ := fun z => by rw [norm_mul, Complex.norm_I, one_mul]
    refine ⟨(ψ.trans h.symm).trans (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero),
      fun w h5 h6 => (hn _).trans_lt (hR w h5 h6), fun w => ?_, fun w => ?_, ?_, _, hA, _, hB,
      fun w hw => (congrArg (· ≤ 1) (hn _)).to_iff.trans (hAB w hw)⟩
    · exact (by rw [hI, neg_eq_zero] : crossingFun (-1) (Complex.I * h.symm (ψ w)) = 0 ↔
        crossingFun 1 (h.symm (ψ w)) = 0).trans (hφ1 w)
    · exact (by rw [hI, neg_eq_zero] : crossingFun (- -1) (Complex.I * h.symm (ψ w)) = 0 ↔
        crossingFun (-1) (h.symm (ψ w)) = 0).trans (hφ2 w)
    · exact (congrArg (Complex.I * ·) hopp).trans (mul_neg _ _)

end BarNatan.DiskCob3
