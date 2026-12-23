/-
The triangles at the tops of a slide on the pants.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopHole
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopRegion
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandDirections
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandFrontier

/-!
# The triangles at the tops on the pants

In the band round a hole, turned by a half turn, the core, the slid circle and a small translate
bound the strand triangle with its first vertex at the upper crossing of core and slid circle and
its last at the top crossing of core and translate.  It lies in the skeleton, meets the axis only
between the left ends of the translate and of the slid circle, and misses a point of the band
inside the translate and outside the two other circles.  Its first vertex is above the axis, and
off the core and either of the two other circles it reaches its frontier.

## Main results

* `FloerAnalysis.HS.SlideBase.exists_pantsTopRegion`: the regions on the pants.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer Manifold3
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- Within an eighth of a unit of the radius the height is at most a quarter. -/
theorem abs_roundHeight_le {R δ ρ : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (h : |ρ - R| ≤ δ / 8) :
    |roundHeight R δ ρ| ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hρ : 0 < ρ := by linarith
  rw [roundHeight, abs_div, abs_of_pos (show 0 < 2 * ρ * δ by positivity),
    div_le_iff₀ (by positivity), sq_sub_sq, abs_mul, abs_of_pos (show 0 < ρ + R from add_pos hρ
        (hδ.trans_le hR))]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ρ + R by linarith)]

/-- A circle shifted to the right of the middle one has in the turned band positive height above
one cosine of the angle and negative height below it. -/
theorem exists_turnedHeight_sign {k R δ p q : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hp : p < k)
    (h : k - R < p) (h' : k + R < q) :
    ∃ c, ∀ t, (0 < turnedHeight k R δ p q t ↔ c < Real.cos t) ∧
      (turnedHeight k R δ p q t < 0 ↔ Real.cos t < c) := by
  have hq : k < q := (sub_le_iff_le_add.1 (h.le.trans hp.le)).trans_lt h'
  obtain ⟨c₀, -, -, hiff⟩ := exists_rayRadius_lt_iff (k := k) hp
    (show k < k + R from sub_lt_iff_lt_add.1 (h.le.trans_lt hp)) h h'
  simp only [rayRadius_centred hR] at hiff
  refine ⟨-c₀, fun t => ?_⟩
  obtain ⟨h1, h2⟩ := hiff (-Real.cos t)
    ⟨by linarith [Real.cos_le_one t], neg_le.2 (Real.neg_one_le_cos t)⟩
  have h0 : roundHeight R δ R = 0 := by simp [roundHeight]
  have hρ := rayRadius_pos hp hq (-Real.cos t)
  rw [neg_lt, lt_neg, ← h1, ← h2, turnedHeight, neg_pos, neg_lt_zero, ← h0,
    roundHeight_lt_iff hR hδ hρ hR, roundHeight_lt_iff hR hδ hR hρ]
  exact ⟨Iff.rfl, Iff.rfl⟩

namespace IsHole

variable {B} {l : Fin D.d} {a b o p q η : ℝ}

/-- The position of the circles, in the ends of the model. -/
theorem position (H : B.IsHole l a b o p q) (hη : η ∈ Ioc 0 (1 / 16)) :
    RoundPosition ((a + b) / 2) ((b - a) / 2) B.δ p q (B.modelLeft η 3 l)
      (B.modelRight η 3 l) := by
  rw [(H.model_three η).1, (H.model_three η).2]
  exact H.roundPosition hη

/-- The ends of a translate are within an eighth of a unit of those of the core. -/
theorem translate_bounds (H : B.IsHole l a b o p q) (hη : η ∈ Ioc 0 (1 / 16)) :
    a < B.modelLeft η 3 l ∧ B.modelLeft η 3 l ≤ a + B.δ / 16 ∧
      b < B.modelRight η 3 l ∧ B.modelRight η 3 l ≤ b + B.δ / 8 := by
  have hx := mul_pos hη.1 B.δ_pos
  have hxle := mul_le_mul_of_nonneg_right hη.2 B.δ_pos.le
  have hR := H.radius_pos
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ :=
    translate_ends_offset (show a < b by linarith) H.offset_nonneg H.offset_lt hx
  rw [(H.model_three η).1, (H.model_three η).2]
  exact ⟨t1, by linarith, by linarith, by linarith⟩

/-- The turned band in the coordinates of the disc. -/
theorem flip_shell_eq (H : B.IsHole l a b o p q) {z : ℝ × ℝ} (hz : |z.2| ≤ 1) :
    flipBand (B.shell l) z =
        B.chart (roundPoint ((a + b) / 2) ((b - a) / 2) B.δ (z.1 + π, -z.2)) ∧
      roundPoint ((a + b) / 2) ((b - a) / 2) B.δ (z.1 + π, -z.2) ∈ B.window :=
  ⟨by rw [flipBand, H.shell_eq, roundBand,
      heightClamp_of_abs_le (show |(z.1 + π, -z.2).2| ≤ 1 by simpa using hz)],
    H.window _ _ (by rw [abs_neg]; exact hz.trans one_le_two)⟩

/-- The point of the turned band at a point of the disc. -/
theorem eq_roundPoint_of_chart (H : B.IsHole l a b o p q) {z : ℂ} {t y : ℝ} (hz : z ∈ B.window)
    (hy : |y| ≤ 1 / 4) (he : B.chart z = flipBand (B.shell l) (t, y)) :
    z = roundPoint ((a + b) / 2) ((b - a) / 2) B.δ (t + π, -y) := by
  obtain ⟨e, hw⟩ := H.flip_shell_eq (z := (t, y)) (by simp only; linarith)
  exact B.isDisc.injOn (B.window_subset hz) (B.window_subset hw) (he.trans e)

/-- The height of the slid circle is at most a quarter, that of a translate at least minus one. -/
theorem heights (H : B.IsHole l a b o p q) (hη : η ∈ Ioc 0 (1 / 16)) (t : ℝ) :
    turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ p q t ≤ 1 / 4 ∧
      -(1 / 4) ≤ turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ (B.modelLeft η 3 l)
        (B.modelRight η 3 l) t := by
  have hδ := B.δ_pos
  have hR := H.radius_pos
  obtain ⟨hp', hp, hq', hq⟩ := (H.position hη).lt_centre
  obtain ⟨t1, t2, t3, t4⟩ := H.translate_bounds hη
  have := H.slid_left
  have := H.slid_right
  have := H.lt_radius
  set k := (a + b) / 2 with hk
  set R := (b - a) / 2 with hRdef
  have hkl : k - R = a := by rw [hk, hRdef]; ring
  have hkr : k + R = b := by rw [hk, hRdef]; ring
  have hcos : -Real.cos t ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.cos_le_one t], by linarith [Real.neg_one_le_cos t]⟩
  constructor
  · have hR8 : R - B.δ / 8 ≤ rayRadius k p q (-Real.cos t) :=
      le_trans (le_min (by linarith) (by linarith)) (rayRadius_mem hp hq hcos).1
    have hle : roundHeight R B.δ (R - B.δ / 8) ≤
        roundHeight R B.δ (rayRadius k p q (-Real.cos t)) :=
      le_of_not_gt fun hlt => absurd
        ((roundHeight_lt_iff hR hδ (rayRadius_pos hp hq _) (by linarith)).1 hlt) hR8.not_gt
    have := abs_le.1 (abs_roundHeight_le hδ (R := R) (ρ := R - B.δ / 8) (by linarith)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]))
    show -roundHeight R B.δ _ ≤ _
    linarith [this.1]
  · obtain ⟨hlo, hhi⟩ := rayRadius_mem hp' hq' hcos
    have h8 : |rayRadius k (B.modelLeft η 3 l) (B.modelRight η 3 l) (-Real.cos t) - R| ≤
        B.δ / 8 := by
      rw [abs_le]
      constructor
      · rcases min_le_iff.1 hlo with e | e <;> linarith
      · rcases le_max_iff.1 hhi with e | e <;> linarith
    have := abs_le.1 (abs_roundHeight_le hδ (by linarith) h8)
    show _ ≤ -roundHeight R B.δ _
    exact neg_le_neg this.2

/-- The points of the strand region have height at most a quarter. -/
theorem strandRegion_spec (H : B.IsHole l a b o p q) (hη : η ∈ Ioc 0 (1 / 16)) {L m L' : ℝ}
    {x : D.Surface}
    (hx : x ∈ strandRegion (flipBand (B.shell l)) L m L'
      (turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ p q)
      (turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ (B.modelLeft η 3 l) (B.modelRight η 3 l))) :
    ∃ t y, x = flipBand (B.shell l) (t, y) ∧ t ∈ Icc L L' ∧
      strandFloor m (turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ (B.modelLeft η 3 l)
        (B.modelRight η 3 l)) t ≤ y ∧
      y ≤ turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ p q t ∧ |y| ≤ 1 / 4 := by
  obtain ⟨⟨t, y⟩, ⟨ht, h1, h2⟩, rfl⟩ := hx
  refine ⟨t, y, rfl, ht, h1, h2, abs_le.2 ⟨le_trans ?_ h1, h2.trans (H.heights hη t).1⟩⟩
  simp only [strandFloor]
  split_ifs
  exacts [by norm_num, (H.heights hη t).2]

/-- **The last vertex.**  Where the translate crosses the core above the axis is the top
crossing. -/
theorem flip_shell_eq_top (H : B.IsHole l a b o p q) (hη : η ∈ Ioc 0 (1 / 16)) {m : ℝ}
    (hm : m ∈ Ioo (-π) 0)
    (hzero : turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ (B.modelLeft η 3 l)
      (B.modelRight η 3 l) m = 0) :
    flipBand (B.shell l) (m, 0) = topPoint B.band 0 (0, η) l := by
  have hδ := B.δ_pos
  have hR := H.radius_pos
  obtain ⟨hp', -, hq', -⟩ := (H.position hη).lt_centre
  have hx := mul_pos hη.1 hδ
  rw [(H.flip_shell_eq (z := (m, 0)) (by simp)).1, H.topPoint_eq η hη.1]
  refine congrArg B.chart ?_
  have hr0 : roundRadius ((b - a) / 2) B.δ 0 = (b - a) / 2 := by
    simp [roundRadius, Real.sqrt_sq hR.le]
  have hcirc : rayRadius ((a + b) / 2) (B.modelLeft η 3 l) (B.modelRight η 3 l) (-Real.cos m) =
      (b - a) / 2 := by
    have hz : roundHeight ((b - a) / 2) B.δ (rayRadius ((a + b) / 2) (B.modelLeft η 3 l)
        (B.modelRight η 3 l) (-Real.cos m)) = 0 := by
      simpa [turnedHeight] using hzero
    have := roundRadius_roundHeight hR hδ (rayRadius_pos hp' hq' (-Real.cos m))
    rwa [hz, hr0, eq_comm] at this
  have hsp := rayRadius_spec (k := (a + b) / 2) hp'.le hq'.le (-Real.cos m)
  rw [hcirc, (H.model_three η).1, (H.model_three η).2] at hsp
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤
      ((b - a) / 2) ^ 2 + 2 * o * (η * B.δ) + (η * B.δ) ^ 2 by
    nlinarith [mul_nonneg H.offset_nonneg hx.le])
  have hcm : (b - a) / 2 * -Real.cos m = -o := by
    have : 2 * (η * B.δ) * ((b - a) / 2 * -Real.cos m + o) = 0 := by
      linear_combination -hsp - hs2
    rcases mul_eq_zero.1 this with e | e <;> linarith
  have hsin : 0 < -Real.sin m := neg_pos.2 (Real.sin_neg_of_neg_of_neg_pi_lt hm.2 hm.1)
  apply Complex.ext
  · simp [roundPoint, hr0, -Complex.ofReal_add]
    linarith
  · simp [roundPoint, hr0, -Complex.ofReal_add]
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by nlinarith)]
    linear_combination ((b - a) / 2) ^ 2 * Real.sin_sq_add_cos_sq m +
      ((b - a) / 2 * -Real.cos m - o) * (-hcm)

/-- **The axis.**  Over the axis the strand region lies between the left ends of the translate and
the slid circle. -/
theorem mem_axis (H : B.IsHole l a b o p q) (hη : η ∈ Ioc 0 (1 / 16)) {L m L' : ℝ}
    (hL : L ∈ Ioo (-π) 0) (hm : m ∈ Ioo L 0) (hL' : L' ∈ Ioo 0 π) {x : ℝ}
    (hxW : (x : ℂ) ∈ B.window)
    (hxK : B.chart x ∈ strandRegion (flipBand (B.shell l)) L m L'
      (turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ p q)
      (turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ (B.modelLeft η 3 l) (B.modelRight η 3 l))) :
    x ∈ Icc (B.modelLeft η 3 l) (B.modelLeft η 2 l) := by
  have hδ := B.δ_pos
  have hR := H.radius_pos
  obtain ⟨hp', hp, hq', hq⟩ := (H.position hη).lt_centre
  obtain ⟨t, y, he, ht, h1, h2, hy⟩ := H.strandRegion_spec hη hxK
  have hz := H.eq_roundPoint_of_chart hxW hy he
  have hρ := roundRadius_pos (δ := B.δ) hR (-y)
  have ht0 : t = 0 := by
    have him := congrArg Complex.im hz
    simp [roundPoint, hρ.ne', -Complex.ofReal_add] at him
    by_contra hne
    rcases lt_or_gt_of_ne hne with e | e
    · linarith [Real.sin_neg_of_neg_of_neg_pi_lt e (show -π < t by linarith [hL.1, ht.1])]
    · linarith [Real.sin_pos_of_pos_of_lt_pi e (show t < π by linarith [hL'.2, ht.2])]
  subst ht0
  have hre := congrArg Complex.re hz
  simp [roundPoint, -Complex.ofReal_add] at hre
  simp only [strandFloor, hm.2.not_ge, if_false] at h1
  have hmono := (strictMono_roundRadius (R := (b - a) / 2) (δ := B.δ) hR hδ).monotone
  have e : ∀ {p q : ℝ}, p < (a + b) / 2 → (a + b) / 2 < q →
      roundRadius ((b - a) / 2) B.δ (-turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ p q 0) =
        (a + b) / 2 - p := fun hp hq => by
    simp only [turnedHeight, neg_neg]
    rw [roundRadius_roundHeight hR hδ (rayRadius_pos hp hq _), Real.cos_zero,
      (rayRadius_ends hp hq).1]
  have u1 := hmono (neg_le_neg h2)
  have u2 := hmono (neg_le_neg h1)
  rw [e hp hq] at u1
  rw [e hp' hq'] at u2
  rw [(H.model_two η).1]
  constructor <;> linarith

/-- **The free point**: in the band, above the axis, inside the translate and outside the core
and the slid circle. -/
theorem exists_freePoint (H : B.IsHole l a b o p q) (hη : η ∈ Ioc 0 (1 / 16)) :
    ∃ z ∈ B.window, 0 < z.im ∧ B.chart z ∈ B.shell l '' {p | |p.2| < 1} ∧
      roundForm (B.modelLeft η 3 l) (B.modelRight η 3 l) z < 0 ∧
      0 < roundForm a b z ∧ 0 < roundForm p q z := by
  have hδ := B.δ_pos
  have hR := H.radius_pos
  have hlr := H.lt_radius
  have ho := H.offset_nonneg
  have ho' := H.offset_lt
  set k := (a + b) / 2 with hk
  set R := (b - a) / 2 with hRdef
  set u := -o + B.δ / 32 with hu
  set x := η * B.δ with hxdef
  have hx : 0 < x := mul_pos hη.1 hδ
  have hxle : x ≤ B.δ / 16 := (mul_le_mul_of_nonneg_right hη.2 hδ.le).trans_eq (by ring)
  have hd : 0 < x * (B.δ / 32) := mul_pos hx (by linarith)
  have hur : u ^ 2 < R ^ 2 := by nlinarith
  set v := √(R ^ 2 - u ^ 2 + x * (B.δ / 32))
  have hv2 : v ^ 2 = R ^ 2 - u ^ 2 + x * (B.δ / 32) := Real.sq_sqrt
      (add_nonneg (sub_nonneg.2 hur.le) hd.le)
  have hvpos : 0 < v := Real.sqrt_pos.2 (by linarith)
  set z : ℂ := ⟨k + u, v⟩ with hz
  have hfa : roundForm a b z = x * (B.δ / 32) := by
    rw [roundForm_eq]
    simp only [hz, hk]
    rw [hRdef] at hv2
    linear_combination hv2
  set w := ‖z - (k : ℂ)‖ with hwdef
  have hw2 : w ^ 2 = R ^ 2 + x * (B.δ / 32) := by
    rw [roundForm_eq_norm, ← hk, ← hRdef, ← hwdef] at hfa
    linarith
  have hw0 : 0 ≤ w := norm_nonneg _
  have hwR : |w - R| ≤ B.δ / 8 := by
    have h1 : R ≤ w := by
      by_contra h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    nlinarith
  have hne : z ≠ (k : ℂ) := fun e => by
    have := congrArg Complex.im e
    simp [hz] at this
    linarith
  obtain ⟨θ, y, hzy, -⟩ := exists_roundPoint_eq (δ := B.δ) hR hδ hne
  have hy4 : |y| ≤ 1 / 4 := by
    have hsq := roundRadius_sq R B.δ y
    rw [← norm_roundPoint_sub (k := k) (δ := B.δ) hR (θ, y), hzy, ← hwdef] at hsq
    have hw : 0 < w := by linarith [(abs_le.1 hwR).1]
    have he : y = roundHeight R B.δ w := by
      rw [roundHeight]
      field_simp
      linarith
    rw [he]
    exact abs_roundHeight_le hδ (by linarith) hwR
  refine ⟨z, hzy ▸ H.window θ y (hy4.trans (by norm_num)), hvpos,
    ⟨(θ, y), show |y| < 1 from hy4.trans_lt (by norm_num), ?_⟩, ?_, hfa ▸ hd,
    H.slid_outside z (by simp only [hz, hu]; linarith) (hfa ▸ hd.le)⟩
  · rw [H.shell_eq, roundBand, heightClamp_of_abs_le (hy4.trans (by norm_num)), hzy]
  · rw [(H.model_three η).1, (H.model_three η).2, roundForm_eq]
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ R ^ 2 + 2 * o * x + x ^ 2 by nlinarith)
    simp only [hz]
    rw [← hxdef, ← hk, ← hRdef]
    nlinarith

/-- The free point is off the strand region. -/
theorem notMem_strandRegion (H : B.IsHole l a b o p q) (hη : η ∈ Ioc 0 (1 / 16)) {L m L' : ℝ}
    (hL' : L' ∈ Ioo 0 π)
    (hev : ∀ t ∈ Ioc m 0, 0 < turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ
      (B.modelLeft η 3 l) (B.modelRight η 3 l) t)
    {z : ℂ} (hzW : z ∈ B.window) (him : 0 < z.im) (hout : 0 < roundForm a b z) :
    B.chart z ∉ strandRegion (flipBand (B.shell l)) L m L'
      (turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ p q)
      (turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ (B.modelLeft η 3 l)
        (B.modelRight η 3 l)) := by
  intro hzK
  have hR := H.radius_pos
  obtain ⟨t, y, he, ht, h1, -, hy⟩ := H.strandRegion_spec hη hzK
  have hz := H.eq_roundPoint_of_chart hzW hy he
  have hρ := roundRadius_pos (δ := B.δ) hR (-y)
  rw [hz] at him hout
  have hsin : Real.sin t < 0 := by
    simp [roundPoint, -Complex.ofReal_add] at him
    by_contra hnn
    nlinarith [mul_nonneg hρ.le (not_lt.1 hnn)]
  have ht0 : t < 0 := by
    by_contra hge
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hge)
      (show t ≤ π from ht.2.trans hL'.2.le)]
  have hy0 : y < 0 := by
    have hsq := roundRadius_sq ((b - a) / 2) B.δ (-y)
    rw [roundForm_roundPoint, sub_self] at hout
    have : 0 < roundRadius ((b - a) / 2) B.δ (-y) * (B.δ * -y) := by
      linear_combination (1 / 2 : ℝ) * hout + (1 / 2 : ℝ) * hsq
    have := (pos_iff_pos_of_mul_pos this).1 hρ
    nlinarith [B.δ_pos]
  simp only [strandFloor] at h1
  split_ifs at h1 with htm
  · linarith
  · exact (hev t ⟨not_le.1 htm, ht0.le⟩).not_ge (h1.trans hy0.le)

/-- The circles round the hole lie in the disc. -/
theorem circles_subset (H : B.IsHole l a b o p q) (hη : η ∈ Ioc 0 (1 / 16)) :
    roundCircle p q ⊆ B.domain ∧
      roundCircle (B.modelLeft η 3 l) (B.modelRight η 3 l) ⊆ B.domain := by
  obtain ⟨t1, t2, t3, t4⟩ := H.translate_bounds hη
  have hR := H.radius_pos
  have hsl := H.slid_left
  have hsr := H.slid_right
  obtain ⟨a1, b1⟩ := H.model_one η
  obtain ⟨p2, q2⟩ := H.model_two η
  obtain ⟨-, s1, s2, s3, s4, s5⟩ := B.small
  have hδ := B.δ_pos
  have := B.shape.outLeft_lt; have := B.shape.keptRight_lt; have := B.shape.oldRight_lt
  have := H.lt_radius
  refine ⟨?_, ?_⟩ <;> rw [← range_roundCurve (by linarith)] <;>
    refine (B.range_roundCurve_subset_window (by linarith) ?_ ?_).trans B.window_subset
  all_goals
    rcases H.eq_or with rfl | rfl <;> simp [modelLeft, modelRight, B.kept_ne.symm] at a1 b1 p2 q2
  all_goals first
    | exact Or.inr ⟨by linarith, by linarith⟩
    | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)

end IsHole

/-- **The triangles on the pants.** -/
theorem exists_pantsTopRegion {η : ℝ} (hη : η ∈ Ioc 0 (1 / 16)) {l : Fin D.d}
    (hl : l = B.kept ∨ l = B.slid) (hcore : CurveFamily.IsCurveFamily B.coreCurve)
    (hslid : CurveFamily.IsCurveFamily B.slidFamily)
    (htr : CurveFamily.IsCurveFamily (B.translateCurve η))
    (hcs : CurveFamily.Crosses B.coreCurve B.slidFamily)
    (hst : CurveFamily.Crosses B.slidFamily (B.translateCurve η))
    (hct : CurveFamily.Crosses B.coreCurve (B.translateCurve η)) :
    ∃ (X E : Set D.Surface) (Φ : D.Surface → ℂ) (Ψ : ℂ → D.Surface)
      (φ : OpenPartialHomeomorph D.Surface ℂ), B.IsTopRegion η l X E Φ Ψ φ ∧
      (∃ z ∈ B.window, Ψ (-Complex.I) = B.chart z ∧ 0 < z.im) ∧
      ReachesFrontier (circleSet B.coreCurve ∪ circleSet B.slidFamily) X ∧
      ReachesFrontier (circleSet B.coreCurve ∪ circleSet (B.translateCurve η)) X ∧
      (∀ x : ℝ, (x : ℂ) ∈ B.window → B.chart x ∈ X →
        x ∈ Icc (B.modelLeft η 3 l) (B.modelLeft η 2 l)) ∧
      ∃ z ∈ B.window, B.chart z ∈ B.shell l '' {p | |p.2| < 1} ∧ B.chart z ∉ X ∧
        roundForm (B.modelLeft η 3 l) (B.modelRight η 3 l) z < 0 ∧
        0 < roundForm (B.modelLeft η 1 l) (B.modelRight η 1 l) z ∧
        0 < roundForm (B.modelLeft η 2 l) (B.modelRight η 2 l) z := by
  by_contra hgoal
  obtain ⟨a, b, o, p, q, H⟩ := B.exists_isHole hl
  have hη1 : |η| < 1 := by rw [abs_of_pos hη.1]; exact hη.2.trans_lt (by norm_num)
  have hR := H.radius_pos
  have hδ := B.δ_pos
  have P := H.position hη
  obtain ⟨hp', hp, hq', hq⟩ := P.lt_centre
  obtain ⟨hpwin, hpwin'⟩ := H.circles_subset hη
  have hO : ∀ θ y, |y| ≤ 2 →
      roundPoint ((a + b) / 2) ((b - a) / 2) B.δ (θ, y) ∈ B.domain := fun θ y hy =>
    B.window_subset (H.window θ y hy)
  have hband : IsBand (flipBand (B.shell l)) := (B.isBandFamily_shell.isBand l).flipBand
  have hpos : IsPositiveAt (flipBand (B.shell l)) 0 :=
    H.shell_eq ▸ isPositive_flip_roundBand B.isDisc hR hδ hO
  have hrt : range (B.translateCurve η l) =
      B.chart '' roundCircle (B.modelLeft η 3 l) (B.modelRight η 3 l) := by
    rw [(H.model_three η).1, (H.model_three η).2]
    exact H.range_translate η hη1.le
  obtain ⟨L, m, L', hL, hm, hL', hs, hev, Φ, Ψ, hreg, hx₁, hv, hy, hsa, hsc, hsb⟩ :=
    P.exists_triangle B.isDisc hO (B := ⋃ i, range (B.slidFamily i))
      (C := ⋃ i, range (B.translateCurve η i))
      (fun z hz hmem => by
        rw [← H.shell_eq] at hmem ⊢
        rw [inter_eq_left.2 hpwin]
        exact H.shell_mem_slid (z := (z.1 + π, -z.2)) (by simpa using hz) hmem)
      (fun z hz hmem => by
        rw [← H.shell_eq] at hmem ⊢
        rw [inter_eq_left.2 hpwin', ← hrt]
        exact H.shell_mem_translate hη1 (z := (z.1 + π, -z.2)) (by simpa using hz) hmem)
  simp only [← H.shell_eq] at hreg hx₁ hv hy hsa hsc hsb
  set G := flipBand (B.shell l) with hG
  set g := turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ p q with hg
  set h := turnedHeight ((a + b) / 2) ((b - a) / 2) B.δ (B.modelLeft η 3 l)
    (B.modelRight η 3 l) with hh
  have hcoreG : ∀ t, G (t, 0) ∈ range (B.coreCurve l) := fun t => by
    rw [B.range_coreCurve]
    exact ⟨t + π, by simp [G, flipBand]⟩
  have hslidG : ∀ t, |g t| < 1 → G (t, g t) ∈ range (B.slidFamily l) := fun t ht => by
    rw [H.range_slid, hG, H.shell_eq]
    exact turnedHeight_mem hR hδ hp hq ht
  have htrG : ∀ t, |h t| < 1 → G (t, h t) ∈ range (B.translateCurve η l) := fun t ht => by
    rw [hrt, hG, H.shell_eq]
    exact turnedHeight_mem hR hδ hp' hq' ht
  obtain ⟨φ, hφ, hsrc, σa, σb, σc, La, Lb, Lc, hedge⟩ :=
    hband.exists_edgeTurns hpos hs ((contDiff_turnedHeight hδ hp hq).of_le (by simp))
      ((contDiff_turnedHeight hδ hp' hq').of_le (by simp)) hcore hslid htr hcs hst hct
      hcoreG hslidG htrG hreg.inv_continuousOn hx₁ hv hy hsa hsc hsb
  obtain ⟨z, hzW, him, hzs, z3, z1, z2⟩ := H.exists_freePoint hη
  have hGcore : ∀ z : ℝ × ℝ, |z.2| < 1 → G z ∈ circleSet B.coreCurve → z.2 = 0 := fun z hy hmem =>
    by simpa using H.snd_eq_zero_of_mem_core (z := (z.1 + π, -z.2)) (by simpa using hy) hmem
  have hπ := hL'.2
  have hgP : ∀ z : ℝ × ℝ, z.1 ∈ Icc L L' → |z.2| < 1 →
      G z ∈ circleSet B.coreCurve ∪ circleSet B.slidFamily → z.2 = 0 ∨ z.2 = g z.1 :=
    fun z _ hy hmem => hmem.imp (hGcore z hy) fun hmem => by
      refine eq_turnedHeight_of_mem B.isDisc hR hδ hO hp hq hy ?_
      rw [← H.shell_eq, inter_eq_left.2 hpwin]
      exact H.shell_mem_slid (z := (z.1 + π, -z.2)) (by simpa using hy) hmem
  have hhP : ∀ z : ℝ × ℝ, z.1 ∈ Icc L L' → |z.2| < 1 →
      G z ∈ circleSet B.coreCurve ∪ circleSet (B.translateCurve η) → z.2 = 0 ∨ z.2 = h z.1 :=
    fun z _ hy hmem => hmem.imp (hGcore z hy) fun hmem => by
      refine eq_turnedHeight_of_mem B.isDisc hR hδ hO hp' hq' hy ?_
      rw [← H.shell_eq, inter_eq_left.2 hpwin', ← hrt]
      exact H.shell_mem_translate hη1 (z := (z.1 + π, -z.2)) (by simpa using hy) hmem
  obtain ⟨cg, hcg⟩ := exists_turnedHeight_sign hR hδ hp (P.left_lt.trans P.left'_lt)
    (P.right_lt.trans P.right'_lt)
  obtain ⟨ch, hch⟩ := exists_turnedHeight_sign hR hδ hp' P.left_lt P.right_lt
  refine hgoal ⟨strandRegion G L m L' g h, strandSide G L m, Φ, Ψ, φ,
    ⟨?_, ?_, hreg, ?_, ?_, hsa _ (by simp) (by simp), ?_, hφ, hsrc, ?_,
      ⟨σa, σb, σc, La, Lb, Lc, hedge⟩⟩, ?_, ?_, ?_,
    fun x hxW hxK => H.mem_axis hη hL hm hL' hxW hxK,
    z, hzW, hzs, H.notMem_strandRegion hη hL' hev hzW him z1, z3,
    by rw [(H.model_one η).1, (H.model_one η).2]; exact z1,
    by rw [(H.model_two η).1, (H.model_two η).2]; exact z2⟩
  · intro x hxK
    obtain ⟨t, y, rfl, -, -, -, hy⟩ := H.strandRegion_spec hη hxK
    exact ⟨(t + π, -y), show |-y| < 1 by rw [abs_neg]; exact hy.trans_lt (by norm_num), rfl⟩
  · intro x hxK
    obtain ⟨t, y, rfl, -, -, -, hy⟩ := H.strandRegion_spec hη hxK
    exact Or.inr (mem_iUnion.2 ⟨l, (t + π, -y), ⟨mem_univ _, by
      constructor <;> linarith [(abs_le.1 hy).1, (abs_le.1 hy).2]⟩, rfl⟩)
  · exact isCompact_Icc.image
      (hband.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨hcoreG t, (t, 0), ⟨⟨ht.1, ht.2.trans hs.lt_right.le⟩, ?_, ?_⟩, rfl⟩
    · show strandFloor m h t ≤ 0
      simp [strandFloor, ht.2]
    · show (0 : ℝ) ≤ g t
      rcases ht.1.eq_or_lt with e | e
      · rw [← e, hs.zero_left]
      · exact (hs.pos t ⟨e, ht.2⟩).le
  · exact hband.isClosed_strand hs
      (isClosed_iUnion_of_finite fun i => (isCompact_range (hcore.continuous i)).isClosed)
      (fun z _ hy hmem => hGcore z hy hmem)
      (by filter_upwards [Ioc_mem_nhdsGT hm.2] with t ht using hev t ht)
  · exact hv.trans (H.flip_shell_eq_top hη ⟨hL.1.trans hm.1, hm.2⟩ hs.zero_middle)
  · obtain ⟨e, hw⟩ := H.flip_shell_eq (z := (L, 0)) (by simp)
    refine ⟨_, hw, hx₁.trans e, ?_⟩
    have := Real.sin_pos_of_mem_Ioo (x := L + π) ⟨neg_lt_iff_pos_add.1 hL.1, by linarith [hL.2]⟩
    simp [roundPoint, -neg_zero, -Complex.ofReal_add] at this ⊢
    exact mul_neg_of_pos_of_neg (roundRadius_pos hR _) this
  · refine hband.reachesFrontier_core_upper hs hgP
      (by filter_upwards [Ioc_mem_nhdsGT hm.2] with t ht using hev t ht) (fun t ht hgt s hst => ?_)
      (fun t => Or.inl (mem_iUnion.2 ⟨l, hcoreG t⟩))
      fun t ht => Or.inr (mem_iUnion.2 ⟨l, hslidG t (hs.small t ht).1⟩)
    refine (hcg s).1.2 ?_
    rcases le_total s 0 with h0 | h0
    · have hcm := (hcg m).1.1 (hs.pos m ⟨hm.1, le_rfl⟩)
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := -s) (y := -m) (neg_nonneg.2 h0)
        (neg_le.2 (hL.1.le.trans hm.1.le)) (by linarith [hst.1])
      rw [Real.cos_neg, Real.cos_neg] at this
      exact hcm.trans_le this
    · exact ((hcg t).1.1 hgt).trans_le
        (Real.cos_le_cos_of_nonneg_of_le_pi h0 (ht.2.trans hπ.le) hst.2)
  · refine hband.reachesFrontier_core_lower hs hhP (fun t ht hneg s hst => ?_)
      (fun t => Or.inl (mem_iUnion.2 ⟨l, hcoreG t⟩))
      fun t ht => Or.inr (mem_iUnion.2 ⟨l, htrG t (hs.small t ht).2⟩)
    have ht0 : 0 ≤ t := (not_le.1 fun hle => hneg.not_gt (hev t ⟨ht.1, hle⟩)).le
    exact (hch s).2.2 ((Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [hst.2]) hst.1).trans_lt
      ((hch t).2.1 hneg))

end FloerAnalysis.HS.SlideBase

end
