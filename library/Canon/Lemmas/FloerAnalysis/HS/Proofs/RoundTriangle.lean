/-
The small triangle at a hole of the pants between three round circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandTriangle
import Canon.Lemmas.FloerAnalysis.HS.RoundBand
import Canon.Lemmas.FloerAnalysis.HS.Proofs.RoundTriangle.Basic

/-!
# The triangle at a round circle

Let two round circles with real centres be shifted to the right of the circle with centre `k` and
radius `R`, the second one less than the first at both ends, so that it meets the middle circle
left of where the first does.  Seen from `k` all three are graphs of functions of the cosine of the
angle, and any two agree at one cosine.  The region outside the first circle and inside the others
at the left end, with the upper crossings with the middle circle and the lower crossing of the two
shifted circles as vertices, is the triangle between the core and two graphs in the band about the
middle circle turned by a half.

## Main results

* `FloerAnalysis.HS.rayRadius`: a circle seen from a point inside it on the axis.
* `FloerAnalysis.HS.exists_rayRadius_lt_iff`: two of them agree at one cosine.
* `FloerAnalysis.HS.RoundPosition.exists_isStrand`: the position of the graphs.
* `FloerAnalysis.HS.RoundPosition.exists_triangle`: the triangle.
-/

open Set Filter Topology Function Metric Complex
open FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.HS

/-- The distance from `k` to the circle of diameter `[p, q]` on the rays at the angles of cosine
`c`. -/
def rayRadius (k p q c : ℝ) : ℝ :=
  -((k - (p + q) / 2) * c) + √(((k - (p + q) / 2) * c) ^ 2 + (k - p) * (q - k))

/-- The height in round coordinates of the points at distance `ρ`. -/
def roundHeight (R δ ρ : ℝ) : ℝ :=
  (ρ ^ 2 - R ^ 2) / (2 * ρ * δ)

variable {k p q p' q' R δ c : ℝ}

/-- The distance is positive. -/
theorem rayRadius_pos (hp : p < k) (hq : k < q) (c : ℝ) : 0 < rayRadius k p q c := by
  have h := mul_pos (sub_pos.2 hp) (sub_pos.2 hq)
  have : |(k - (p + q) / 2) * c| < √(((k - (p + q) / 2) * c) ^ 2 + (k - p) * (q - k)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ h)
  unfold rayRadius
  linarith [le_abs_self ((k - (p + q) / 2) * c)]

/-- The equation of the distance. -/
theorem rayRadius_spec (hp : p ≤ k) (hq : k ≤ q) (c : ℝ) :
    rayRadius k p q c ^ 2 + (2 * k - p - q) * c * rayRadius k p q c = (k - p) * (q - k) := by
  have h := Real.sq_sqrt (show 0 ≤ ((k - (p + q) / 2) * c) ^ 2 + (k - p) * (q - k) from
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hq)))
  unfold rayRadius
  linear_combination h

/-- The positive solution of the equation is the distance. -/
theorem eq_rayRadius (hp : p < k) (hq : k < q) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ρ ^ 2 + (2 * k - p - q) * c * ρ = (k - p) * (q - k)) : ρ = rayRadius k p q c := by
  have h1 := rayRadius_spec hp.le hq.le c
  have h2 := rayRadius_pos hp hq c
  by_contra hne
  have h3 : ρ + rayRadius k p q c + (2 * k - p - q) * c = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination h - h1)
  nlinarith [mul_pos hρ h2, mul_pos (sub_pos.2 hp) (sub_pos.2 hq)]

/-- On the axis the distances are those of the ends. -/
theorem rayRadius_ends (hp : p < k) (hq : k < q) :
    rayRadius k p q (-1) = k - p ∧ rayRadius k p q 1 = q - k :=
  ⟨(eq_rayRadius hp hq (sub_pos.2 hp) (by ring)).symm,
    (eq_rayRadius hp hq (sub_pos.2 hq) (by ring)).symm⟩

/-- The circle round `k` is seen at its radius. -/
theorem rayRadius_centred (hR : 0 < R) (c : ℝ) : rayRadius k (k - R) (k + R) c = R :=
  (eq_rayRadius (sub_lt_self _ hR) (lt_add_of_pos_right _ hR) hR (by ring)).symm

/-- The distance is between those of the ends. -/
theorem rayRadius_mem (hp : p < k) (hq : k < q) (hc : c ∈ Icc (-1 : ℝ) 1) :
    rayRadius k p q c ∈ Icc (min (k - p) (q - k)) (max (k - p) (q - k)) := by
  have h := rayRadius_spec hp.le hq.le c
  have hρ := rayRadius_pos hp hq c
  set ρ := rayRadius k p q c
  have hb : |(2 * k - p - q) * c| ≤ max (k - p) (q - k) - min (k - p) (q - k) := by
    rw [max_sub_min_eq_abs, abs_mul, show q - k - (k - p) = -(2 * k - p - q) by ring, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hc)
  have hA : 0 < min (k - p) (q - k) := lt_min (sub_pos.2 hp) (sub_pos.2 hq)
  have hAB := min_mul_max (k - p) (q - k)
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have hM := hlt.trans_le (min_le_max (a := k - p) (b := q - k))
    nlinarith [mul_nonneg hρ.le (sub_nonneg.2 ((le_abs_self _).trans hb)),
      mul_pos (sub_pos.2 hlt) (show 0 < ρ + max (k - p) (q - k) from add_pos hρ
          (hρ.trans_le hM.le))]
  · by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_nonneg hρ.le (sub_nonneg.2 ((neg_le_abs _).trans hb)),
      mul_pos (sub_pos.2 hlt) (show 0 < ρ + min (k - p) (q - k) from add_pos hρ hA)]

/-- The distance is smooth in the cosine. -/
theorem contDiff_rayRadius (hp : p < k) (hq : k < q) : ContDiff ℝ ∞ (rayRadius k p q) :=
  (contDiff_const.mul contDiff_id).neg.add
    (((contDiff_const.mul contDiff_id).pow 2).add contDiff_const |>.sqrt fun c => by
      nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 hq), sq_nonneg ((k - (p + q) / 2) * c)])

/-- **Two circles agree at one cosine.**  If the circle of `[p, q]` has both ends right of those of
`[p', q']`, it is nearer exactly below one cosine, where the two meet. -/
theorem exists_rayRadius_lt_iff (hp : p < k) (hq' : k < q') (h : p' < p) (h' : q' < q) :
    ∃ c₀ ∈ Ioo (-1 : ℝ) 1, rayRadius k p q c₀ = rayRadius k p' q' c₀ ∧
      ∀ c ∈ Icc (-1 : ℝ) 1, (rayRadius k p q c < rayRadius k p' q' c ↔ c < c₀) ∧
        (rayRadius k p' q' c < rayRadius k p q c ↔ c₀ < c) := by
  have hp' := h.trans hp
  have hq := hq'.trans h'
  set f := fun c => rayRadius k p q c - rayRadius k p' q' c
  have hf : Continuous f :=
    (contDiff_rayRadius hp hq).continuous.sub (contDiff_rayRadius hp' hq').continuous
  obtain ⟨e1, e2⟩ := rayRadius_ends hp hq
  obtain ⟨e1', e2'⟩ := rayRadius_ends hp' hq'
  have hfl : f (-1) < 0 := by simp only [f, e1, e1']; exact sub_neg.2 (sub_lt_sub_left h _)
  have hfr : 0 < f 1 := by simp only [f, e2, e2']; exact sub_pos.2 (sub_lt_sub_right h' _)
  obtain ⟨c₀, hc₀, hz⟩ := intermediate_value_Ioo (by norm_num) hf.continuousOn
    (show (0 : ℝ) ∈ Ioo (f (-1)) (f 1) from ⟨hfl, hfr⟩)
  have huniq : ∀ c, f c = 0 → c = c₀ := by
    intro c hc
    have s1 := rayRadius_spec hp.le hq.le c
    have s2 := rayRadius_spec hp'.le hq'.le c
    have s3 := rayRadius_spec hp.le hq.le c₀
    have s4 := rayRadius_spec hp'.le hq'.le c₀
    rw [← sub_eq_zero.1 hc] at s2
    rw [← sub_eq_zero.1 hz] at s4
    have hne : p' + q' - p - q ≠ 0 := by linarith
    have hu : c * rayRadius k p q c = c₀ * rayRadius k p q c₀ :=
      mul_left_cancel₀ hne (by linear_combination s1 - s2 - s3 + s4)
    have hsq : rayRadius k p q c ^ 2 = rayRadius k p q c₀ ^ 2 := by
      linear_combination s1 - s3 - (2 * k - p - q) * hu
    rw [(sq_eq_sq₀ (rayRadius_pos hp hq _).le (rayRadius_pos hp hq _).le).1 hsq] at hu
    exact mul_right_cancel₀ (rayRadius_pos hp hq c₀).ne' hu
  refine ⟨c₀, hc₀, sub_eq_zero.1 hz, fun c hc => ?_⟩
  have hlow : ∀ c, -1 ≤ c → c < c₀ → f c < 0 := by
    intro c hc1 hlt
    by_contra hge
    obtain ⟨d, hd, hd0⟩ := intermediate_value_Icc hc1 hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f (-1)) (f c) from ⟨hfl.le, not_lt.1 hge⟩)
    linarith [huniq d hd0, hd.2]
  have hhigh : ∀ c, c ≤ 1 → c₀ < c → 0 < f c := by
    intro c hc1 hlt
    by_contra hge
    obtain ⟨d, hd, hd0⟩ := intermediate_value_Icc hc1 hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f c) (f 1) from ⟨not_lt.1 hge, hfr.le⟩)
    exact hd.1.not_gt ((huniq d hd0).trans_lt hlt)
  constructor
  · refine ⟨fun hlt => ?_, fun hlt => by simpa [f] using hlow c hc.1 hlt⟩
    rcases lt_trichotomy c c₀ with h1 | rfl | h1
    · exact h1
    · exact absurd hlt (not_lt.2 (sub_eq_zero.1 hz).ge)
    · exact absurd (hhigh c hc.2 h1) (not_lt.2 (sub_nonpos.2 hlt.le))
  · refine ⟨fun hlt => ?_, fun hlt => by simpa [f] using hhigh c hc.2 hlt⟩
    rcases lt_trichotomy c c₀ with h1 | rfl | h1
    · exact absurd (hlow c hc.1 h1) (not_lt.2 (sub_nonneg.2 hlt.le))
    · exact absurd hlt (not_lt.2 (sub_eq_zero.1 hz).le)
    · exact h1

/-- The height gives the distance back. -/
theorem roundRadius_roundHeight (hR : 0 < R) (hδ : 0 < δ) {ρ : ℝ} (hρ : 0 < ρ) :
    roundRadius R δ (roundHeight R δ ρ) = ρ :=
  (eq_roundRadius hR hρ (by unfold roundHeight; field_simp)).symm

/-- The height is strictly increasing in the distance. -/
theorem roundHeight_lt_iff (hR : 0 < R) (hδ : 0 < δ) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    roundHeight R δ ρ < roundHeight R δ σ ↔ ρ < σ := by
  conv_rhs => rw [← roundRadius_roundHeight hR hδ hρ, ← roundRadius_roundHeight hR hδ hσ]
  exact (strictMono_roundRadius hR hδ).lt_iff_lt.symm

/-- Within half a unit of the radius the height is less than one. -/
theorem abs_roundHeight_lt (hδ : 0 < δ) (hδR : δ < R) {ρ : ℝ} (h : |ρ - R| ≤ δ / 2) :
    |roundHeight R δ ρ| < 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hρ : 0 < ρ := by linarith
  rw [roundHeight, abs_div, abs_of_pos (show 0 < 2 * ρ * δ by positivity),
    div_lt_one (by positivity), sq_sub_sq, abs_mul, abs_of_pos (show 0 < ρ + R by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ρ + R by linarith)]

/-- The point of height `y` is on the circle exactly at the distance of the circle. -/
theorem roundForm_roundPoint_eq_zero_iff (hR : 0 < R) (hp : p < k) (hq : k < q) (z : ℝ × ℝ) :
    roundForm p q (roundPoint k R δ z) = 0 ↔
      roundRadius R δ z.2 = rayRadius k p q (Real.cos z.1) := by
  have hs := rayRadius_spec hp.le hq.le (Real.cos z.1)
  rw [roundForm_roundPoint]
  refine ⟨fun h => eq_rayRadius hp hq (roundRadius_pos hR _) (by linear_combination h),
    fun h => ?_⟩
  rw [← h] at hs
  linear_combination hs

/-- The height of the circle of `[p, q]` over the angle `t` in the turned band. -/
def turnedHeight (k R δ p q t : ℝ) : ℝ :=
  -roundHeight R δ (rayRadius k p q (-Real.cos t))

/-- The height is smooth. -/
theorem contDiff_turnedHeight (hδ : 0 < δ) (hp : p < k) (hq : k < q) :
    ContDiff ℝ ∞ (turnedHeight k R δ p q) := by
  have h := (contDiff_rayRadius hp hq).comp Real.contDiff_cos.neg
  exact (((h.pow 2).sub contDiff_const).div ((contDiff_const.mul h).mul contDiff_const)
    fun t => by have := rayRadius_pos hp hq (-Real.cos t); positivity).neg

/-- The ends of the two shifted circles `[p, q]` and `[p', q']`. -/
structure RoundPosition (k R δ p q p' q' : ℝ) : Prop where
  pos : 0 < δ
  lt_radius : δ < R
  left_lt : k - R < p'
  left'_lt : p' < p
  left_le : p ≤ k - R + δ / 2
  right_lt : k + R < q'
  right'_lt : q' < q
  right_le : q' ≤ k + R + δ / 2
  cap : ∀ c ∈ Icc (-1 : ℝ) 1, rayRadius k p' q' c = R → rayRadius k p q c < R

namespace RoundPosition

variable (P : RoundPosition k R δ p q p' q')
include P

/-- The centre is inside both circles. -/
theorem lt_centre : p' < k ∧ p < k ∧ k < q' ∧ k < q := by
  have := P.pos; have := P.lt_radius; have := P.left_le; have := P.left'_lt
  have := P.right_lt; have := P.right'_lt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The position of the graphs.** -/
theorem exists_isStrand :
    ∃ L m L' : ℝ, L ∈ Ioo (-π) 0 ∧ m ∈ Ioo L 0 ∧ L' ∈ Ioo 0 π ∧
      IsStrand L m L' (turnedHeight k R δ p q) (turnedHeight k R δ p' q') ∧
      ∀ t ∈ Ioc m 0, 0 < turnedHeight k R δ p' q' t := by
  obtain ⟨hp', hp, hq', hq⟩ := P.lt_centre
  have hδ := P.pos
  have hR : 0 < R := hδ.trans P.lt_radius
  have hRR := fun c => rayRadius_centred (k := k) hR c
  obtain ⟨cab, hab, eab, iab⟩ := exists_rayRadius_lt_iff (k := k) (p := p) (q := q) (p' := k - R)
    (q' := k + R) hp (lt_add_of_pos_right _ hR) (P.left_lt.trans P.left'_lt)
        (P.right_lt.trans P.right'_lt)
  obtain ⟨cac, hac, eac, iac⟩ := exists_rayRadius_lt_iff (k := k) (p := p') (q := q') (p' := k - R)
    (q' := k + R) hp' (lt_add_of_pos_right _ hR) P.left_lt P.right_lt
  obtain ⟨cbc, hbc, ebc, ibc⟩ := exists_rayRadius_lt_iff hp hq' P.left'_lt P.right'_lt
  simp only [hRR] at eab iab eac iac
  have hcap := P.cap cac ⟨hac.1.le, hac.2.le⟩ eac
  have h1 : cac < cab := (iab cac ⟨hac.1.le, hac.2.le⟩).1.1 hcap
  have h2 : cac < cbc := (ibc cac ⟨hac.1.le, hac.2.le⟩).1.1 (hcap.trans_eq eac.symm)
  -- signs and order of the heights
  have hsign : ∀ {x y}, x < k → k < y → ∀ t,
      (0 < turnedHeight k R δ x y t ↔ rayRadius k x y (-Real.cos t) < R) ∧
      (turnedHeight k R δ x y t < 0 ↔ R < rayRadius k x y (-Real.cos t)) := by
    intro x y hx hy t
    have h0 : roundHeight R δ R = 0 := by simp [roundHeight]
    have hρ := rayRadius_pos hx hy (-Real.cos t)
    simp only [turnedHeight, neg_pos, neg_lt_zero]
    constructor <;> nth_rewrite 1 [← h0] <;> apply roundHeight_lt_iff hR hδ <;> assumption
  have hord : ∀ t, turnedHeight k R δ p' q' t < turnedHeight k R δ p q t ↔
      rayRadius k p q (-Real.cos t) < rayRadius k p' q' (-Real.cos t) := fun t => by
    simp only [turnedHeight, neg_lt_neg_iff]
    exact roundHeight_lt_iff hR hδ (rayRadius_pos hp hq _) (rayRadius_pos hp' hq' _)
  have hzero : ∀ {x y t}, rayRadius k x y (-Real.cos t) = R → turnedHeight k R δ x y t = 0 :=
    fun h => by simp [turnedHeight, roundHeight, h]
  have hcos : ∀ t, -Real.cos t ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨neg_le_neg (Real.cos_le_one t), neg_le.2 (Real.neg_one_le_cos t)⟩
  -- the angles
  set aX := Real.arccos (-cab)
  set aV := Real.arccos (-cac)
  set aY := Real.arccos (-cbc)
  have hX : Real.cos aX = -cab := Real.cos_arccos (neg_le_neg hab.2.le) (neg_le.2 hab.1.le)
  have hV : Real.cos aV = -cac := Real.cos_arccos (neg_le_neg hac.2.le) (neg_le.2 hac.1.le)
  have hY : Real.cos aY = -cbc := Real.cos_arccos (neg_le_neg hbc.2.le) (by linarith [hbc.1])
  have hV0 : 0 < aV := Real.arccos_pos.2 (neg_lt.2 hac.1)
  have hY0 : 0 < aY := Real.arccos_pos.2 (neg_lt.2 hbc.1)
  have hVX : aV < aX := Real.arccos_lt_arccos (neg_le_neg hab.2.le) (neg_lt_neg h1)
    (neg_le.2 hac.1.le)
  have hXπ : aX < π := (Real.arccos_le_pi _).lt_of_ne fun h => by
    rw [show aX = π from h, Real.cos_pi] at hX; linarith [hab.2]
  have hYπ : aY < π := (Real.arccos_le_pi _).lt_of_ne fun h => by
    rw [show aY = π from h, Real.cos_pi] at hY; linarith [hbc.2]
  have hanti : ∀ {s t}, 0 ≤ s → s < t → t ≤ π → Real.cos t < Real.cos s :=
    fun hs hst ht => Real.cos_lt_cos_of_nonneg_of_le_pi hs ht hst
  -- between the angles
  have hneg : ∀ t ∈ Ico (-aX) (-aV), cac < -Real.cos t := fun t ht => by
    have := hanti hV0.le (show aV < -t from lt_neg.2 ht.2) ((neg_le.2 ht.1).trans hXπ.le)
    rw [Real.cos_neg] at this
    exact lt_neg.2 (this.trans_eq hV)
  have hupp : ∀ t ∈ Ioc (-aX) (-aV), -Real.cos t < cab := fun t ht => by
    have := hanti (show 0 ≤ -t from hV0.le.trans (le_neg.2 ht.2)) (show -t < aX from neg_lt.2 ht.1)
        hXπ.le
    rw [Real.cos_neg] at this
    exact neg_lt.2 (hX.symm.trans_lt this)
  have hmid : ∀ t ∈ Ico (-aV) aY, -Real.cos t < cbc := fun t ht => by
    rcases le_total 0 t with h | h
    · exact neg_lt.2 (hY.ge.trans_lt (hanti h ht.2 hYπ.le))
    · have : Real.cos aV ≤ Real.cos t := by
        rw [← Real.cos_neg t]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.2 h) (hVX.le.trans hXπ.le)
            (neg_le.2 ht.1)
      linarith
  -- the bound
  have hbd : ∀ t ∈ Icc (-aX) aY, rayRadius k p q (-Real.cos t) ≤ R + δ / 2 := by
    intro t ht
    rcases le_or_gt t (-aV) with h | h
    · rcases eq_or_lt_of_le ht.1 with e | e
      · rw [← e, Real.cos_neg, hX, neg_neg, eab]; exact le_add_of_nonneg_right
          (div_nonneg hδ.le zero_le_two)
      · linarith [((iab _ (hcos t)).1.2 (hupp t ⟨e, h⟩))]
    · have hle : rayRadius k p q (-Real.cos t) ≤ rayRadius k p' q' (-Real.cos t) := by
        rcases eq_or_lt_of_le ht.2 with e | e
        · rw [e, hY, neg_neg, ebc]
        · exact ((ibc _ (hcos t)).1.2 (hmid t ⟨h.le, e⟩)).le
      refine hle.trans ((rayRadius_mem hp' hq' (hcos t)).2.trans (max_le ?_ ?_)) <;>
        linarith [P.left_lt, P.right_le]
  have hbd' : ∀ t, |rayRadius k p' q' (-Real.cos t) - R| ≤ δ / 2 := fun t => by
    obtain ⟨a, b⟩ := rayRadius_mem hp' hq' (hcos t)
    rw [abs_le]
    constructor
    · rcases min_le_iff.1 a with a' | a' <;> linarith [P.left'_lt, P.left_le, P.right_lt]
    · rcases le_max_iff.1 b with b' | b' <;> linarith [P.left_lt, P.right_le]
  have hlow : ∀ t, R - δ / 2 ≤ rayRadius k p q (-Real.cos t) := fun t => by
    rcases min_le_iff.1 (rayRadius_mem hp hq (hcos t)).1 with a | a <;>
      linarith [P.left_le, P.right_lt, P.right'_lt]
  refine ⟨-aX, -aV, aY, ⟨neg_lt_neg hXπ, neg_lt_zero.2 (hV0.trans_le hVX.le)⟩,
      ⟨neg_lt_neg hVX, neg_lt_zero.2 hV0⟩, ⟨hY0, hYπ⟩,
      ?_, ?_⟩
  · refine ⟨neg_lt_neg hVX, neg_lt_iff_pos_add.2 (add_pos hY0 hV0), by linarith,
      (contDiff_turnedHeight hδ hp hq).continuous.continuousOn,
      (contDiff_turnedHeight hδ hp' hq').continuous.continuousOn, fun t ht => ⟨?_, ?_⟩,
      hzero ?_, hzero ?_, ?_, fun t ht => (hsign hp hq t).1.2 ((iab _ (hcos t)).1.2 (hupp t ht)),
      fun t ht => (hord t).2 ((ibc _ (hcos t)).1.2 (hmid t ht)),
      fun t ht => (hsign hp' hq' t).2.2 ((iac _ (hcos t)).2.2 (hneg t ht))⟩
    · rw [turnedHeight, abs_neg]
      exact abs_roundHeight_lt hδ P.lt_radius
        (abs_le.2 ⟨le_sub_iff_add_le'.2 (hlow t), sub_le_iff_le_add'.2 (hbd t ht)⟩)
    · rw [turnedHeight, abs_neg]
      exact abs_roundHeight_lt hδ P.lt_radius (hbd' t)
    · rw [Real.cos_neg, hX, neg_neg, eab]
    · rw [Real.cos_neg, hV, neg_neg, eac]
    · simp only [turnedHeight, hY, neg_neg, ebc]
  · intro t ht
    refine (hsign hp' hq' t).1.2 ((iac _ (hcos t)).1.2 ?_)
    have := hanti (show 0 ≤ -t from neg_nonneg.2 ht.2) (show -t < aV from neg_lt.2 ht.1)
      (hVX.le.trans hXπ.le)
    rw [Real.cos_neg] at this
    exact neg_lt.2 (hV.symm.trans_lt this)

end RoundPosition

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ψ : ℂ → S}
  {O : Set ℂ}

omit [RiemannSurface S] in
/-- The points of the band on the image of a circle of the disc are on its height. -/
theorem eq_turnedHeight_of_mem (h : BP.IsDisc ψ O) (hR : 0 < R) (hδ : 0 < δ)
    (hO : ∀ θ y, |y| ≤ 2 → roundPoint k R δ (θ, y) ∈ O) (hp : p < k) (hq : k < q)
    {z : ℝ × ℝ} (hz : |z.2| < 1)
    (hmem : flipBand (roundBand ψ k R δ) z ∈ ψ '' (roundCircle p q ∩ O)) :
    z.2 = turnedHeight k R δ p q z.1 := by
  obtain ⟨w, ⟨hw, hwO⟩, he⟩ := hmem
  rw [flipBand, roundBand, heightClamp_of_abs_le (by simpa using hz.le)] at he
  have hwz := h.injOn hwO (hO _ _ (by simp; exact hz.le.trans one_le_two)) he
  rw [hwz, roundCircle, mem_ofPred_eq, roundForm_roundPoint_eq_zero_iff hR hp hq,
    Real.cos_add_pi] at hw
  rw [turnedHeight, ← hw]
  have : roundHeight R δ (roundRadius R δ (-z.2)) = -z.2 := by
    rw [roundHeight, roundRadius_sq]
    have := roundRadius_pos (δ := δ) hR (-z.2)
    field_simp
  rw [this, neg_neg]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The point of the band at the height of a circle is on its image. -/
theorem turnedHeight_mem (hR : 0 < R) (hδ : 0 < δ) (hp : p < k) (hq : k < q) {t : ℝ}
    (ht : |turnedHeight k R δ p q t| < 1) :
    flipBand (roundBand ψ k R δ) (t, turnedHeight k R δ p q t) ∈ ψ '' roundCircle p q := by
  refine ⟨roundPoint k R δ (t + π, -turnedHeight k R δ p q t), ?_, ?_⟩
  · rw [roundCircle, mem_ofPred_eq, roundForm_roundPoint_eq_zero_iff hR hp hq, Real.cos_add_pi,
      turnedHeight, neg_neg, roundRadius_roundHeight hR hδ (rayRadius_pos hp hq _)]
  · rw [flipBand, roundBand, heightClamp_of_abs_le (by simpa using ht.le)]

variable [PreconnectedSpace S]

/-- **The triangle at a round circle.**  In the band about the circle the sets `B` and `C` meet
only the two shifted circles. -/
theorem RoundPosition.exists_triangle (P : RoundPosition k R δ p q p' q') (h : BP.IsDisc ψ O)
    (hO : ∀ θ y, |y| ≤ 2 → roundPoint k R δ (θ, y) ∈ O) {B C : Set S}
    (hB : ∀ z : ℝ × ℝ, |z.2| < 1 → flipBand (roundBand ψ k R δ) z ∈ B →
      flipBand (roundBand ψ k R δ) z ∈ ψ '' (roundCircle p q ∩ O))
    (hC : ∀ z : ℝ × ℝ, |z.2| < 1 → flipBand (roundBand ψ k R δ) z ∈ C →
      flipBand (roundBand ψ k R δ) z ∈ ψ '' (roundCircle p' q' ∩ O)) :
    ∃ L m L' : ℝ, L ∈ Ioo (-π) 0 ∧ m ∈ Ioo L 0 ∧ L' ∈ Ioo 0 π ∧
      IsStrand L m L' (turnedHeight k R δ p q) (turnedHeight k R δ p' q') ∧
      (∀ t ∈ Ioc m 0, 0 < turnedHeight k R δ p' q' t) ∧
      ∃ (Φ : S → ℂ) (Ψ : ℂ → S),
        IsTriangleRegion (strandRegion (flipBand (roundBand ψ k R δ)) L m L'
            (turnedHeight k R δ p q) (turnedHeight k R δ p' q'))
          (strandSide (flipBand (roundBand ψ k R δ)) L m) (B ∪ C) Φ Ψ ∧
        Ψ (-I) = flipBand (roundBand ψ k R δ) (L, 0) ∧
        Ψ I = flipBand (roundBand ψ k R δ) (m, 0) ∧
        Ψ (-1) = flipBand (roundBand ψ k R δ) (L', turnedHeight k R δ p q L') ∧
        (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
          Ψ z ∈ strandSide (flipBand (roundBand ψ k R δ)) L m) ∧
        (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ (fun t => flipBand (roundBand ψ k R δ)
          (t, turnedHeight k R δ p' q' t)) '' Icc m L') ∧
        ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ (fun t => flipBand (roundBand ψ k R δ)
          (t, turnedHeight k R δ p q t)) '' Icc L L' := by
  obtain ⟨L, m, L', hL, hm, hL', hs, hev⟩ := P.exists_isStrand
  obtain ⟨hp', hp, hq', hq⟩ := P.lt_centre
  have hR : 0 < R := P.pos.trans P.lt_radius
  exact ⟨L, m, L', hL, hm, hL', hs, hev,
    (isBand_roundBand h hR P.pos hO).flipBand.exists_strandTriangle hs
      (isPositive_flip_roundBand h hR P.pos hO)
      (t₀ := (L + m) / 2) ⟨left_lt_add_div_two.2 hm.1, add_div_two_lt_right.2 hm.1⟩
      ((contDiff_turnedHeight P.pos hp hq).differentiable (by simp) _)
      (fun z _ hz hzB => eq_turnedHeight_of_mem h hR P.pos hO hp hq hz (hB z hz hzB))
      fun z _ hz hzC => eq_turnedHeight_of_mem h hR P.pos hO hp' hq' hz (hC z hz hzC)⟩

end FloerAnalysis.HS

end
