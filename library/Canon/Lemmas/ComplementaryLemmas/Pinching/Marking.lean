/-
The quadrilateral with a short arc, and the two triangles to which it is pinched, on one square.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Square
import Canon.Lemmas.ComplementaryLemmas.Pinching.Stretch
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The marking of the pinched quadrilateral

The square without its corners is homeomorphic to the region `ζ² (1 - ξ²) ≤ 1` of a vertical strip.
This file describes an ideal quadrilateral by the heights over two opposite sides and half the
difference of the heights over the other two, and maps it homeomorphically to this region. Away
from the short arc between the two sides the map is given by shrinking the heights to those of a
point of an ideal triangle.

## Main definitions

* `Pinching.Region`, `Pinching.regionHomeo`: the region and the square.
* `Pinching.Quad`: the coordinates of an ideal quadrilateral.
* `Pinching.IsMarking`, `Pinching.exists_isMarking`: the map between them.
-/

open Set Topology

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The region `ζ² (1 - ξ²) ≤ 1` of a vertical strip. -/
abbrev Region : Type := {q : ℝ × ℝ // |q.1| ≤ 1 ∧ q.2 ^ 2 * (1 - q.1 ^ 2) ≤ 1}

/-- In the region, the second coordinate is bounded by the inverse of the height of the circle. -/
theorem Region.mul_sqrt_le (q : Region) : |q.1.2| * √(1 - q.1.1 ^ 2) ≤ 1 := by
  have h1 : 0 ≤ 1 - q.1.1 ^ 2 := by
    rw [← sq_abs]
    nlinarith [q.2.1, abs_nonneg q.1.1]
  rw [← abs_of_nonneg (Real.sqrt_nonneg _), ← abs_mul, ← sq_le_one_iff_abs_le_one, mul_pow,
    Real.sq_sqrt h1]
  exact q.2.2

/-- The height of the unit circle over a point of the interval. -/
theorem sqrt_one_sub_sq {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ √(1 - x ^ 2) ∧ √(1 - x ^ 2) ≤ 1 ∧ √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := by
  have h1 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by nlinarith [sq_nonneg x]),
    Real.sq_sqrt (by linarith)⟩

/-- The denominator in the map from the square to the region is positive. -/
theorem Square.one_sub_pos (x : Square) : 0 < 1 - |x.1 1| * (1 - √(1 - x.1 0 ^ 2)) := by
  obtain ⟨x, h0, h1, h⟩ := x
  obtain ⟨hr0, hr1, hr2⟩ := sqrt_one_sub_sq h0
  have := abs_nonneg (x 1)
  rcases h with h | h
  · have h2 : x 0 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 h
    have h3 : 0 < √(1 - x 0 ^ 2) := Real.sqrt_pos.2 (by linarith)
    nlinarith
  · nlinarith

/-- **The region is the square without its corners.** -/
def regionHomeo : Region ≃ₜ Square where
  toFun q := ⟨!₂[q.1.1, q.1.2 / (1 + |q.1.2| * (1 - √(1 - q.1.1 ^ 2)))], by
    obtain ⟨⟨x, z⟩, hx, hz⟩ := q
    obtain ⟨hr0, hr1, hr2⟩ := sqrt_one_sub_sq hx
    have h := Region.mul_sqrt_le ⟨(x, z), hx, hz⟩
    have h0 := abs_nonneg z
    dsimp only at h hr0 hr1 hr2 ⊢
    have hD : 0 < 1 + |z| * (1 - √(1 - x ^ 2)) := by nlinarith
    show |x| ≤ 1 ∧ |z / (1 + |z| * (1 - √(1 - x ^ 2)))| ≤ 1 ∧
      (|x| < 1 ∨ |z / (1 + |z| * (1 - √(1 - x ^ 2)))| < 1)
    rw [abs_div, abs_of_pos hD, div_le_one hD, div_lt_one hD]
    refine ⟨hx, by linarith, ?_⟩
    rcases hx.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · right
      rw [← sq_abs, h1]
      norm_num⟩
  invFun x := ⟨(x.1 0, x.1 1 / (1 - |x.1 1| * (1 - √(1 - x.1 0 ^ 2)))), x.2.1, by
    have hE := x.one_sub_pos
    obtain ⟨x, h0, h1, h⟩ := x
    obtain ⟨hr0, hr1, hr2⟩ := sqrt_one_sub_sq h0
    dsimp only at hE hr0 hr1 hr2 ⊢
    have e : (x 1 / (1 - |x 1| * (1 - √(1 - x 0 ^ 2)))) ^ 2 * (1 - x 0 ^ 2) =
        (x 1 / (1 - |x 1| * (1 - √(1 - x 0 ^ 2))) * √(1 - x 0 ^ 2)) ^ 2 := by
      rw [mul_pow, hr2]
    rw [e, sq_le_one_iff_abs_le_one, abs_mul, abs_div, abs_of_pos hE, abs_of_nonneg hr0,
      div_mul_eq_mul_div, div_le_one hE]
    linarith⟩
  left_inv q := by
    obtain ⟨⟨x, z⟩, hx, hz⟩ := q
    obtain ⟨hr0, hr1, hr2⟩ := sqrt_one_sub_sq hx
    have h0 := abs_nonneg z
    refine Subtype.ext (Prod.ext rfl ?_)
    dsimp only at hr0 hr1 hr2
    have hD : 0 < 1 + |z| * (1 - √(1 - x ^ 2)) := by nlinarith
    show z / (1 + |z| * (1 - √(1 - x ^ 2))) /
      (1 - |z / (1 + |z| * (1 - √(1 - x ^ 2)))| * (1 - √(1 - x ^ 2))) = z
    rw [abs_div, abs_of_pos hD]
    generalize √(1 - x ^ 2) = r at *
    have e : 1 - |z| / (1 + |z| * (1 - r)) * (1 - r) = 1 / (1 + |z| * (1 - r)) := by
      field_simp
      ring
    rw [e]
    field_simp
  right_inv x := by
    have hE := x.one_sub_pos
    obtain ⟨x, h0, h1, h⟩ := x
    refine Subtype.ext (Square.ext_plane rfl ?_)
    dsimp only at hE
    show x 1 / (1 - |x 1| * (1 - √(1 - x 0 ^ 2))) /
      (1 + |x 1 / (1 - |x 1| * (1 - √(1 - x 0 ^ 2)))| * (1 - √(1 - x 0 ^ 2))) = x 1
    rw [abs_div, abs_of_pos hE]
    generalize √(1 - x 0 ^ 2) = r at *
    have e : 1 + |x 1| / (1 - |x 1| * (1 - r)) * (1 - r) = 1 / (1 - |x 1| * (1 - r)) := by
      field_simp
      ring
    rw [e]
    field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ q : Region, 1 + |q.1.2| * (1 - √(1 - q.1.1 ^ 2)) ≠ 0 := fun q => by
      obtain ⟨hr0, hr1, hr2⟩ := sqrt_one_sub_sq q.2.1
      have := abs_nonneg q.1.2
      nlinarith
    fun_prop (disch := exact h)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ x : Square, 1 - |x.1 1| * (1 - √(1 - x.1 0 ^ 2)) ≠ 0 := fun x => x.one_sub_pos.ne'
    fun_prop (disch := exact h)

/-- The coordinates of an ideal quadrilateral: the heights over two opposite sides, and half the
difference of the heights over the other two sides. -/
abbrev Quad (k : ℝ) : Type := {p : ℝ × ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧
  2 * k * |p.2.2| ≤ p.1 + p.2.1 ∧
    4 * k * (p.1 * p.2.1) + (p.1 + p.2.1) ^ 2 = 4 * k * (1 + k) + 4 * k ^ 2 * p.2.2 ^ 2}

variable {σ k : ℝ}

/-- Two heights over opposite sides are not both zero. -/
theorem Quad.add_pos (hk : 0 < k) (p : Quad k) : 0 < p.1.1 + p.1.2.1 := by
  obtain ⟨⟨a, c, w⟩, ha, hc, -, he⟩ := p
  dsimp only at *
  refine lt_of_le_of_ne (add_nonneg ha hc) fun h => ?_
  obtain rfl : a = 0 := by linarith
  obtain rfl : c = 0 := by linarith
  have : 0 < 4 * k * (1 + k) + 4 * k ^ 2 * w ^ 2 := by positivity
  simp at he
  linarith

/-- The largest of the two heights at a point of the band, by the coordinate across it. -/
def bandHeight (σ x : ℝ) : ℝ := σ / (1 + |x|)

/-- The half width of the band. -/
def bandWidth (σ k x : ℝ) : ℝ :=
  √(bandHeight σ x ^ 2 * (1 + k - k * x ^ 2) - k * (1 + k)) / k

/-- The band about the short arc, mapped to the region. -/
def toBand (σ k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - p.2.1) / (p.1 + p.2.1), p.2.2 * (bandHeight σ ((p.1 - p.2.1) / (p.1 + p.2.1)) /
    bandWidth σ k ((p.1 - p.2.1) / (p.1 + p.2.1))))

/-- The band about the short arc, by the coordinates in the region. -/
def ofBand (σ k : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w := q.2 * (bandWidth σ k q.1 / bandHeight σ q.1)
  let s := √((k * (1 + k) + k ^ 2 * w ^ 2) / (1 + k - k * q.1 ^ 2))
  (s * (1 + q.1), s * (1 - q.1), w)

/-- The band has positive height. -/
theorem bandHeight_pos (hσ : 0 < σ) (x : ℝ) : 0 < bandHeight σ x :=
  div_pos hσ (by positivity)

/-- The band has positive width. -/
theorem bandWidth_pos (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4) {x : ℝ}
    (hx : |x| ≤ 1) : 0 < bandHeight σ x ^ 2 * (1 + k - k * x ^ 2) - k * (1 + k) ∧
      0 < bandWidth σ k x := by
  have h1 : σ / 2 ≤ bandHeight σ x :=
    div_le_div_of_nonneg_left hσ.le (by positivity) (by linarith)
  have h2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  have h3 : σ ^ 2 / 4 ≤ bandHeight σ x ^ 2 := by nlinarith
  have h4 : 1 ≤ 1 + k - k * x ^ 2 := by nlinarith
  have h5 : 0 < bandHeight σ x ^ 2 * (1 + k - k * x ^ 2) - k * (1 + k) := by
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (bandHeight σ x))
    have h7 : k ≤ 1 := by nlinarith
    nlinarith
  exact ⟨h5, div_pos (Real.sqrt_pos.2 h5) hk⟩

/-- The square of the half width of the band. -/
theorem bandWidth_sq (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4) {x : ℝ}
    (hx : |x| ≤ 1) : k ^ 2 * bandWidth σ k x ^ 2 =
      bandHeight σ x ^ 2 * (1 + k - k * x ^ 2) - k * (1 + k) := by
  rw [bandWidth, div_pow, Real.sq_sqrt (bandWidth_pos hσ hk hk' hσ' hx).1.le]
  field_simp

/-- The coordinate across the band, and the mean of the two heights. -/
theorem Quad.mean (hk : 0 < k) (p : Quad k) : ∃ s x : ℝ, 0 < s ∧ |x| ≤ 1 ∧
    (p.1.1 - p.1.2.1) / (p.1.1 + p.1.2.1) = x ∧ p.1.1 = s * (1 + x) ∧ p.1.2.1 = s * (1 - x) ∧
      s ^ 2 * (1 + k - k * x ^ 2) = k * (1 + k) + k ^ 2 * p.1.2.2 ^ 2 := by
  obtain ⟨p, ha, hc, hw, he⟩ := p
  have h0 := Quad.add_pos hk ⟨p, ha, hc, hw, he⟩
  dsimp only at h0 ⊢
  refine ⟨(p.1 + p.2.1) / 2, (p.1 - p.2.1) / (p.1 + p.2.1), by linarith, ?_, rfl, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos h0, div_le_one h0, abs_le]
    constructor <;> linarith
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    linear_combination he

/-- The map of the band, and back. -/
theorem toBand_spec (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4)
    (p : Quad k) (h : max p.1.1 p.1.2.1 ≤ σ) :
    |(toBand σ k p.1).1| ≤ 1 ∧ |(toBand σ k p.1).2| * (1 + |(toBand σ k p.1).1|) ≤ σ ∧
      ofBand σ k (toBand σ k p.1) = p.1 := by
  obtain ⟨s, x, hs, hx, hpx, ha, hc, he⟩ := p.mean hk
  have hZ := bandHeight_pos hσ x
  obtain ⟨hW', hW⟩ := bandWidth_pos hσ hk hk' hσ' hx
  have hWsq := bandWidth_sq hσ hk hk' hσ' hx
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  have hsZ : s ≤ bandHeight σ x := by
    rw [bandHeight, le_div_iff₀ (by positivity)]
    rw [ha, hc, max_le_iff] at h
    rcases abs_cases x with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> linarith
  have hwW : |p.1.2.2| ≤ bandWidth σ k x := by
    refine abs_le_of_sq_le_sq ?_ hW.le
    have h1 : 0 ≤ 1 + k - k * x ^ 2 := by nlinarith
    have h2 : k ^ 2 * p.1.2.2 ^ 2 ≤ k ^ 2 * bandWidth σ k x ^ 2 := by
      rw [hWsq]
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsZ 2) h1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have e : toBand σ k p.1 = (x, p.1.2.2 * (bandHeight σ x / bandWidth σ k x)) := by
    rw [toBand, hpx]
  rw [e]
  refine ⟨hx, ?_, ?_⟩
  · have h1 : |p.1.2.2 * (bandHeight σ x / bandWidth σ k x)| ≤ bandHeight σ x := by
      rw [abs_mul, abs_of_pos (div_pos hZ hW), ← mul_div_assoc, div_le_iff₀ hW, mul_comm]
      exact mul_le_mul_of_nonneg_left hwW hZ.le
    have h2 : bandHeight σ x * (1 + |x|) = σ := div_mul_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq h2
  · have h1 : p.1.2.2 * (bandHeight σ x / bandWidth σ k x) *
        (bandWidth σ k x / bandHeight σ x) = p.1.2.2 := by
      field_simp
    have h2 : 0 < 1 + k - k * x ^ 2 := by nlinarith
    have h3 : √((k * (1 + k) + k ^ 2 * p.1.2.2 ^ 2) / (1 + k - k * x ^ 2)) = s := by
      rw [← he, mul_div_cancel_right₀ _ h2.ne', Real.sqrt_sq hs.le]
    simp only [ofBand, h1, h3]
    exact Prod.ext ha.symm (Prod.ext hc.symm rfl)

/-- The inverse map of the band. -/
theorem ofBand_spec (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4)
    (q : Region) (h : |q.1.2| * (1 + |q.1.1|) ≤ σ) :
    ∃ hp, max (ofBand σ k q.1).1 (ofBand σ k q.1).2.1 ≤ σ ∧
      toBand σ k (⟨ofBand σ k q.1, hp⟩ : Quad k).1 = q.1 := by
  obtain ⟨⟨x, z⟩, hx, hz⟩ := q
  dsimp only at h hx
  have hZ := bandHeight_pos hσ x
  obtain ⟨hW', hW⟩ := bandWidth_pos hσ hk hk' hσ' hx
  have hWsq := bandWidth_sq hσ hk hk' hσ' hx
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  have hZσ : bandHeight σ x * (1 + |x|) = σ := div_mul_cancel₀ _ (by positivity)
  have hzZ : |z| ≤ bandHeight σ x := by
    rwa [bandHeight, le_div_iff₀ (by positivity)]
  obtain ⟨w, hw⟩ : ∃ w, w = z * (bandWidth σ k x / bandHeight σ x) := ⟨_, rfl⟩
  have hwW : |w| ≤ bandWidth σ k x := by
    rw [hw, abs_mul, abs_of_pos (div_pos hW hZ), ← mul_div_assoc, div_le_iff₀ hZ, mul_comm]
    exact mul_le_mul_of_nonneg_left hzZ hW.le
  have hN : 1 ≤ 1 + k - k * x ^ 2 := by nlinarith
  have hN' : 1 + k - k * x ^ 2 ≤ 1 + k := by nlinarith [mul_nonneg hk.le (sq_nonneg x)]
  have hw2 : k ^ 2 * w ^ 2 ≤ k ^ 2 * bandWidth σ k x ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg w) hwW 2
    rw [sq_abs] at this
    exact mul_le_mul_of_nonneg_left this (sq_nonneg k)
  obtain ⟨s, hs⟩ : ∃ s, s = √((k * (1 + k) + k ^ 2 * w ^ 2) / (1 + k - k * x ^ 2)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.2 (div_pos (by positivity) (by linarith))
  have hs2 : s ^ 2 * (1 + k - k * x ^ 2) = k * (1 + k) + k ^ 2 * w ^ 2 := by
    rw [hs, Real.sq_sqrt (div_nonneg (by positivity) (by linarith)),
      div_mul_cancel₀ _ (by linarith)]
  have hsZ : s ≤ bandHeight σ x := by
    refine le_of_sq_le_sq (le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hN)) hZ.le
    linarith
  have e : ofBand σ k (x, z) = (s * (1 + x), s * (1 - x), w) := by
    rw [hs, hw]
    rfl
  obtain ⟨hx1, hx1'⟩ := abs_le.1 hx
  have hkw : k * |w| ≤ s := by
    have h1 : bandHeight σ x ≤ 1 := by nlinarith [abs_nonneg x]
    have h2 : bandHeight σ x ^ 2 ≤ 1 := pow_le_one₀ hZ.le h1
    have h3 : k ^ 2 * w ^ 2 ≤ 1 + k := by nlinarith [mul_pos hk (by linarith : 0 < 1 + k)]
    refine le_of_sq_le_sq (le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 + k)) hs0.le
    rw [mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hN' (sq_nonneg s), mul_le_mul_of_nonneg_left h3 hk.le]
  rw [e]
  refine ⟨⟨mul_nonneg hs0.le (by linarith), mul_nonneg hs0.le (by linarith), ?_, ?_⟩, ?_, ?_⟩
  · show 2 * k * |w| ≤ s * (1 + x) + s * (1 - x)
    linarith
  · show 4 * k * (s * (1 + x) * (s * (1 - x))) + (s * (1 + x) + s * (1 - x)) ^ 2 =
      4 * k * (1 + k) + 4 * k ^ 2 * w ^ 2
    linear_combination 4 * hs2
  · show max (s * (1 + x)) (s * (1 - x)) ≤ σ
    rw [← hZσ]
    refine max_le (mul_le_mul hsZ ?_ (by linarith) hZ.le) (mul_le_mul hsZ ?_ (by linarith) hZ.le)
    · linarith [le_abs_self x]
    · linarith [neg_le_abs x]
  · have hξ : (s * (1 + x) - s * (1 - x)) / (s * (1 + x) + s * (1 - x)) = x := by
      field_simp
      ring
    show ((s * (1 + x) - s * (1 - x)) / (s * (1 + x) + s * (1 - x)), w * (_ / _)) = (x, z)
    rw [hξ, hw]
    refine Prod.ext rfl ?_
    show z * (bandWidth σ k x / bandHeight σ x) * (bandHeight σ x / bandWidth σ k x) = z
    field_simp

/-- The heights over three sides of the quadrilateral, on the side of the arc of the point. -/
def farPoint (k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, (p.1 + p.2.1) / (2 * k) - |p.2.2|, p.2.1)

/-- The heights over the sides of the triangle, by the coordinates in the region. -/
def triPoint (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (|q.2| * (1 + q.1), (1 - |q.2| ^ 2 * (1 - q.1 ^ 2)) / (2 * |q.2|), |q.2| * (1 - q.1))

/-- The far part of the quadrilateral, mapped to the region with a shrinking factor `r`. -/
def toFar (σ k : ℝ) (r : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let t := stretchAll σ (r (farPoint k p)) (farPoint k p)
  ((t.1 - t.2.2) / (t.1 + t.2.2), p.2.2 / |p.2.2| * ((t.1 + t.2.2) / 2))

/-- The far part of the quadrilateral, by the coordinates in the region, with a stretching factor
`s`. -/
def ofFar (σ k : ℝ) (s : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let t := stretchAll σ (s (triPoint q)) (triPoint q)
  (t.1, t.2.2, q.2 / |q.2| * ((t.1 + t.2.2) / (2 * k) - t.2.1))

/-- The heights at a point of the far part. -/
theorem farPoint_mem (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4)
    (p : Quad k) (h : σ ≤ max p.1.1 p.1.2.1) : farPoint k p.1 ∈ farPart σ k ∧ p.1.2.2 ≠ 0 := by
  obtain ⟨p, ha, hc, hw, he⟩ := p
  dsimp only at h ⊢
  have hsq := sq_abs p.2.2
  have e : 2 * k * ((p.1 + p.2.1) / (2 * k) - |p.2.2|) = p.1 + p.2.1 - 2 * k * |p.2.2| := by
    field_simp
  constructor
  · refine ⟨ha, ?_, hc, le_max_iff.1 h, ?_, ?_⟩
    · show 0 ≤ (p.1 + p.2.1) / (2 * k) - |p.2.2|
      rw [sub_nonneg, le_div_iff₀ (by positivity)]
      linarith
    · show 2 * k * ((p.1 + p.2.1) / (2 * k) - |p.2.2|) ≤ p.1 + p.2.1
      rw [e]
      have : 0 ≤ 2 * k * |p.2.2| := by positivity
      linarith
    · show p.1 * ((p.1 + p.2.1) / (2 * k) - |p.2.2|) +
        ((p.1 + p.2.1) / (2 * k) - |p.2.2|) * p.2.1 + p.2.1 * p.1 =
          1 + k + k * ((p.1 + p.2.1) / (2 * k) - |p.2.2|) ^ 2
      field_simp
      linear_combination he - 4 * k ^ 2 * hsq
  · intro hw0
    rw [hw0] at he
    have h1 : σ ≤ p.1 + p.2.1 := by rcases le_max_iff.1 h with h | h <;> linarith
    have h2 : σ ^ 2 ≤ (p.1 + p.2.1) ^ 2 := pow_le_pow_left₀ hσ.le h1 2
    have h3 := mul_nonneg hk.le (mul_nonneg ha hc)
    have h4 : k ≤ 1 := by nlinarith
    have h5 : 4 * k * (1 + k) ≤ 8 * k := by nlinarith
    have h6 := pow_pos hσ 2
    linarith

/-- The heights of the triangle at a point of the region. -/
theorem triPoint_mem (hσ : 0 < σ) (q : Region) (h : σ ≤ |q.1.2| * (1 + |q.1.1|)) :
    triPoint q.1 ∈ triangleFarPart σ ∧ q.1.2 ≠ 0 := by
  obtain ⟨⟨x, z⟩, hx, hz⟩ := q
  dsimp only at h hx hz ⊢
  have hz0 : z ≠ 0 := fun hz0 => by
    rw [hz0, abs_zero, zero_mul] at h
    exact absurd hσ (not_lt.2 h)
  have hz1 : 0 < |z| := abs_pos.2 hz0
  obtain ⟨hx1, hx1'⟩ := abs_le.1 hx
  refine ⟨⟨mul_nonneg hz1.le (by linarith), div_nonneg ?_ (by positivity),
    mul_nonneg hz1.le (by linarith), ?_, ?_⟩, hz0⟩
  · show 0 ≤ 1 - |z| ^ 2 * (1 - x ^ 2)
    rw [sq_abs]
    linarith
  · show σ ≤ |z| * (1 + x) ∨ σ ≤ |z| * (1 - x)
    rcases abs_cases x with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (by rwa [h1] at h)
    · exact Or.inr (by rwa [h1, ← sub_eq_add_neg] at h)
  · show |z| * (1 + x) * ((1 - |z| ^ 2 * (1 - x ^ 2)) / (2 * |z|)) +
      (1 - |z| ^ 2 * (1 - x ^ 2)) / (2 * |z|) * (|z| * (1 - x)) +
        |z| * (1 - x) * (|z| * (1 + x)) = 1
    field_simp
    ring

/-- The coordinates in the region of the heights of a triangle. -/
theorem triPoint_eq {t : ℝ × ℝ × ℝ} (ht : pairSum t.1 t.2.1 t.2.2 = 1) (h0 : 0 < t.1 + t.2.2)
    {e : ℝ} (he : |e| = 1) :
    triPoint ((t.1 - t.2.2) / (t.1 + t.2.2), e * ((t.1 + t.2.2) / 2)) = t := by
  have h1 : |e * ((t.1 + t.2.2) / 2)| = (t.1 + t.2.2) / 2 := by
    rw [abs_mul, he, one_mul, abs_of_pos (by linarith)]
  simp only [triPoint, h1]
  rw [pairSum] at ht
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (t.1 + t.2.2) / 2 * (1 + (t.1 - t.2.2) / (t.1 + t.2.2)) = t.1
    field_simp
    ring
  · show (1 - ((t.1 + t.2.2) / 2) ^ 2 * (1 - ((t.1 - t.2.2) / (t.1 + t.2.2)) ^ 2)) /
      (2 * ((t.1 + t.2.2) / 2)) = t.2.1
    field_simp
    linear_combination -4 * ht
  · show (t.1 + t.2.2) / 2 * (1 - (t.1 - t.2.2) / (t.1 + t.2.2)) = t.2.2
    field_simp
    ring

/-- The coordinates of the heights in the far part. -/
theorem farPoint_eq (hk : 0 < k) {t : ℝ × ℝ × ℝ} (ht : 2 * k * t.2.1 ≤ t.1 + t.2.2)
    {e : ℝ} (he : |e| = 1) :
    farPoint k (t.1, t.2.2, e * ((t.1 + t.2.2) / (2 * k) - t.2.1)) = t := by
  have h1 : |e * ((t.1 + t.2.2) / (2 * k) - t.2.1)| = (t.1 + t.2.2) / (2 * k) - t.2.1 := by
    rw [abs_mul, he, one_mul, abs_of_nonneg]
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  simp only [farPoint, h1, sub_sub_cancel]

/-- The map of the far part, and back. -/
theorem toFar_spec (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4)
    {r s : ℝ × ℝ × ℝ → ℝ}
    (hr : ∀ p ∈ farPart σ k, r p ∈ Icc (1 / 2) 1 ∧ stretchAll σ (r p) p ∈ triangleFarPart σ ∧
      s (stretchAll σ (r p) p) = (r p)⁻¹) (p : Quad k) (h : σ ≤ max p.1.1 p.1.2.1) :
    |(toFar σ k r p.1).1| ≤ 1 ∧ (toFar σ k r p.1).2 ^ 2 * (1 - (toFar σ k r p.1).1 ^ 2) ≤ 1 ∧
      triPoint (toFar σ k r p.1) = stretchAll σ (r (farPoint k p.1)) (farPoint k p.1) ∧
      (|(toFar σ k r p.1).2| * (1 + |(toFar σ k r p.1).1|) ≤ σ ↔ max p.1.1 p.1.2.1 ≤ σ) ∧
      ofFar σ k s (toFar σ k r p.1) = p.1 := by
  obtain ⟨hp, hw⟩ := farPoint_mem hσ hk hk' hσ' p h
  obtain ⟨hr1, hr2, hr3⟩ := hr _ hp
  have hr0 : 0 < r (farPoint k p.1) := by linarith [hr1.1]
  obtain ⟨t, ht⟩ : ∃ t, t = stretchAll σ (r (farPoint k p.1)) (farPoint k p.1) := ⟨_, rfl⟩
  have hwa : |p.1.2.2| ≠ 0 := abs_ne_zero.2 hw
  have hsgn : |(p.1.2.2 / |p.1.2.2|)| = 1 := by rw [abs_div, abs_abs, div_self hwa]
  rw [← ht] at hr2 hr3 ⊢
  obtain ⟨ha, hb, hc, hor, hsum⟩ := hr2
  have h0 : 0 < t.1 + t.2.2 := by rcases hor with h | h <;> linarith
  have e : toFar σ k r p.1 = ((t.1 - t.2.2) / (t.1 + t.2.2),
      p.1.2.2 / |p.1.2.2| * ((t.1 + t.2.2) / 2)) := by
    rw [ht]
    rfl
  have htri := triPoint_eq hsum h0 hsgn
  rw [← e] at htri
  have hz : (toFar σ k r p.1).2 ^ 2 = ((t.1 + t.2.2) / 2) ^ 2 := by
    rw [e, mul_pow, ← sq_abs (p.1.2.2 / _), hsgn, one_pow, one_mul]
  have hza : |(toFar σ k r p.1).2| = (t.1 + t.2.2) / 2 := by
    rw [e, abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
  refine ⟨?_, ?_, htri, ?_, ?_⟩
  · rw [e, abs_div, abs_of_pos h0, div_le_one h0, abs_le]
    constructor <;> linarith
  · rw [hz, e]
    have : ((t.1 + t.2.2) / 2) ^ 2 * (1 - ((t.1 - t.2.2) / (t.1 + t.2.2)) ^ 2) = t.1 * t.2.2 := by
      field_simp
      ring
    rw [this]
    rw [pairSum] at hsum
    nlinarith [mul_nonneg ha hb, mul_nonneg hb hc]
  · have h1 : |(toFar σ k r p.1).2| * (1 + |(toFar σ k r p.1).1|) = max t.1 t.2.2 := by
      rw [hza, e, abs_div, abs_of_pos h0]
      rcases le_total t.1 t.2.2 with h2 | h2
      · rw [max_eq_right h2, abs_of_nonpos (by linarith)]
        field_simp
        ring
      · rw [max_eq_left h2, abs_of_nonneg (by linarith)]
        field_simp
        ring
    rw [h1, ht]
    simp only [max_le_iff]
    exact and_congr (stretch_le_iff hr0) (stretch_le_iff hr0)
  · have h1 : (toFar σ k r p.1).2 / |(toFar σ k r p.1).2| = p.1.2.2 / |p.1.2.2| := by
      rw [hza, e, mul_div_assoc, div_self (by linarith), mul_one]
    have h2 : stretchAll σ (s t) t = farPoint k p.1 := by
      rw [hr3, ht, stretchAll_inv_stretchAll hr0]
    simp only [ofFar, htri, h1, h2]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show p.1.2.2 / |p.1.2.2| * ((p.1.1 + p.1.2.1) / (2 * k) -
      ((p.1.1 + p.1.2.1) / (2 * k) - |p.1.2.2|)) = p.1.2.2
    rw [sub_sub_cancel, div_mul_cancel₀ _ hwa]

/-- The inverse map of the far part. -/
theorem ofFar_spec (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4)
    {r s : ℝ × ℝ × ℝ → ℝ}
    (hs : ∀ q ∈ triangleFarPart σ, s q ∈ Icc 1 2 ∧ stretchAll σ (s q) q ∈ farPart σ k ∧
      r (stretchAll σ (s q) q) = (s q)⁻¹) (q : Region) (h : σ ≤ |q.1.2| * (1 + |q.1.1|)) :
    ∃ hp, σ ≤ max (ofFar σ k s q.1).1 (ofFar σ k s q.1).2.1 ∧
      toFar σ k r (⟨ofFar σ k s q.1, hp⟩ : Quad k).1 = q.1 := by
  obtain ⟨hq, hz⟩ := triPoint_mem hσ q h
  obtain ⟨hs1, hs2, hs3⟩ := hs _ hq
  have hs0 : 0 < s (triPoint q.1) := by linarith [hs1.1]
  obtain ⟨t, ht⟩ : ∃ t, t = stretchAll σ (s (triPoint q.1)) (triPoint q.1) := ⟨_, rfl⟩
  have hza : |q.1.2| ≠ 0 := abs_ne_zero.2 hz
  have hsgn : |(q.1.2 / |q.1.2|)| = 1 := by rw [abs_div, abs_abs, div_self hza]
  rw [← ht] at hs2 hs3
  obtain ⟨ha, hb, hc, hor, hle, hsum⟩ := hs2
  have e : ofFar σ k s q.1 = (t.1, t.2.2, q.1.2 / |q.1.2| * ((t.1 + t.2.2) / (2 * k) - t.2.1)) := by
    rw [ht]
    rfl
  have hfar := farPoint_eq hk hle hsgn
  rw [← e] at hfar
  have hnn : 0 < (t.1 + t.2.2) / (2 * k) - t.2.1 := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_ne (by linarith) fun h1 => ?_
    have h2 : σ ≤ t.1 + t.2.2 := by rcases hor with h | h <;> linarith
    have h3 : σ ^ 2 ≤ (t.1 + t.2.2) ^ 2 := pow_le_pow_left₀ hσ.le h2 2
    have h4 : k * t.2.1 ^ 2 ≤ 1 + k := by
      rw [pairSum] at hsum
      nlinarith [mul_nonneg hc ha]
    have h5 : k ≤ 1 := by nlinarith
    have h6 := pow_pos hσ 2
    rw [← h1] at h3
    nlinarith [mul_le_mul_of_nonneg_left h4 hk.le]
  have hw : (ofFar σ k s q.1).2.2 / |(ofFar σ k s q.1).2.2| = q.1.2 / |q.1.2| := by
    rw [e, abs_mul, hsgn, one_mul, abs_of_pos hnn, mul_div_assoc, div_self hnn.ne', mul_one]
  have hwsq : (ofFar σ k s q.1).2.2 ^ 2 = ((t.1 + t.2.2) / (2 * k) - t.2.1) ^ 2 := by
    rw [e, mul_pow, ← sq_abs (q.1.2 / _), hsgn, one_pow, one_mul]
  have hwa : |(ofFar σ k s q.1).2.2| = (t.1 + t.2.2) / (2 * k) - t.2.1 := by
    rw [e, abs_mul, hsgn, one_mul, abs_of_pos hnn]
  have e1 : (ofFar σ k s q.1).1 = t.1 := by rw [e]
  have e2 : (ofFar σ k s q.1).2.1 = t.2.2 := by rw [e]
  refine ⟨⟨by rwa [e1], by rwa [e2], ?_, ?_⟩, ?_, ?_⟩
  · rw [hwa, e1, e2]
    have : 2 * k * ((t.1 + t.2.2) / (2 * k) - t.2.1) = t.1 + t.2.2 - 2 * k * t.2.1 := by
      field_simp
    rw [this]
    have := mul_nonneg (mul_nonneg zero_le_two hk.le) hb
    linarith
  · rw [hwsq, e1, e2]
    rw [pairSum] at hsum
    field_simp
    linear_combination 16 * k * hsum
  · rw [e1, e2]
    exact le_max_iff.2 hor
  · have h2 : stretchAll σ (r t) t = triPoint q.1 := by
      rw [hs3, ht, stretchAll_inv_stretchAll hs0]
    simp only [toFar, hfar, hw, h2]
    have h3 : |q.1.2| * (1 + q.1.1) + |q.1.2| * (1 - q.1.1) = 2 * |q.1.2| := by ring
    refine Prod.ext ?_ ?_
    · show (|q.1.2| * (1 + q.1.1) - |q.1.2| * (1 - q.1.1)) /
        (|q.1.2| * (1 + q.1.1) + |q.1.2| * (1 - q.1.1)) = q.1.1
      rw [h3]
      field_simp
      ring
    · show q.1.2 / |q.1.2| * ((|q.1.2| * (1 + q.1.1) + |q.1.2| * (1 - q.1.1)) / 2) = q.1.2
      rw [h3]
      field_simp

/-- The two maps agree on the boundary of the band. -/
theorem toBand_eq_toFar (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4)
    (r : ℝ × ℝ × ℝ → ℝ) (p : Quad k) (h : max p.1.1 p.1.2.1 = σ) :
    toBand σ k p.1 = toFar σ k r p.1 := by
  obtain ⟨s, x, hs, hx, hpx, ha, hc, he⟩ := p.mean hk
  obtain ⟨hW', hW⟩ := bandWidth_pos hσ hk hk' hσ' hx
  have hWsq := bandWidth_sq hσ hk hk' hσ' hx
  have hZ : bandHeight σ x = s := by
    rw [bandHeight, ← h, ha, hc]
    rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, max_eq_left (by nlinarith), mul_div_cancel_right₀ _ (by linarith)]
    · rw [h1, max_eq_right (by nlinarith), ← sub_eq_add_neg, mul_div_cancel_right₀ _ (by linarith)]
  have hw : |p.1.2.2| = bandWidth σ k x := by
    rw [← abs_of_pos hW, ← sq_eq_sq_iff_abs_eq_abs]
    refine mul_left_cancel₀ (pow_ne_zero 2 hk.ne') ?_
    rw [hWsq, hZ, he]
    ring
  have h1 : p.1.1 ≤ σ := h ▸ le_max_left _ _
  have h2 : p.1.2.1 ≤ σ := h ▸ le_max_right _ _
  have e1 : toFar σ k r p.1 = ((p.1.1 - p.1.2.1) / (p.1.1 + p.1.2.1),
      p.1.2.2 / |p.1.2.2| * ((p.1.1 + p.1.2.1) / 2)) := by
    simp only [toFar, stretchAll, farPoint, stretch_of_le h1, stretch_of_le h2]
  rw [e1, toBand, hpx, hw, hZ, ha, hc]
  refine Prod.ext rfl ?_
  show p.1.2.2 * (s / bandWidth σ k x) =
    p.1.2.2 / bandWidth σ k x * ((s * (1 + x) + s * (1 - x)) / 2)
  ring

/-- The map of the band is continuous. -/
theorem continuous_toBand (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4) :
    Continuous fun p : Quad k => toBand σ k p.1 := by
  have h1 : ∀ p : Quad k, p.1.1 + p.1.2.1 ≠ 0 := fun p => (p.add_pos hk).ne'
  have h2 : ∀ p : Quad k, bandWidth σ k ((p.1.1 - p.1.2.1) / (p.1.1 + p.1.2.1)) ≠ 0 := fun p => by
    obtain ⟨s, x, hs, hx, hpx, -⟩ := p.mean hk
    rw [hpx]
    exact (bandWidth_pos hσ hk hk' hσ' hx).2.ne'
  have h3 : ∀ x : ℝ, 1 + |x| ≠ 0 := fun x => by positivity
  have c1 : Continuous fun p : Quad k => (p.1.1 - p.1.2.1) / (p.1.1 + p.1.2.1) := by
    fun_prop (disch := exact h1)
  have c2 : Continuous (bandHeight σ) := by
    unfold bandHeight
    fun_prop (disch := exact h3)
  have c3 : Continuous (bandWidth σ k) := by
    unfold bandWidth
    fun_prop
  exact c1.prodMk ((by fun_prop : Continuous fun p : Quad k => p.1.2.2).mul
    ((c2.comp c1).div (c3.comp c1) h2))

/-- The inverse map of the band is continuous. -/
theorem continuous_ofBand (hσ : 0 < σ) (hk : 0 < k) :
    Continuous fun q : Region => ofBand σ k q.1 := by
  have h1 : ∀ q : Region, bandHeight σ q.1.1 ≠ 0 := fun q => (bandHeight_pos hσ _).ne'
  have h2 : ∀ q : Region, 1 + k - k * q.1.1 ^ 2 ≠ 0 := fun q => by
    have := (sq_le_one_iff_abs_le_one _).2 q.2.1
    nlinarith
  have h3 : ∀ x : ℝ, 1 + |x| ≠ 0 := fun x => by positivity
  have c2 : Continuous (bandHeight σ) := by
    unfold bandHeight
    fun_prop (disch := exact h3)
  have c3 : Continuous (bandWidth σ k) := by
    unfold bandWidth
    fun_prop
  have c1 : Continuous fun q : Region => q.1.1 := by fun_prop
  have c4 : Continuous fun q : Region => q.1.2 * (bandWidth σ k q.1.1 / bandHeight σ q.1.1) :=
    (by fun_prop : Continuous fun q : Region => q.1.2).mul ((c3.comp c1).div (c2.comp c1) h1)
  have c5 : Continuous fun q : Region => √((k * (1 + k) + k ^ 2 *
      (q.1.2 * (bandWidth σ k q.1.1 / bandHeight σ q.1.1)) ^ 2) / (1 + k - k * q.1.1 ^ 2)) :=
    ((continuous_const.add (continuous_const.mul (c4.pow 2))).div (by fun_prop) h2).sqrt
  exact (c5.mul (continuous_const.add c1)).prodMk ((c5.mul (continuous_const.sub c1)).prodMk c4)

/-- Stretching three numbers by a factor that depends continuously on a parameter. -/
theorem ContinuousOn.stretchAll {α : Type*} [TopologicalSpace α] {s : Set α} {f : α → ℝ}
    {g : α → ℝ × ℝ × ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => stretchAll σ (f x) (g x)) s := by
  unfold Pinching.stretchAll Pinching.stretch
  fun_prop

/-- The map of the far part is continuous. -/
theorem continuousOn_toFar (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4)
    {r : ℝ × ℝ × ℝ → ℝ} (hrc : ContinuousOn r (farPart σ k))
    (hr : ∀ p ∈ farPart σ k, r p ∈ Icc (1 / 2) 1 ∧ stretchAll σ (r p) p ∈ triangleFarPart σ) :
    ContinuousOn (fun p : Quad k => toFar σ k r p.1) {p | σ ≤ max p.1.1 p.1.2.1} := by
  have c1 : Continuous fun p : Quad k => farPoint k p.1 := by
    unfold farPoint
    fun_prop
  have c2 := ContinuousOn.stretchAll (σ := σ)
    (hrc.comp c1.continuousOn fun p hp => (farPoint_mem hσ hk hk' hσ' p hp).1)
    (c1.continuousOn (s := {p : Quad k | σ ≤ max p.1.1 p.1.2.1}))
  have h1 : ∀ p ∈ {p : Quad k | σ ≤ max p.1.1 p.1.2.1},
      (stretchAll σ (r (farPoint k p.1)) (farPoint k p.1)).1 +
        (stretchAll σ (r (farPoint k p.1)) (farPoint k p.1)).2.2 ≠ 0 := fun p hp => by
    obtain ⟨ha, -, hc, hor, -⟩ := (hr _ (farPoint_mem hσ hk hk' hσ' p hp).1).2
    rcases hor with h | h <;> linarith
  have h2 : ∀ p ∈ {p : Quad k | σ ≤ max p.1.1 p.1.2.1}, |p.1.2.2| ≠ 0 := fun p hp =>
    abs_ne_zero.2 (farPoint_mem hσ hk hk' hσ' p hp).2
  have c3 : ContinuousOn (fun p : Quad k => p.1.2.2) {p | σ ≤ max p.1.1 p.1.2.1} := by fun_prop
  exact ((c2.fst.sub c2.snd.snd).div (c2.fst.add c2.snd.snd) h1).prodMk
    ((c3.div c3.abs h2).mul ((c2.fst.add c2.snd.snd).div_const 2))

/-- The inverse map of the far part is continuous. -/
theorem continuousOn_ofFar (hσ : 0 < σ) {s : ℝ × ℝ × ℝ → ℝ}
    (hsc : ContinuousOn s (triangleFarPart σ)) :
    ContinuousOn (fun q : Region => ofFar σ k s q.1) {q | σ ≤ |q.1.2| * (1 + |q.1.1|)} := by
  have h2 : ∀ q ∈ {q : Region | σ ≤ |q.1.2| * (1 + |q.1.1|)}, |q.1.2| ≠ 0 := fun q hq =>
    abs_ne_zero.2 (triPoint_mem hσ q hq).2
  have c3 : ContinuousOn (fun q : Region => q.1.2) {q | σ ≤ |q.1.2| * (1 + |q.1.1|)} := by fun_prop
  have c4 : ContinuousOn (fun q : Region => q.1.1) {q | σ ≤ |q.1.2| * (1 + |q.1.1|)} := by fun_prop
  have c1 : ContinuousOn (fun q : Region => triPoint q.1) {q | σ ≤ |q.1.2| * (1 + |q.1.1|)} :=
    (c3.abs.mul (continuousOn_const.add c4)).prodMk
      (((continuousOn_const.sub ((c3.abs.pow 2).mul (continuousOn_const.sub (c4.pow 2)))).div
        (continuousOn_const.mul c3.abs) fun q hq => mul_ne_zero two_ne_zero (h2 q hq)).prodMk
        (c3.abs.mul (continuousOn_const.sub c4)))
  have c2 := ContinuousOn.stretchAll (σ := σ)
    (hsc.comp c1 fun q hq => (triPoint_mem hσ q hq).1) c1
  exact c2.fst.prodMk (c2.snd.snd.prodMk ((c3.div c3.abs h2).mul
    (((c2.fst.add c2.snd.snd).div_const _).sub c2.snd.fst)))

/-- **A marking of the quadrilateral** maps the coordinates of an ideal quadrilateral with a short
arc homeomorphically to the region. Away from the arc, the heights are shrunk to those of a point of
an ideal triangle; the points close to both ends of the arc stay close to them. -/
structure IsMarking (σ k : ℝ) (e : Quad k ≃ₜ Region) : Prop where
  band : ∀ p : Quad k, max p.1.1 p.1.2.1 < σ → |(e p).1.2| * (1 + |(e p).1.1|) < σ ∧
    (e p).1.1 = (p.1.1 - p.1.2.1) / (p.1.1 + p.1.2.1)
  far : ∀ p : Quad k, σ ≤ max p.1.1 p.1.2.1 → ∃ t ∈ Icc (1 / 2 : ℝ) 1,
    farPoint k p.1 ∈ farPart σ k ∧ stretchAll σ t (farPoint k p.1) ∈ triangleFarPart σ ∧
      triPoint (e p).1 = stretchAll σ t (farPoint k p.1) ∧ 0 < (e p).1.2 * p.1.2.2

/-- A quadrilateral with a short arc has a marking. -/
theorem exists_isMarking (hσ : 0 < σ) (hk : 0 < k) (hk' : 100 * k ≤ σ ^ 2) (hσ' : σ ≤ 1 / 4) :
    ∃ e : Quad k ≃ₜ Region, IsMarking σ k e := by
  obtain ⟨r, s, hrc, hsc, hr, hs⟩ := exists_factors hσ hσ' hk.le hk'
  have band := toBand_spec hσ hk hk' hσ'
  have band' := ofBand_spec hσ hk hk' hσ'
  have far := toFar_spec hσ hk hk' hσ' hr
  have far' := ofFar_spec hσ hk hk' hσ' hs
  have memB : ∀ p : Quad k, max p.1.1 p.1.2.1 ≤ σ →
      |(toBand σ k p.1).1| ≤ 1 ∧ (toBand σ k p.1).2 ^ 2 * (1 - (toBand σ k p.1).1 ^ 2) ≤ 1 :=
    fun p h => by
      obtain ⟨h1, h2, -⟩ := band p h
      refine ⟨h1, ?_⟩
      have h3 : |(toBand σ k p.1).2| ≤ 1 := by
        nlinarith [mul_nonneg (abs_nonneg (toBand σ k p.1).2) (abs_nonneg (toBand σ k p.1).1)]
      have h4 := (sq_le_one_iff_abs_le_one _).2 h3
      nlinarith [mul_nonneg (sq_nonneg (toBand σ k p.1).2) (sq_nonneg (toBand σ k p.1).1)]
  have overlap : ∀ q : Region, |q.1.2| * (1 + |q.1.1|) = σ → ofBand σ k q.1 = ofFar σ k s q.1 :=
    fun q hq => by
      obtain ⟨hp, h1, h2⟩ := far' q hq.ge
      have h3 : max (ofFar σ k s q.1).1 (ofFar σ k s q.1).2.1 ≤ σ :=
        (far ⟨_, hp⟩ h1).2.2.2.1.1 (by rw [h2]; exact hq.le)
      have h4 := toBand_eq_toFar hσ hk hk' hσ' r ⟨_, hp⟩ (le_antisymm h3 h1)
      have h5 := (band ⟨_, hp⟩ h3).2.2
      rwa [h4, h2] at h5
  let F : ℝ × ℝ × ℝ → ℝ × ℝ := fun p => if max p.1 p.2.1 ≤ σ then toBand σ k p else toFar σ k r p
  let G : ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    if |q.2| * (1 + |q.1|) ≤ σ then ofBand σ k q else ofFar σ k s q
  have hF1 : ∀ p, max p.1 p.2.1 ≤ σ → F p = toBand σ k p := fun p h => if_pos h
  have hF2 : ∀ p, ¬ max p.1 p.2.1 ≤ σ → F p = toFar σ k r p := fun p h => if_neg h
  have hG1 : ∀ q, |q.2| * (1 + |q.1|) ≤ σ → G q = ofBand σ k q := fun q h => if_pos h
  have hG2 : ∀ q, ¬ |q.2| * (1 + |q.1|) ≤ σ → G q = ofFar σ k s q := fun q h => if_neg h
  let e : Quad k ≃ₜ Region :=
    { toFun := fun p => ⟨F p.1, by
        by_cases h : max p.1.1 p.1.2.1 ≤ σ <;> [rw [hF1 _ h]; rw [hF2 _ h]]
        · exact memB p h
        · exact ⟨(far p (not_le.1 h).le).1, (far p (not_le.1 h).le).2.1⟩⟩
      invFun := fun q => ⟨G q.1, by
        by_cases h : |q.1.2| * (1 + |q.1.1|) ≤ σ <;> [rw [hG1 _ h]; rw [hG2 _ h]]
        · exact (band' q h).choose
        · exact (far' q (not_le.1 h).le).choose⟩
      left_inv := fun p => by
        refine Subtype.ext (show G (F p.1) = p.1 from ?_)
        by_cases h : max p.1.1 p.1.2.1 ≤ σ
        · rw [hF1 _ h, hG1 _ (band p h).2.1, (band p h).2.2]
        · obtain ⟨-, -, -, h1, h2⟩ := far p (not_le.1 h).le
          rw [hF2 _ h, hG2 _ fun h3 => h (h1.1 h3), h2]
      right_inv := fun q => by
        refine Subtype.ext (show F (G q.1) = q.1 from ?_)
        by_cases h : |q.1.2| * (1 + |q.1.1|) ≤ σ
        · obtain ⟨hp, h1, h2⟩ := band' q h
          rw [hG1 _ h, hF1 _ h1, h2]
        · obtain ⟨hp, h1, h2⟩ := far' q (not_le.1 h).le
          rw [hG2 _ h, hF2 _ fun h3 => h ?_, h2]
          have := (far ⟨_, hp⟩ h1).2.2.2.1.2 h3
          rwa [h2] at this
      continuous_toFun := continuous_induced_rng.2 <| continuous_if_le (by fun_prop)
        continuous_const (continuous_toBand hσ hk hk' hσ').continuousOn
        (continuousOn_toFar hσ hk hk' hσ' hrc fun p hp => ⟨(hr p hp).1, (hr p hp).2.1⟩)
        fun p hp => toBand_eq_toFar hσ hk hk' hσ' r p hp
      continuous_invFun := continuous_induced_rng.2 <| continuous_if_le (by fun_prop)
        continuous_const (continuous_ofBand hσ hk).continuousOn (continuousOn_ofFar hσ hsc)
        overlap }
  have he : ∀ p : Quad k, σ ≤ max p.1.1 p.1.2.1 → (e p).1 = toFar σ k r p.1 := fun p h => by
    by_cases h1 : max p.1.1 p.1.2.1 ≤ σ
    · exact (hF1 _ h1).trans (toBand_eq_toFar hσ hk hk' hσ' r p (le_antisymm h1 h))
    · exact hF2 _ h1
  refine ⟨e, fun p h => ?_, fun p h => ?_⟩
  · have h1 : (e p).1 = toBand σ k p.1 := hF1 _ h.le
    have h2 := band p h.le
    rw [h1]
    refine ⟨lt_of_le_of_ne h2.2.1 fun h3 => not_le.2 h ?_, rfl⟩
    obtain ⟨hp, h4, -⟩ := far' ⟨toBand σ k p.1, memB p h.le⟩ h3.ge
    have h5 := overlap ⟨toBand σ k p.1, memB p h.le⟩ h3
    dsimp only at h4 h5
    rwa [← h5, h2.2.2] at h4
  · obtain ⟨hp, hw⟩ := farPoint_mem hσ hk hk' hσ' p h
    refine ⟨r (farPoint k p.1), (hr _ hp).1, hp, (hr _ hp).2.1, ?_, ?_⟩
    · rw [he p h]
      exact (far p h).2.2.1
    · rw [he p h]
      obtain ⟨ha, -, hc, hor, -⟩ := (hr _ hp).2.1
      have hwa : 0 < |p.1.2.2| := abs_pos.2 hw
      have h0 : 0 < (stretchAll σ (r (farPoint k p.1)) (farPoint k p.1)).1 +
          (stretchAll σ (r (farPoint k p.1)) (farPoint k p.1)).2.2 := by
        rcases hor with h | h <;> linarith
      have h1 : p.1.2.2 / |p.1.2.2| * p.1.2.2 = |p.1.2.2| := by
        rw [div_mul_eq_mul_div, ← sq, ← sq_abs, sq, mul_div_assoc, div_self hwa.ne', mul_one]
      show 0 < p.1.2.2 / |p.1.2.2| * (((stretchAll σ (r (farPoint k p.1)) (farPoint k p.1)).1 +
          (stretchAll σ (r (farPoint k p.1)) (farPoint k p.1)).2.2) / 2) * p.1.2.2
      rw [mul_right_comm, h1]
      positivity

/-- The points of the region that correspond to the open square. -/
theorem regionHomeo_mem_openSquare (q : Region) : (regionHomeo q).1 ∈ Square.openSquare ↔
    |q.1.1| < 1 ∧ q.1.2 ^ 2 * (1 - q.1.1 ^ 2) < 1 := by
  obtain ⟨⟨x, z⟩, hx, hz⟩ := q
  obtain ⟨hr0, hr1, hr2⟩ := sqrt_one_sub_sq hx
  have h0 := abs_nonneg z
  dsimp only at hr0 hr1 hr2 ⊢
  have hD : 0 < 1 + |z| * (1 - √(1 - x ^ 2)) := by nlinarith
  show |x| < 1 ∧ |z / (1 + |z| * (1 - √(1 - x ^ 2)))| < 1 ↔ _
  have e : z ^ 2 * (1 - x ^ 2) = (|z| * √(1 - x ^ 2)) ^ 2 := by rw [mul_pow, hr2, sq_abs]
  rw [abs_div, abs_of_pos hD, div_lt_one hD, e, sq_lt_one_iff₀ (by positivity)]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

/-- A stretched number is positive if and only if the number is. -/
theorem stretch_pos_iff {t x : ℝ} (hσ : 0 < σ) (ht : 0 < t) : 0 < stretch σ t x ↔ 0 < x := by
  rcases le_total x σ with h | h
  · rw [stretch_of_le h]
  · exact ⟨fun _ => hσ.trans_le h, fun _ => hσ.trans_le (le_stretch ht.le h)⟩

/-- The sides of the triangle in the region. -/
theorem triPoint_pos_iff {q : ℝ × ℝ} (h : q.2 ≠ 0) :
    (0 < (triPoint q).1 ∧ 0 < (triPoint q).2.1 ∧ 0 < (triPoint q).2.2) ↔
      |q.1| < 1 ∧ q.2 ^ 2 * (1 - q.1 ^ 2) < 1 := by
  have h0 : 0 < |q.2| := abs_pos.2 h
  simp only [triPoint, mul_pos_iff_of_pos_left h0, div_pos_iff_of_pos_right (mul_pos two_pos h0),
    sq_abs, abs_lt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Under a marking, the points of the open square are those that lie on no side. -/
theorem IsMarking.mem_openSquare_iff {e : Quad k ≃ₜ Region} (he : IsMarking σ k e) (hσ : 0 < σ)
    (hk : 0 < k) (hσ' : σ ≤ 1 / 4) (p : Quad k) : (regionHomeo (e p)).1 ∈ Square.openSquare ↔
      0 < p.1.1 ∧ 0 < p.1.2.1 ∧ 2 * k * |p.1.2.2| < p.1.1 + p.1.2.1 := by
  rw [regionHomeo_mem_openSquare]
  have h0 := p.add_pos hk
  rcases lt_or_ge (max p.1.1 p.1.2.1) σ with h | h
  · obtain ⟨h3, h4⟩ := he.band p h
    obtain ⟨p, ha, hc, hw, hp⟩ := p
    dsimp only at h0 h h3 h4 ⊢
    rw [max_lt_iff] at h
    have hz : (e ⟨p, ha, hc, hw, hp⟩).1.2 ^ 2 * (1 - (e ⟨p, ha, hc, hw, hp⟩).1.1 ^ 2) < 1 := by
      have h5 : |(e ⟨p, ha, hc, hw, hp⟩).1.2| < 1 := by
        nlinarith [mul_nonneg (abs_nonneg (e ⟨p, ha, hc, hw, hp⟩).1.2)
          (abs_nonneg (e ⟨p, ha, hc, hw, hp⟩).1.1)]
      nlinarith [(sq_lt_one_iff_abs_lt_one _).2 h5, mul_nonneg
        (sq_nonneg (e ⟨p, ha, hc, hw, hp⟩).1.2) (sq_nonneg (e ⟨p, ha, hc, hw, hp⟩).1.1)]
    have hw' : 2 * k * |p.2.2| < p.1 + p.2.1 := by
      refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
      have : p.1 * p.2.1 < 1 := by nlinarith
      rw [mul_pow, sq_abs]
      nlinarith
    rw [h4, abs_div, abs_of_pos h0, div_lt_one h0, abs_lt, ← h4]
    constructor
    · rintro ⟨⟨h5, h6⟩, -⟩
      exact ⟨by linarith, by linarith, hw'⟩
    · rintro ⟨h5, h6, -⟩
      exact ⟨⟨by linarith, by linarith⟩, hz⟩
  · obtain ⟨t, ht, h3, h4, h5, h6⟩ := he.far p h
    have ht0 : 0 < t := by linarith [ht.1]
    have hz : (e p).1.2 ≠ 0 := fun h7 => by simp [h7] at h6
    rw [← triPoint_pos_iff hz, h5]
    simp only [stretchAll, stretch_pos_iff hσ ht0, farPoint, sub_pos,
      lt_div_iff₀ (mul_pos two_pos hk)]
    rw [mul_comm |p.1.2.2|]
    tauto

end ComplementaryLemmas.Pinching
