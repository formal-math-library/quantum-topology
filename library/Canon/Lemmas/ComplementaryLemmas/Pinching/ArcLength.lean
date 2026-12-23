/-
The lengths of the arcs between opposite sides of an ideal quadrilateral.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Comparison

/-!
# Lengths of arcs

The lengths of the shortest arcs between opposite sides of an ideal quadrilateral, and the sides of
the square to which a marking maps the sides of the quadrilateral.

## Main results

* `Pinching.le_dist_left_right`, `Pinching.exists_dist_left_right`: one pair of opposite sides.
* `Pinching.le_dist_bottom_top`, `Pinching.exists_dist_bottom_top`: the other pair.
* `Pinching.IsMarking.vertical_iff`, `Pinching.IsMarking.horizontal_iff`: the sides of the square.
-/

open Set UpperHalfPlane

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The sum of two numbers with a given product. -/
theorem two_mul_le_add {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * y = m ^ 2) :
    2 * m ≤ x + y := by
  refine le_of_sq_le_sq ?_ (add_nonneg hx hy)
  nlinarith [sq_nonneg (x - y)]

variable {k : ℝ}

/-- The distance of the left side from the right side. -/
theorem le_dist_left_right (hk : 0 < k) {z w : ℍ} (hz : z ∈ (quadrilateral k hk).chamber)
    (hw : w ∈ (quadrilateral k hk).chamber) (h1 : leftSide.height z = 0)
    (h2 : (rightSide k).height w = 0) : k ≤ Real.sinh (dist z w / 2) ^ 2 := by
  obtain ⟨-, hb, -, ht⟩ := mem_chamber_quadrilateral.1 hz
  obtain ⟨-, hb', -, ht'⟩ := mem_chamber_quadrilateral.1 hw
  have e1 := height_add_height hk z
  have e2 := height_mul_height hk z
  have e1' := height_add_height hk w
  have e2' := height_mul_height hk w
  have e := dist_formula k z w
  rw [h1, h2, pairSum] at e
  rw [h1, zero_add] at e1
  rw [h1, zero_mul, zero_add] at e2
  rw [h2, add_zero] at e1'
  rw [h2, mul_zero, zero_add] at e2'
  rw [e1, e1'] at e
  generalize bottomSide.height z = b at *
  generalize (topSide k).height z = t at *
  generalize bottomSide.height w = b' at *
  generalize (topSide k).height w = t' at *
  have a1 : 2 * (1 + k) ≤ k * (b * t') + k * (b' * t) := two_mul_le_add (by positivity)
    (by positivity) (by linear_combination (k * (b' * t')) * e2 + (1 + k) * e2')
  have a2 : 2 * (1 + k) ≤ k * (b * b') + k * (t * t') := two_mul_le_add (by positivity)
    (by positivity) (by linear_combination (k * (b' * t')) * e2 + (1 + k) * e2')
  nlinarith [mul_le_mul_of_nonneg_left a1 hk.le, mul_le_mul_of_nonneg_left a2 hk.le]

/-- The distance of the bottom from the top. -/
theorem le_dist_bottom_top (hk : 0 < k) {z w : ℍ} (hz : z ∈ (quadrilateral k hk).chamber)
    (hw : w ∈ (quadrilateral k hk).chamber) (h1 : bottomSide.height z = 0)
    (h2 : (topSide k).height w = 0) : k⁻¹ ≤ Real.sinh (dist z w / 2) ^ 2 := by
  obtain ⟨hl, -, hr, -⟩ := mem_chamber_quadrilateral.1 hz
  obtain ⟨hl', -, hr', -⟩ := mem_chamber_quadrilateral.1 hw
  have e1 := height_add_height hk z
  have e2 := height_mul_height hk z
  have e1' := height_add_height hk w
  have e2' := height_mul_height hk w
  have e := dist_formula k z w
  rw [h1, pairSum] at e
  rw [h1, zero_add] at e1
  rw [h1, zero_mul, mul_zero, add_zero] at e2
  rw [h2, add_zero] at e1'
  rw [h2, mul_zero, mul_zero, add_zero] at e2'
  generalize leftSide.height z = l at *
  generalize (rightSide k).height z = r at *
  generalize leftSide.height w = l' at *
  generalize (rightSide k).height w = r' at *
  have a1 : 2 * (1 + k) ≤ l * r' + l' * r := two_mul_le_add (by positivity)
    (by positivity) (by linear_combination (l' * r') * e2 + (1 + k) * e2')
  have a2 : 2 * (1 + k) ≤ l * l' + r * r' := two_mul_le_add (by positivity)
    (by positivity) (by linear_combination (l' * r') * e2 + (1 + k) * e2')
  have e3 : (1 + k) * (4 * (k * Real.sinh (dist z w / 2) ^ 2)) =
      (l + r) * (l' + r') - 2 * k * (1 + k) + k * (l * r' + l' * r) := by
    linear_combination k * e - (k * bottomSide.height w + l + r) * e1' - k * (e2 + e2')
  rw [inv_le_iff_one_le_mul₀' hk]
  nlinarith [mul_le_mul_of_nonneg_left a1 hk.le]

/-- The points of the quadrilateral with given coordinates. -/
theorem exists_heights_eq (hk : 0 < k) (p : Quad k) : ∃ z : (quadrilateral k hk).chamber,
    leftSide.height z = p.1.1 ∧ bottomSide.height z = (p.1.1 + p.1.2.1) / (2 * k) - p.1.2.2 ∧
      (rightSide k).height z = p.1.2.1 ∧ (topSide k).height z = topHeight k p.1 :=
  ⟨(chamberHomeoQuad k hk).symm p, height_quadPoint hk p⟩

/-- The ends of the shortest arc between the left side and the right side. -/
theorem exists_dist_left_right (hk : 0 < k) {σ : ℝ} (hσ : σ ≤ 1) (hσ' : σ ^ 2 ≤ k) :
    ∃ z w : (quadrilateral k hk).chamber, leftSide.height z = 0 ∧ (rightSide k).height w = 0 ∧
      Real.sinh (dist (z : ℍ) w / 2) ^ 2 = k ∧ ∀ x ∈ ({z, w} : Set (quadrilateral k hk).chamber),
        ∀ i j, i ≠ j → σ ≤ (quadrilateral k hk).height i x ∨
          σ ≤ (quadrilateral k hk).height j x := by
  have h0 : 0 < 1 + k := by linarith
  have h1 := Real.sqrt_nonneg (k * (1 + k))
  have h2 : √(k * (1 + k)) ^ 2 = k * (1 + k) := Real.sq_sqrt (by positivity)
  obtain ⟨z, z1, z2, z3, z4⟩ := exists_heights_eq hk ⟨(0, 2 * √(k * (1 + k)), 0), le_rfl,
    by positivity, by simp, by
      show 4 * k * (0 * (2 * √(k * (1 + k)))) + (0 + 2 * √(k * (1 + k))) ^ 2 =
        4 * k * (1 + k) + 4 * k ^ 2 * 0 ^ 2
      linear_combination 4 * h2⟩
  obtain ⟨w, w1, w2, w3, w4⟩ := exists_heights_eq hk ⟨(2 * √(k * (1 + k)), 0, 0), by positivity,
    le_rfl, by simp, by
      show 4 * k * (2 * √(k * (1 + k)) * 0) + (2 * √(k * (1 + k)) + 0) ^ 2 =
        4 * k * (1 + k) + 4 * k ^ 2 * 0 ^ 2
      linear_combination 4 * h2⟩
  simp only [topHeight] at z1 z2 z3 z4 w1 w2 w3 w4
  have h3 : σ ≤ 2 * √(k * (1 + k)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  have h4 : σ ≤ 2 * √(k * (1 + k)) / (2 * k) := by
    refine hσ.trans ?_
    rw [le_div_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  refine ⟨z, w, z1, w3, ?_, ?_⟩
  · have e := dist_formula k z w
    rw [z1, z2, z3, w1, w2, w3, pairSum] at e
    refine mul_left_cancel₀ h0.ne' ?_
    linear_combination e / 4 + h2
  · rintro x (rfl | rfl) <;> refine (thick_quadrilateral_iff hk true).2 ?_ <;>
      simp only [nearSide, Bool.not_true, if_true, Bool.false_eq_true, if_false, z1, z2, z3, z4, w1,
        w2, w3, w4, zero_add, add_zero, sub_zero, h3, h4, true_or, or_true, and_self]

/-- The ends of the shortest arc between the bottom and the top. -/
theorem exists_dist_bottom_top (hk : 0 < k) (hk' : k ≤ 1) {σ : ℝ} (hσ : σ ≤ 1) :
    ∃ z w : (quadrilateral k hk).chamber, bottomSide.height z = 0 ∧ (topSide k).height w = 0 ∧
      Real.sinh (dist (z : ℍ) w / 2) ^ 2 = k⁻¹ ∧ ∀ x ∈ ({z, w} : Set (quadrilateral k hk).chamber),
        ∀ i j, i ≠ j → σ ≤ (quadrilateral k hk).height i x ∨
          σ ≤ (quadrilateral k hk).height j x := by
  have h0 : 0 < 1 + k := by linarith
  have h1 : 1 ≤ √(1 + k) := Real.one_le_sqrt.2 (by linarith)
  have h2 : √(1 + k) ^ 2 = 1 + k := Real.sq_sqrt h0.le
  have h3 : 0 < √(1 + k) / k := by positivity
  obtain ⟨z, z1, z2, z3, z4⟩ := exists_heights_eq hk ⟨(√(1 + k), √(1 + k), √(1 + k) / k),
    by positivity, by positivity, by
      show 2 * k * |√(1 + k) / k| ≤ √(1 + k) + √(1 + k)
      rw [abs_of_pos h3]
      field_simp
      linarith, by
      show 4 * k * (√(1 + k) * √(1 + k)) + (√(1 + k) + √(1 + k)) ^ 2 =
        4 * k * (1 + k) + 4 * k ^ 2 * (√(1 + k) / k) ^ 2
      field_simp
      linear_combination 4 * k * h2⟩
  obtain ⟨w, w1, w2, w3, w4⟩ := exists_heights_eq hk ⟨(√(1 + k), √(1 + k), -(√(1 + k) / k)),
    by positivity, by positivity, by
      show 2 * k * |-(√(1 + k) / k)| ≤ √(1 + k) + √(1 + k)
      rw [abs_neg, abs_of_pos h3]
      field_simp
      linarith, by
      show 4 * k * (√(1 + k) * √(1 + k)) + (√(1 + k) + √(1 + k)) ^ 2 =
        4 * k * (1 + k) + 4 * k ^ 2 * (-(√(1 + k) / k)) ^ 2
      field_simp
      linear_combination 4 * k * h2⟩
  have h5 : (√(1 + k) + √(1 + k)) / (2 * k) = √(1 + k) / k := by
    field_simp
    ring
  simp only [topHeight, h5, sub_self, add_neg_cancel, sub_neg_eq_add] at z1 z2 z3 z4 w1 w2 w3 w4
  have h4 : σ ≤ √(1 + k) / k + √(1 + k) / k := by
    have : 1 ≤ √(1 + k) / k := (one_le_div hk).2 (by linarith)
    linarith
  refine ⟨z, w, z2, w4, ?_, ?_⟩
  · have e := dist_formula k z w
    rw [z1, z2, z3, w1, w2, w3, pairSum] at e
    refine mul_left_cancel₀ h0.ne' ?_
    have e3 : k * (√(1 + k) / k) = √(1 + k) := by field_simp
    have e4 : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
    linear_combination e / 4 - k * (√(1 + k) / k) ^ 2 * e4 +
      k⁻¹ * (k * (√(1 + k) / k) + √(1 + k)) * e3 + k⁻¹ * h2
  · rintro x (rfl | rfl) <;> refine (thick_quadrilateral_iff hk true).2 ?_ <;>
      simp only [nearSide, Bool.not_true, if_true, Bool.false_eq_true, if_false, z1, z2, z3, z4, w1,
        w2, w3, w4, hσ.trans h1, h4, true_or, or_true, and_self]

section Sides

variable {σ : ℝ} {e : Quad k ≃ₜ Region}

/-- Under a marking, the left side and the right side go to vertical sides of the square. -/
theorem IsMarking.vertical_iff (he : IsMarking σ k e) (hσ : 0 < σ) (hk : 0 < k) (p : Quad k) :
    ((e p).1.1 = -1 ↔ p.1.1 = 0) ∧ ((e p).1.1 = 1 ↔ p.1.2.1 = 0) := by
  have h0 := p.add_pos hk
  rcases lt_or_ge (max p.1.1 p.1.2.1) σ with h | h
  · rw [(he.band p h).2, div_eq_iff h0.ne', div_eq_iff h0.ne']
    constructor <;> constructor <;> intro h1 <;> linarith
  · obtain ⟨t, ht, -, -, h5, h6⟩ := he.far p h
    have ht0 : 0 < t := by linarith [ht.1]
    have hz : 0 < |(e p).1.2| := abs_pos.2 fun h7 => by simp [h7] at h6
    have key : ∀ {x : ℝ}, 0 ≤ x → (stretch σ t x = 0 ↔ x = 0) := fun {x} hx => by
      refine ⟨fun h1 => hx.antisymm' (not_lt.1 fun h2 => ?_), fun h1 => ?_⟩
      · exact ((stretch_pos_iff hσ ht0).2 h2).ne' h1
      · rw [h1, stretch_of_le hσ.le]
    have h7 : |(e p).1.2| * (1 + (e p).1.1) = stretch σ t p.1.1 := congrArg Prod.fst h5
    have h8 : |(e p).1.2| * (1 - (e p).1.1) = stretch σ t p.1.2.1 := congrArg (fun q => q.2.2) h5
    rw [← key p.2.1, ← key p.2.2.1, ← h7, ← h8, mul_eq_zero_iff_left hz.ne',
      mul_eq_zero_iff_left hz.ne']
    constructor <;> constructor <;> intro h1 <;> linarith

/-- The map to the square keeps the sign of the second coordinate. -/
theorem regionHomeo_pos_iff (q : Region) (s : Bool) :
    0 < Square.sign s * (regionHomeo q).1 1 ↔ 0 < Square.sign s * q.1.2 := by
  obtain ⟨hr0, hr1, -⟩ := sqrt_one_sub_sq q.2.1
  have hD : 0 < 1 + |q.1.2| * (1 - √(1 - q.1.1 ^ 2)) := by
    have := abs_nonneg q.1.2
    nlinarith
  show 0 < Square.sign s * (q.1.2 / (1 + |q.1.2| * (1 - √(1 - q.1.1 ^ 2)))) ↔ _
  rw [← mul_div_assoc, div_pos_iff_of_pos_right hD]

/-- Under a marking, the bottom and the top go to horizontal sides of the square. -/
theorem IsMarking.horizontal_iff (he : IsMarking σ k e) (hσ : 0 < σ) (hk : 0 < k) (hσ' : σ ≤ 1 / 4)
    (p : Quad k) (s : Bool) : (regionHomeo (e p)).1 1 = Square.sign s ↔
      2 * k * (Square.sign s * p.1.2.2) = p.1.1 + p.1.2.1 := by
  have h0 := p.add_pos hk
  have h1 := he.mem_openSquare_iff hσ hk hσ' p
  obtain ⟨h2, h3⟩ := he.vertical_iff hσ hk p
  have hs : ∀ x : ℝ, |Square.sign s * x| = |x| := fun x => by rw [abs_mul, Square.abs_sign, one_mul]
  have far : 2 * k * |p.1.2.2| = p.1.1 + p.1.2.1 → 0 < p.1.1 ∧ 0 < p.1.2.1 ∧
      0 < (e p).1.2 * p.1.2.2 := fun h => by
    have h4 : p.1.1 * p.1.2.1 = 1 + k := by
      have h5 := p.2.2.2.2
      have h6 := congrArg (· ^ 2) h
      simp only [mul_pow, sq_abs] at h6
      refine mul_left_cancel₀ (by positivity : 4 * k ≠ 0) ?_
      linear_combination h5 + h6
    have h5 := p.2.1
    have h6 := p.2.2.1
    have h7 : 0 < p.1.1 := h5.lt_of_ne fun h => by rw [← h] at h4; linarith
    have h8 : 0 < p.1.2.1 := h6.lt_of_ne fun h => by rw [← h] at h4; linarith
    refine ⟨h7, h8, (he.far p (not_lt.1 fun h9 => ?_)).choose_spec.2.2.2.2⟩
    rw [max_lt_iff] at h9
    nlinarith
  have hss := Square.sign_mul_sign s
  have hx := (regionHomeo (e p)).2
  have hpos := regionHomeo_pos_iff (e p) s
  change (regionHomeo (e p)).1 0 = -1 ↔ _ at h2
  change (regionHomeo (e p)).1 0 = 1 ↔ _ at h3
  change |(regionHomeo (e p)).1 0| < 1 ∧ |(regionHomeo (e p)).1 1| < 1 ↔ _ at h1
  generalize (regionHomeo (e p)).1 = x at *
  constructor
  · intro h
    have h4 : |x 1| = 1 := by rw [h, Square.abs_sign]
    have h5 := abs_lt.1 (hx.2.2.resolve_right h4.not_lt)
    have h6 : 2 * k * |p.1.2.2| = p.1.1 + p.1.2.1 := by
      refine p.2.2.2.1.antisymm (not_lt.1 fun h7 => h4.not_lt (h1.2 ⟨?_, ?_, h7⟩).2)
      · exact p.2.1.lt_of_ne fun h8 => h5.1.ne' (h2.2 h8.symm)
      · exact p.2.2.1.lt_of_ne fun h8 => h5.2.ne (h3.2 h8.symm)
    have h7 := (far h6).2.2
    rw [h, hss] at hpos
    have h8 := hpos.1 one_pos
    have h9 : 0 < Square.sign s * p.1.2.2 := by
      rwa [← mul_pos_iff_of_pos_left h8, mul_mul_mul_comm, hss, one_mul]
    rw [← abs_of_pos h9, hs, h6]
  · intro h
    have h4 : 0 < Square.sign s * p.1.2.2 := by
      rwa [← mul_pos_iff_of_pos_left (by positivity : 0 < 2 * k), h]
    have h5 : 2 * k * |p.1.2.2| = p.1.1 + p.1.2.1 := by rw [← hs, abs_of_pos h4, h]
    obtain ⟨h6, h7, h8⟩ := far h5
    have h9 : 0 < Square.sign s * x 1 := by
      rwa [hpos, ← mul_pos_iff_of_pos_right h4, mul_mul_mul_comm, hss, one_mul]
    have h10 : |x 0| < 1 := hx.1.lt_of_ne fun h10 => by
      rcases (abs_eq zero_le_one).1 h10 with h11 | h11
      · exact h7.ne' (h3.1 h11)
      · exact h6.ne' (h2.1 h11)
    have h11 : |x 1| = 1 := hx.2.1.antisymm (not_lt.1 fun h11 => (h1.1 ⟨h10, h11⟩).2.2.ne h5)
    rw [← hs, abs_of_pos h9] at h11
    linear_combination Square.sign s * h11 - x 1 * hss

end Sides

end ComplementaryLemmas.Pinching
