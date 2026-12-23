/-
Middle coordinates of the frames of a zigzag.
-/
import Canon.Lemmas.DefectTQFT.Gray.ZigzagHeight
import Canon.Lemmas.DefectTQFT.Gray.Drawing.FlatMargins
import Canon.Lemmas.DefectTQFT.Gray.Grid.Collapse

/-!
# Middle coordinates of the frames of a zigzag

The strip of a zigzag is read from the unit interval by two middle coordinates on the rectangle of
height `7/2`: one has the middle three legs in thirds, with only the right leg at the bottom and
only the left one at the top, the other follows slanted straight lines. Both are given by steep
ramps near the ends of the interval, so that they do not depend on the last coordinate there.

## Main definitions and results

* `DefectTQFT.legRamp`, `DefectTQFT.zigzagShift`, `DefectTQFT.zigzagCoord`,
  `DefectTQFT.slantCoord`.
* `DefectTQFT.marginClamp_slant`, `DefectTQFT.marginClamp_zigzag_low`,
  `DefectTQFT.marginClamp_zigzag_high`: their levels.
-/

noncomputable section

open Set Function

namespace DefectTQFT

/-- A coordinate of the middle between two steep ramps at the ends of the unit interval. -/
def legRamp (K f y : ℝ) : ℝ := min (K * y - 1) (max (4 + K * (y - 1)) f)

/-- How far right of `c` the three legs in thirds are seen at the height `Z`, where only the right
leg is seen below and only the left one above, the changes taking the height `θ`. -/
def zigzagShift (θ c Z : ℝ) : ℝ :=
  max (min (2 * c) (2 * max 0 (min 1 ((7 / 2 - Z) / θ)))) (2 * max 0 (min 1 (1 - Z / θ)))

/-- The middle coordinate of a zigzag seen in thirds. -/
def zigzagCoord (K θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  legRamp K (p.1 + zigzagShift θ (max 0 (min 1 p.1)) p.2) p.1

/-- The middle coordinate along slanted straight lines. -/
def slantCoord (K : ℝ) (p : ℝ × ℝ) : ℝ :=
  legRamp K (p.1 + 2 - 4 / 7 * max 0 (min (7 / 2) p.2)) p.1

variable {K θ η f y Z : ℝ}

/-- A ramp increases where what it ramps does. -/
theorem strictMono_legRamp (hK : 0 < K) {f : ℝ → ℝ} (hf : StrictMono f) :
    StrictMono fun y => legRamp K (f y) y := fun y y' h => by
  have := hf h
  have : K * y < K * y' := by nlinarith
  simp only [legRamp]
  grind

/-- Left of the unit interval the ramp is the lower line. -/
theorem legRamp_of_nonpos (hK : 5 ≤ K) (hy : y ≤ 0) (hf : y ≤ f) : legRamp K f y = K * y - 1 := by
  rw [legRamp, min_eq_left]
  exact (show K * y - 1 ≤ f by nlinarith).trans (le_max_right _ _)

/-- Right of the unit interval the ramp is the upper line. -/
theorem legRamp_of_one_le (hK : 5 ≤ K) (hy : 1 ≤ y) (hf : f ≤ y + 2) :
    legRamp K f y = 4 + K * (y - 1) := by
  rw [legRamp, max_eq_left (by nlinarith), min_eq_right (by nlinarith)]

/-- Between the ramps nothing is moved. -/
theorem legRamp_of_mem (hy₀ : 4 ≤ K * y) (hy₁ : 4 ≤ K * (1 - y)) (h₀ : 0 ≤ f) (h₁ : f ≤ 3) :
    legRamp K f y = f := by
  rw [legRamp, max_eq_right (by nlinarith), min_eq_right (by linarith)]

/-- Up to the upper ramp the coordinate stays below what is ramped. -/
theorem legRamp_le (hy₁ : 4 ≤ K * (1 - y)) (h₀ : 0 ≤ f) : legRamp K f y ≤ f :=
  (min_le_right _ _).trans (max_le (by nlinarith) le_rfl)

/-- From the lower ramp on the coordinate stays above what is ramped. -/
theorem le_legRamp (hy₀ : 4 ≤ K * y) (h₁ : f ≤ 3) : f ≤ legRamp K f y :=
  le_min (by linarith) (le_max_right _ _)

/-- The shift stays between `0` and `2`. -/
theorem zigzagShift_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (θ Z : ℝ) :
    zigzagShift θ c Z ∈ Icc (0 : ℝ) 2 := by
  have h : ∀ x : ℝ, (0 : ℝ) ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 := fun x => by grind
  have h1 := h (1 - Z / θ)
  simp only [zigzagShift, mem_Icc]
  refine ⟨le_max_of_le_right (by linarith [h1.1]),
    max_le ((min_le_left _ _).trans (by linarith [hc.2])) (by linarith [h1.2])⟩

/-- Outside the changes the three legs are seen in thirds. -/
theorem zigzagShift_middle {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hθ : 0 < θ)
    (hZ : Z ∈ Icc θ (7 / 2 - θ)) : zigzagShift θ c Z = 2 * c := by
  obtain ⟨h0, h1⟩ := hc
  have e₁ : max 0 (min 1 ((7 / 2 - Z) / θ)) = 1 := by
    rw [min_eq_left ((le_div_iff₀ hθ).2 (by linarith [hZ.2])), max_eq_right zero_le_one]
  have e₀ : max 0 (min 1 (1 - Z / θ)) = 0 := max_eq_left ((min_le_right _ _).trans
    (by linarith [(le_div_iff₀ hθ).2 (show 1 * θ ≤ Z by linarith [hZ.1])]))
  rw [zigzagShift, e₁, e₀, mul_one, min_eq_left (by linarith), mul_zero,
    max_eq_left (by linarith)]

/-- At the bottom only the right leg is seen. -/
theorem zigzagShift_bottom {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hθ : 0 < θ) (hZ : Z ≤ 0) :
    zigzagShift θ c Z = 2 := by
  rw [zigzagShift, min_eq_left (a := (1 : ℝ)) (b := 1 - Z / θ)
      (by linarith [div_nonpos_of_nonpos_of_nonneg hZ hθ.le]),
    max_eq_right (a := (0 : ℝ)) (b := 1) zero_le_one, mul_one]
  exact max_eq_right ((min_le_left _ _).trans (by linarith [hc.2]))

/-- At the top only the left leg is seen. -/
theorem zigzagShift_top {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hZ : 7 / 2 ≤ Z) : zigzagShift θ c Z = 0 := by
  have h1 : (7 / 2 - Z) / θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hθ.le
  have h2 : 1 - Z / θ ≤ 0 := by linarith [(le_div_iff₀ hθ).2 (show 1 * θ ≤ Z by linarith)]
  rw [zigzagShift, max_eq_left ((min_le_right _ _).trans h1),
    max_eq_left ((min_le_right _ _).trans h2), mul_zero, min_eq_right (by linarith [hc.1]),
    max_self]

/-- The middle coordinate of a zigzag increases. -/
theorem strictMono_zigzagCoord (hK : 0 < K) (θ Z : ℝ) :
    StrictMono fun y => zigzagCoord K θ (y, Z) := by
  refine strictMono_legRamp hK fun y y' h => ?_
  have hc : max 0 (min 1 y) ≤ max 0 (min 1 y') := max_le_max le_rfl (min_le_min le_rfl h.le)
  refine add_lt_add_of_lt_of_le h ?_
  simp only [zigzagShift]
  gcongr

/-- The slanted middle coordinate increases. -/
theorem strictMono_slantCoord (hK : 0 < K) (Z : ℝ) : StrictMono fun y => slantCoord K (y, Z) :=
  strictMono_legRamp hK fun y y' h => by simp only; linarith

/-- Outside the unit interval both middle coordinates are the same line for every height. -/
theorem zigzagCoord_outside (hK : 5 ≤ K) (hy : y ≤ 0 ∨ 1 ≤ y) :
    zigzagCoord K θ (y, Z) = slantCoord K (y, Z) ∧
      zigzagCoord K θ (y, Z) = if y ≤ 0 then K * y - 1 else 4 + K * (y - 1) := by
  have hs := zigzagShift_mem (c := max 0 (min 1 y)) ⟨le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩ θ Z
  have hσ : 4 / 7 * max 0 (min (7 / 2) Z) ∈ Icc (0 : ℝ) 2 :=
    ⟨by positivity, by linarith [max_le (by norm_num : (0 : ℝ) ≤ 7 / 2) (min_le_left (7 / 2) Z)]⟩
  simp only [zigzagCoord, slantCoord]
  rcases hy with h | h
  · rw [legRamp_of_nonpos hK h (by linarith [hs.1]),
      legRamp_of_nonpos hK h (by linarith [hσ.2]), if_pos h]
    exact ⟨rfl, rfl⟩
  · rw [legRamp_of_one_le hK h (by linarith [hs.2]),
      legRamp_of_one_le hK h (by linarith [hσ.1]), if_neg (by linarith)]
    exact ⟨rfl, rfl⟩

/-- The middle coordinate of a zigzag is piecewise affine. -/
theorem isPiecewiseAffine_zigzagCoord (K θ : ℝ) : IsPiecewiseAffine (zigzagCoord K θ) := by
  have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ × ℝ => r := fun r => IsPiecewiseAffine.const r
  have cl : ∀ {g : ℝ × ℝ → ℝ}, IsPiecewiseAffine g →
      IsPiecewiseAffine fun p => max 0 (min 1 (g p)) := fun hg => (c 0).max ((c 1).min hg)
  have lin : ∀ r : ℝ, IsPiecewiseAffine fun p : ℝ × ℝ => p.2 / r := fun r => by
    simpa [div_eq_inv_mul] using IsPiecewiseAffine.snd.const_mul r⁻¹
  have hdiv : IsPiecewiseAffine fun p : ℝ × ℝ => (7 / 2 - p.2) / θ := by
    simpa [div_eq_inv_mul] using ((c (7 / 2)).sub IsPiecewiseAffine.snd).const_mul θ⁻¹
  exact ((IsPiecewiseAffine.fst.const_mul K).sub (c 1)).min
    (((c 4).add ((IsPiecewiseAffine.fst.sub (c 1)).const_mul K)).max
      (IsPiecewiseAffine.fst.add ((((cl IsPiecewiseAffine.fst).const_mul 2).min
        ((cl hdiv).const_mul 2)).max ((cl ((c 1).sub (lin θ))).const_mul 2))))

/-- The slanted middle coordinate is piecewise affine. -/
theorem isPiecewiseAffine_slantCoord (K : ℝ) : IsPiecewiseAffine (slantCoord K) := by
  have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ × ℝ => r := fun r => IsPiecewiseAffine.const r
  exact ((IsPiecewiseAffine.fst.const_mul K).sub (c 1)).min
    (((c 4).add ((IsPiecewiseAffine.fst.sub (c 1)).const_mul K)).max
      ((IsPiecewiseAffine.fst.add (c 2)).sub
        (((c 0).max ((c (7 / 2)).min IsPiecewiseAffine.snd)).const_mul (4 / 7))))

/-- A middle coordinate with the two ramps takes every value. -/
theorem surjective_of_ramps (hK : 0 < K) {t : ℝ → ℝ} (hc : Continuous t)
    (h : ∀ y, (y ≤ 0 → t y = K * y - 1) ∧ (1 ≤ y → t y = 4 + K * (y - 1))) :
    Surjective t := fun v => by
  refine mem_range_of_exists_le_of_exists_ge hc
    ⟨min 0 ((v + 1) / K), ?_⟩ ⟨max 1 (1 + (v - 4) / K), ?_⟩
  · rw [(h _).1 (min_le_left _ _)]
    calc K * min 0 ((v + 1) / K) - 1 ≤ K * ((v + 1) / K) - 1 := by
          have := min_le_right (0 : ℝ) ((v + 1) / K); nlinarith
      _ = v := by field_simp; ring
  · rw [(h _).2 (le_max_left _ _)]
    calc v = 4 + K * ((1 + (v - 4) / K) - 1) := by field_simp; ring
      _ ≤ _ := by have := le_max_right (1 : ℝ) (1 + (v - 4) / K); nlinarith

section Levels

variable (hη : 0 < η) (hηθ : 3 * η ≤ θ) (hθ : θ ≤ 1 / 4)
include hη hηθ hθ

omit hη hηθ hθ in
/-- Values agree for a margin if both are below it. -/
theorem marginClamp_eq_low {v : ℝ} (hv : v ≤ θ) : marginClamp θ v = θ :=
  max_eq_left ((min_le_right _ _).trans hv)

omit hη hηθ in
/-- Values agree for a margin if both are above it. -/
theorem marginClamp_eq_high {v : ℝ} (hv : 1 - θ ≤ v) : marginClamp θ v = 1 - θ := by
  rw [marginClamp, min_eq_left hv, max_eq_right (by linarith)]

/-- The slanted coordinate carries the level of the unit interval. -/
theorem marginClamp_slant (hy : y ∈ Icc (0 : ℝ) 1) :
    marginClamp θ (slantCoord (4 / η) (y, Z) - 2 + 4 / 7 * max 0 (min (7 / 2) Z)) =
      marginClamp θ y := by
  obtain ⟨h0, h1⟩ := hy
  have hσ : 4 / 7 * max 0 (min (7 / 2) Z) ∈ Icc (0 : ℝ) 2 :=
    ⟨by positivity, by linarith [max_le (by norm_num : (0 : ℝ) ≤ 7 / 2) (min_le_left (7 / 2) Z)]⟩
  obtain ⟨s0, s1⟩ := hσ
  simp only [slantCoord]
  set σ := 4 / 7 * max 0 (min (7 / 2) Z)
  have hK : ∀ u, η ≤ u → (4 : ℝ) ≤ 4 / η * u := fun u hu => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
  rcases le_or_gt η y with hy' | hy'
  · rcases le_or_gt y (1 - η) with hy'' | hy''
    · rw [legRamp_of_mem (hK y hy') (hK _ (by linarith)) (by linarith) (by linarith)]
      ring_nf
    · have := le_legRamp (hK y hy') (f := y + 2 - σ) (by linarith)
      rw [marginClamp_eq_high hθ (by linarith), marginClamp_eq_high hθ (by linarith)]
  · have := legRamp_le (hK (1 - y) (by linarith)) (f := y + 2 - σ) (by linarith)
    rw [marginClamp_eq_low (by linarith), marginClamp_eq_low (by linarith)]

/-- Near the left end the zigzag shows its lowest level. -/
theorem marginClamp_zigzag_low (hy : y ≤ η) :
    marginClamp θ (zigzagHeight (3 / 2) (zigzagCoord (4 / η) θ (y, Z))
      (max 0 (min (7 / 2) Z))) = θ := by
  refine marginClamp_eq_low ?_
  set c := max 0 (min 1 y) with hc
  set Y := zigzagCoord (4 / η) θ (y, Z)
  have hK : (4 : ℝ) ≤ 4 / η * (1 - y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
  have hc0 : c ≤ η := max_le hη.le ((min_le_right _ _).trans hy)
  have hs := zigzagShift_mem (c := c) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ θ Z
  have hY : Y ≤ max θ (y + zigzagShift θ c Z) :=
    (min_le_right _ _).trans (max_le (le_max_of_le_left (by nlinarith)) (le_max_right _ _))
  set L := zigzagLevel (3 / 2) (max 0 (min (7 / 2) Z)) with hL
  have hL2 : L ≤ 2 := by simp only [hL, zigzagLevel]; grind
  rw [zigzagHeight]
  rcases le_or_gt Z θ with hZ | hZ
  · have hLθ : L ≤ θ := by simp only [hL, zigzagLevel]; grind
    rw [max_eq_left (show L - 1 ≤ 0 by linarith), add_zero]
    refine max_le ((min_le_right _ _).trans (by linarith [abs_nonneg (Y - 1)])) ?_
    rcases max_choice θ (y + zigzagShift θ c Z) with e | e <;> rw [e] at hY <;> linarith [hs.2]
  · have hsh : zigzagShift θ c Z ≤ 2 * c := by
      have : max 0 (min 1 (1 - Z / θ)) = 0 := max_eq_left ((min_le_right _ _).trans (by
        linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < θ)).2 (show 1 * θ ≤ Z by linarith)]))
      rw [zigzagShift, this, mul_zero]
      exact max_le (min_le_left _ _) (mul_nonneg zero_le_two (le_max_left _ _))
    have hYθ : Y ≤ θ := hY.trans (max_le le_rfl (by linarith))
    refine max_le ((min_le_left _ _).trans hYθ) ?_
    have : max 0 (L - 1) ≤ 2 := max_le zero_le_two (by linarith)
    linarith

/-- Near the right end the zigzag shows its highest level. -/
theorem marginClamp_zigzag_high (hy : 1 - η ≤ y) (hy₁ : y ≤ 1) :
    marginClamp θ (zigzagHeight (3 / 2) (zigzagCoord (4 / η) θ (y, Z))
      (max 0 (min (7 / 2) Z))) = 1 - θ := by
  refine marginClamp_eq_high hθ ?_
  set c := max 0 (min 1 y) with hc
  have hc1 : c = y := by rw [hc, min_eq_right hy₁, max_eq_right (by linarith)]
  have hK : (4 : ℝ) ≤ 4 / η * y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
  set Y := zigzagCoord (4 / η) θ (y, Z)
  have hs := zigzagShift_mem (c := c) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ θ Z
  have hY : y + zigzagShift θ c Z ≤ Y := le_legRamp hK (by linarith [hs.2])
  set L := zigzagLevel (3 / 2) (max 0 (min (7 / 2) Z)) with hL
  rw [zigzagHeight]
  rcases le_or_gt Z (7 / 2 - θ) with hZ | hZ
  · have hsh : 2 * c ≤ zigzagShift θ c Z := by
      rw [zigzagShift, min_eq_left (a := (1 : ℝ))
        ((le_div_iff₀ (by linarith : (0 : ℝ) < θ)).2 (by linarith)),
        max_eq_right (a := (0 : ℝ)) zero_le_one, min_eq_left (by linarith)]
      exact le_max_left _ _
    refine le_max_of_le_right ?_
    linarith [le_max_left (0 : ℝ) (L - 1)]
  · have hLθ : 2 - θ ≤ L := by simp only [hL, zigzagLevel]; grind
    rcases le_or_gt Y 2 with hY2 | hY2
    · refine le_max_of_le_left (le_min (by linarith [hs.1]) ?_)
      have : |Y - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith⟩
      linarith
    · exact le_max_of_le_right (by linarith [le_max_right (0 : ℝ) (L - 1)])

end Levels

end DefectTQFT
