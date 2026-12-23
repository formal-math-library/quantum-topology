/-
Places of the chart in the tube of a corner circle.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Corner

/-!
# Places of the chart near the circle of a corner

A point of the chart in the thin tube of a corner circle is a place of a front of the corner, at
the coordinates of the tube.  Close to either axis of the quadrant the place across the circle is
at most the distance to the axis and the other coordinate is an imaginary one of the chart; ahead
of the circle the place is off both axes.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_quadrant_eq_loop`: the tube in the chart.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.eq_corner_of_quadrant_eq`: no other places meet it.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.le_of_cornerPlaces_fst_le`,
  `DiscEmbedding.PlumbedDiscs.CornerPlan.le_of_cornerPlaces_snd_le`: near the axes.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.cornerPlaces_pos`: ahead.
-/

open Set Metric Complex
open scoped Manifold

noncomputable section

namespace DiscEmbedding

open CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq pq' : (ι × ℂ) × (ι × ℂ)}
  {R s X h Y c : ℝ}

omit P in
/-- The rotation by the corner keeps the size. -/
theorem abs_le_of_cornerTwist (b : Bool) (s h Y : ℝ) :
    |h| ≤ |(cornerTwist b s h Y).re| + |(cornerTwist b s h Y).im| ∧
      |Y| ≤ |(cornerTwist b s h Y).re| + |(cornerTwist b s h Y).im| := by
  set θ := cornerAngle (4 * s - 2)
  set u := signValue b * Real.cos θ
  have hs1 := Real.abs_sin_le_one θ
  have hu : |u| ≤ 1 := by
    rw [abs_mul, abs_signValue, one_mul]
    exact Real.abs_cos_le_one _
  have hu2 : Real.sin θ ^ 2 + u ^ 2 = 1 := by
    rw [mul_pow, sq (signValue b), signValue_mul_self, one_mul]
    exact Real.sin_sq_add_cos_sq θ
  have hr : (cornerTwist b s h Y).re = Real.sin θ * h - u * Y := rfl
  have hi : (cornerTwist b s h Y).im = u * h + Real.sin θ * Y := rfl
  constructor
  · calc |h| = |Real.sin θ * (cornerTwist b s h Y).re + u * (cornerTwist b s h Y).im| := by
          congr 1; rw [hr, hi]; linear_combination -h * hu2
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs1)
          (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu))
  · calc |Y| = |-(u * (cornerTwist b s h Y).re) + Real.sin θ * (cornerTwist b s h Y).im| := by
          congr 1; rw [hr, hi]; linear_combination -Y * hu2
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add
          (by rw [abs_neg, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu)
          (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs1))

/-- **The tube of a corner circle in the chart.** -/
theorem exists_quadrant_eq_loop (hpq : pq ∈ C.pairs) (hR : 8 * R ≤ P.scale) (s : ℝ)
    (hX : |X| ≤ R) (hh : |h| ≤ R) (hY : |Y| ≤ R) :
    ∃ s' ∈ Icc (-13 / 64 : ℝ) (51 / 64),
      P.quadrant pq (P.cornerPlaces s' X, cornerTwist (C.sign pq) s' h Y) =
        P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * ((X : ℂ) + (Y : ℂ) * I)) := by
  obtain ⟨k, hk₁, hk₂⟩ : ∃ k : ℤ, -13 / 64 - s ≤ k ∧ (k : ℝ) < -13 / 64 - s + 1 :=
    ⟨_, Int.le_ceil _, Int.ceil_lt_add_one _⟩
  have hs : s + k ∈ Icc (-13 / 64 : ℝ) (51 / 64) := by constructor <;> linarith
  refine ⟨s + k, hs, (P.quadrant_corner hpq hR hs hX hh hY).trans ?_⟩
  have hk : ((k : ℝ) : ℂ) ∈ circlePeriods := by
    rw [show ((k : ℝ) : ℂ) = k • (1 : ℂ) by simp]
    exact AddSubgroup.zsmul_mem_zmultiples 1 k
  rw [← P.loop_add (pq := pq) ((s : ℂ) + (h : ℂ) * I, cornerPhase * ((X : ℂ) + (Y : ℂ) * I)) hk]
  refine congrArg (P.loop pq) (Prod.ext ?_ rfl)
  dsimp only
  push_cast
  ring

/-- The front meets the first end only at the end of its parameter. -/
theorem eq_of_cornerPlaces_fst_eq_middle (hR : 8 * R ≤ P.scale) (hX : |X| ≤ R)
    (he : (P.cornerPlaces s X).1 = P.middle) : s = 51 / 64 := by
  have ht := P.scale_pos.1
  simp only [cornerPlaces, middle] at he
  rcases le_or_gt (2 / 3) (4 * s - 2) with h3 | h3
  · rw [cornerAngle_of_ge h3, Real.cos_pi_div_two, mul_zero, add_zero,
      cornerFoot_of_le (by linarith)] at he
    have : P.scale * (4 * s - 2 - 19 / 16) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · have h1 : P.scale * cornerFoot (4 * s - 2) ≤ P.scale * (2 / 3) := by
      refine mul_le_mul_of_nonneg_left ((cornerFoot_monotone h3.le).trans ?_) ht.le
      rw [cornerFoot_of_le (by norm_num)]
    have h2 : |X * Real.cos (cornerAngle (4 * s - 2))| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hX
    linarith [(abs_le.1 h2).2]

/-- The front meets the second end only at the start of its parameter. -/
theorem eq_of_cornerPlaces_snd_eq (hR : 8 * R ≤ P.scale) (hX : |X| ≤ R)
    (he : (P.cornerPlaces s X).2 = P.len - P.middle) : s = -13 / 64 := by
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  rcases le_or_gt s (1 / 4) with h4 | h4
  · rw [P.cornerPlaces_row X h4] at he
    dsimp only at he
    refine (strictMono_stripPos ht (by linarith : 5 * P.scale ≤ P.len)).injective ?_
    rw [stripPos_of_le _ _ (show (-13 / 64 : ℝ) ≤ 3 / 32 by norm_num)]
    simp only [middle] at he
    linarith
  · exfalso
    simp only [cornerPlaces, if_pos h4.le, middle] at he
    have h1 : P.scale * cornerFoot (1 - (4 * s - 2)) ≤ P.scale * 2 := by
      refine mul_le_mul_of_nonneg_left
        ((cornerFoot_monotone (show 1 - (4 * s - 2) ≤ 2 by linarith)).trans ?_) ht.le
      rw [cornerFoot_of_le (by norm_num)]
    have h2 : |X * Real.sin (cornerAngle (4 * s - 2))| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hX
    linarith [(abs_le.1 h2).2]

/-- **Only places of the front meet the tube.** -/
theorem eq_corner_of_quadrant_eq (hR : 8 * R ≤ P.scale) (hrow : P.RowsIn (2 * R))
    (hpq : pq ∈ C.pairs) (hpq' : pq' ∈ C.pairs) {y : (ℝ × ℝ) × ℂ}
    (hy : y ∈ P.quadrantDom (2 * R)) (hs : s ∈ Icc (-13 / 64 : ℝ) (51 / 64)) (hX : |X| ≤ R)
    (hh : |h| ≤ R) (hY : |Y| ≤ R)
    (he : P.quadrant pq' y = P.quadrant pq (P.cornerPlaces s X, cornerTwist (C.sign pq) s h Y)) :
    pq' = pq ∧ ∃ s' ∈ Icc (-13 / 64 : ℝ) (51 / 64),
      y = (P.cornerPlaces s' X, cornerTwist (C.sign pq) s' h Y) := by
  have hR0 : 0 ≤ R := (abs_nonneg X).trans hX
  obtain ⟨rfl, e | hg | hg⟩ := P.quadrant_eq_cases (by linarith [P.scale_pos.1]) hrow hpq' hpq hy
    (P.cornerPlaces_mem hR hs hX hh hY) he
  · exact ⟨rfl, s, hs, e⟩
  · obtain ⟨e1, e2, e3, e4⟩ := hg
    obtain rfl := P.eq_of_cornerPlaces_snd_eq hR hX e2
    obtain ⟨f1, f2, f3, f4⟩ := P.quadrantGlue_corner pq' X h Y
    refine ⟨rfl, 51 / 64, by norm_num, Prod.ext (Prod.ext ?_ (e3.symm.trans f3)) ?_⟩
    · exact e1.trans f1.symm
    · dsimp only at e4 f4 ⊢
      have e5 := Complex.ext_iff.1 (e4.symm.trans f4)
      simp only [neg_inj, mul_eq_mul_left_iff] at e5
      have hs0 : signValue (C.sign pq') ≠ 0 := fun e => by
        have := abs_signValue (C.sign pq'); rw [e, abs_zero] at this; exact zero_ne_one this
      simp only [hs0, or_false] at e5
      exact Complex.ext e5.2 e5.1
  · obtain ⟨e1, e2, e3, e4⟩ := hg
    obtain rfl := P.eq_of_cornerPlaces_fst_eq_middle hR hX e1
    obtain ⟨f1, f2, f3, f4⟩ := P.quadrantGlue_corner pq' X h Y
    exact ⟨rfl, -13 / 64, by norm_num,
      Prod.ext (Prod.ext (e3.trans f3.symm) (e2.trans f2.symm)) (e4.trans f4.symm)⟩

/-- **Near the first axis** the place across is no further and the other coordinate is real. -/
theorem le_of_cornerPlaces_fst_le (b : Bool) (hR : 8 * R ≤ P.scale) (hc : 8 * c ≤ P.scale)
    (hX : |X| ≤ R) (hp : (P.cornerPlaces s X).1 ≤ c) :
    X ≤ c ∧ |Y| = |(cornerTwist b s h Y).re| := by
  have ht := P.scale_pos.1
  simp only [cornerPlaces] at hp
  rcases le_or_gt (4 * s - 2) (1 / 3) with h3 | h3
  · have hθ := cornerAngle_of_le h3
    rw [hθ, Real.cos_zero, mul_one] at hp
    exact ⟨by linarith [mul_nonneg ht.le (cornerFoot_nonneg (4 * s - 2))],
      by simp [cornerTwist, hθ, abs_signValue]⟩
  · exfalso
    have h1 : P.scale * (1 / 3) ≤ P.scale * cornerFoot (4 * s - 2) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (cornerFoot_monotone h3.le)) ht.le
      rw [cornerFoot_of_le (by norm_num)]
    have h2 : |X * Real.cos (cornerAngle (4 * s - 2))| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hX
    linarith [(abs_le.1 h2).1]

/-- **Near the second axis** likewise. -/
theorem le_of_cornerPlaces_snd_le (b : Bool) (hR : 8 * R ≤ P.scale) (hc : 8 * c ≤ P.scale)
    (hs : s ∈ Icc (-13 / 64 : ℝ) (51 / 64)) (hX : |X| ≤ R) (hq : (P.cornerPlaces s X).2 ≤ c) :
    X ≤ c ∧ |Y| = |(cornerTwist b s h Y).im| := by
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  rcases le_or_gt s (1 / 4) with h4 | h4
  · obtain ⟨-, g⟩ := P.stripPos_mem_corner ⟨hs.1, h4⟩
    rw [P.cornerPlaces_row X h4] at hq
    dsimp only at hq
    linarith
  simp only [cornerPlaces, if_pos h4.le] at hq
  rcases le_or_gt (2 / 3) (4 * s - 2) with h3 | h3
  · have hθ := cornerAngle_of_ge h3
    rw [hθ, Real.sin_pi_div_two, mul_one] at hq
    exact ⟨by linarith [mul_nonneg ht.le (cornerFoot_nonneg (1 - (4 * s - 2)))],
      by simp [cornerTwist, hθ]⟩
  · exfalso
    have h1 : P.scale * (1 / 3) ≤ P.scale * cornerFoot (1 - (4 * s - 2)) := by
      refine mul_le_mul_of_nonneg_left
        (le_trans ?_ (cornerFoot_monotone (show 1 / 3 ≤ 1 - (4 * s - 2) by linarith))) ht.le
      rw [cornerFoot_of_le (by norm_num)]
    have h2 : |X * Real.sin (cornerAngle (4 * s - 2))| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hX
    linarith [(abs_le.1 h2).1]

/-- **Ahead of the circle** a place is off both axes. -/
theorem cornerPlaces_pos (hR : 8 * R ≤ P.scale) (hs : s ∈ Icc (-13 / 64 : ℝ) (51 / 64))
    (hX : 0 < X) (hXR : X ≤ R) : 0 < (P.cornerPlaces s X).1 ∧ 0 < (P.cornerPlaces s X).2 := by
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  rcases le_or_gt s (1 / 4) with h4 | h4
  · obtain ⟨-, g⟩ := P.stripPos_mem_corner ⟨hs.1, h4⟩
    rw [P.cornerPlaces_row X h4]
    exact ⟨hX, by dsimp only; linarith⟩
  simp only [cornerPlaces, if_pos h4.le]
  have c0 := cos_cornerAngle_nonneg (4 * s - 2)
  have s0 := sin_cornerAngle_nonneg (4 * s - 2)
  constructor
  · rcases le_or_gt (2 / 3) (4 * s - 2) with h3 | h3
    · exact add_pos_of_pos_of_nonneg (mul_pos ht (cornerFoot_pos (by linarith)))
        (mul_nonneg hX.le c0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (cornerFoot_nonneg _))
        (mul_pos hX (cos_cornerAngle_pos h3))
  · rcases le_or_gt (4 * s - 2) (1 / 3) with h3 | h3
    · exact add_pos_of_pos_of_nonneg (mul_pos ht (cornerFoot_pos (by linarith)))
        (mul_nonneg hX.le s0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (cornerFoot_nonneg _))
        (mul_pos hX (sin_cornerAngle_pos h3))

end PlumbedDiscs.CornerPlan

end DiscEmbedding
