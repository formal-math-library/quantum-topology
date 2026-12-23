/-
A square as a handle that hangs under a line.
-/
import Mathlib.Topology.UnitInterval

/-!
# A square as a handle under a line

A handle hangs under the line `y = 0` of the plane: two legs under the intervals from `a` to
`a + 1 / 2` and from `b` to `b + 1 / 2`, joined by a bar.  It is a closed square, two opposite sides
of which are the two intervals on the line, and the parametrisations of these sides are arbitrary.

## Main results

* `GluingPattern.GluedDisc.exists_handle`: the square as a handle.
-/

open Set unitInterval

noncomputable section

namespace GluingPattern.GluedDisc

/-! ### A path round half a square -/

/-- The first coordinate on the path round the lower half of the square `[-1, 1]²`. -/
def pathX (s : ℝ) : ℝ := max (-1) (min 1 (4 * s - 2))

/-- The second coordinate on the path round the lower half of the square `[-1, 1]²`. -/
def pathY (s : ℝ) : ℝ := max (-1) (-(4 * min s (1 - s)))

/-- The path starts on the left. -/
theorem path_zero : pathX 0 = -1 ∧ pathY 0 = 0 := by
  norm_num [pathX, pathY]

/-- The path ends on the right. -/
theorem path_one : pathX 1 = 1 ∧ pathY 1 = 0 := by
  norm_num [pathX, pathY]

/-- The path runs on the lower half of the square. -/
theorem path_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |pathX s| ≤ 1 ∧ -1 ≤ pathY s ∧ pathY s ≤ 0 ∧ (|pathX s| = 1 ∨ pathY s = -1) := by
  obtain ⟨h0, h1⟩ := hs
  unfold pathX pathY
  rcases le_total s (1 / 4) with h | h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith)]
    norm_num
    constructor <;> linarith
  · rcases le_total s (3 / 4) with h' | h'
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by
        rw [neg_le_neg_iff]
        linarith [le_min h (by linarith : 1 / 4 ≤ 1 - s)])]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, le_rfl, by norm_num, Or.inr rfl⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)]
      norm_num
      constructor <;> linarith

/-- The time on the path is found from the point. -/
theorem path_time {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 / 2 + pathX s * (2 + pathY s) / 4 = s := by
  obtain ⟨h0, h1⟩ := hs
  unfold pathX pathY
  rcases le_total s (1 / 4) with h | h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  · rcases le_total s (3 / 4) with h' | h'
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by
        rw [neg_le_neg_iff]
        linarith [le_min h (by linarith : 1 / 4 ≤ 1 - s)])]
      ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring

/-- Every point of the lower half of the square is on the path. -/
theorem exists_path_eq {x y : ℝ} (hx : |x| ≤ 1) (hy : -1 ≤ y) (hy' : y ≤ 0)
    (h : |x| = 1 ∨ y = -1) : ∃ s ∈ Icc (0 : ℝ) 1, pathX s = x ∧ pathY s = y := by
  obtain ⟨hx0, hx1⟩ := abs_le.1 hx
  rcases h with h | rfl
  · rcases (abs_eq zero_le_one).1 h with rfl | rfl
    · refine ⟨1 + y / 4, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [pathX, min_eq_left (by linarith), max_eq_right (by linarith)]
      · rw [pathY, min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    · refine ⟨-y / 4, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [pathX, min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [pathY, min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
  · refine ⟨(x + 2) / 4, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [pathX, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [pathY, max_eq_left]
      rw [neg_le_neg_iff]
      linarith [le_min (by linarith : 1 / 4 ≤ (x + 2) / 4) (by linarith : 1 / 4 ≤ 1 - (x + 2) / 4)]

/-! ### The handle -/

variable {a b : ℝ}

/-- The point of the handle at the time `s` on the path of depth `τ`, from the outside for `τ = 0`
to the inside for `τ = 1`. -/
def frame (a b s τ : ℝ) : ℝ × ℝ :=
  ((a + b) / 2 + 1 / 4 + (b - a + 1 / 2 - τ) / 2 * pathX s, (2 - τ) * pathY s)

/-- The depth of a point of the handle. -/
def depth (a b : ℝ) (q : ℝ × ℝ) : ℝ :=
  min (b - a + 1 / 2 - 2 * |q.1 - ((a + b) / 2 + 1 / 4)|) (2 + q.2)

/-- The depth of a point of the handle is found from the point. -/
theorem depth_frame (hab : a + 1 ≤ b) {s τ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hτ : τ ≤ 1) :
    depth a b (frame a b s τ) = τ := by
  obtain ⟨h1, h2, h3, h4⟩ := path_mem hs
  have hW : 0 < (b - a + 1 / 2 - τ) / 2 := by linarith
  have hD : 0 < 2 - τ := by linarith
  rw [depth, frame, add_sub_cancel_left, abs_mul, abs_of_pos hW]
  rcases h4 with h4 | h4
  · rw [h4, min_eq_left (by nlinarith)]
    ring
  · rw [h4, min_eq_right (by nlinarith)]
    ring

/-- The points of the handle are distinct. -/
theorem frame_injective (hab : a + 1 ≤ b) {s τ s' τ' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hτ : τ ≤ 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hτ' : τ' ≤ 1) (h : frame a b s τ = frame a b s' τ') :
    s = s' ∧ τ = τ' := by
  obtain rfl : τ = τ' := by rw [← depth_frame hab hs hτ, h, depth_frame hab hs' hτ']
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 : pathX s = pathX s' :=
    mul_left_cancel₀ (by linarith : (b - a + 1 / 2 - τ) / 2 ≠ 0) (add_left_cancel h1)
  have h4 : pathY s = pathY s' := mul_left_cancel₀ (by linarith : 2 - τ ≠ 0) h2
  exact ⟨by rw [← path_time hs, h3, h4, path_time hs'], rfl⟩

/-- The part of the plane under the line `y = 0` that the inside of the handle covers. -/
def underLine (a b : ℝ) : Set (ℝ × ℝ) :=
  {q | q.2 ≤ 0 ∧ -2 < q.2 ∧ ((q.1 ∈ Ioo a (a + 1 / 2) ∨ q.1 ∈ Ioo b (b + 1 / 2)) ∨
    q.2 < -1 ∧ q.1 ∈ Ioo a (b + 1 / 2))}

/-- The handle covers the two legs and the bar. -/
theorem exists_frame_eq (hab : a + 1 ≤ b) {q : ℝ × ℝ} (hq : q ∈ underLine a b) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ τ ∈ Ioo (0 : ℝ) 1, frame a b s τ = q := by
  obtain ⟨x, y⟩ := q
  obtain ⟨h0, h2, h⟩ := hq
  set u := x - ((a + b) / 2 + 1 / 4) with hu
  have hx : |u| < (b - a + 1 / 2) / 2 := by
    refine abs_lt.2 ?_
    rcases h with (h | h) | ⟨-, h⟩ <;> constructor <;> linarith [h.1, h.2]
  have hy : (b - a - 1 / 2) / 2 < |u| ∨ y < -1 := by
    rcases h with (h | h) | ⟨h, -⟩
    · exact Or.inl (lt_abs.2 (Or.inr (by linarith [h.2])))
    · exact Or.inl (lt_abs.2 (Or.inl (by linarith [h.1])))
    · exact Or.inr h
  set τ := depth a b (x, y) with hτ
  have hτ' : τ = min (b - a + 1 / 2 - 2 * |u|) (2 + y) := rfl
  have hτ0 : 0 < τ := lt_min (by linarith) (by linarith)
  have hτ1 : τ < 1 := min_lt_iff.2 (hy.imp (fun h => by linarith) fun h => by linarith)
  have hW : 0 < (b - a + 1 / 2 - τ) / 2 := by linarith
  have hD : 0 < 2 - τ := by linarith
  have hτu : τ ≤ b - a + 1 / 2 - 2 * |u| := min_le_left _ _
  have hτy : τ ≤ 2 + y := min_le_right _ _
  obtain ⟨s, hs, h3, h4⟩ := exists_path_eq (x := u / ((b - a + 1 / 2 - τ) / 2)) (y := y / (2 - τ))
    (by rw [abs_div, abs_of_pos hW, div_le_one hW]; linarith)
    (by rw [le_div_iff₀ hD]; linarith) (div_nonpos_of_nonpos_of_nonneg h0 hD.le) (by
      rcases min_choice (b - a + 1 / 2 - 2 * |u|) (2 + y) with h | h
      · refine Or.inl ?_
        rw [abs_div, abs_of_pos hW, div_eq_one_iff_eq hW.ne']
        linarith
      · refine Or.inr ?_
        rw [div_eq_iff hD.ne']
        linarith)
  refine ⟨s, hs, τ, ⟨hτ0, hτ1⟩, Prod.ext ?_ ?_⟩
  · rw [frame, h3, mul_div_cancel₀ _ hW.ne', hu]
    ring
  · rw [frame, h4, mul_div_cancel₀ _ hD.ne']

/-- The handle stays on the two legs and the bar. -/
theorem frame_mem_underLine (hab : a + 1 ≤ b) {s τ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) : frame a b s τ ∈ underLine a b := by
  obtain ⟨h1, h2, h3, h4⟩ := path_mem hs
  obtain ⟨h5, h6⟩ := abs_le.1 h1
  have hW : 0 < (b - a + 1 / 2 - τ) / 2 := by linarith [hτ.2]
  have hD : 0 < 2 - τ := by linarith [hτ.2]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hD.le h3, ?_, ?_⟩
  · show -2 < (2 - τ) * pathY s
    nlinarith [hτ.1]
  · show ((a + b) / 2 + 1 / 4 + (b - a + 1 / 2 - τ) / 2 * pathX s ∈ Ioo a (a + 1 / 2) ∨
      (a + b) / 2 + 1 / 4 + (b - a + 1 / 2 - τ) / 2 * pathX s ∈ Ioo b (b + 1 / 2)) ∨
      (2 - τ) * pathY s < -1 ∧
        (a + b) / 2 + 1 / 4 + (b - a + 1 / 2 - τ) / 2 * pathX s ∈ Ioo a (b + 1 / 2)
    rcases h4 with h4 | h4
    · rcases (abs_eq zero_le_one).1 h4 with h4 | h4 <;> rw [h4]
      · exact Or.inl (Or.inr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      · exact Or.inl (Or.inl ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    · rw [h4]
      exact Or.inr ⟨by linarith [hτ.2], by nlinarith [hτ.1], by nlinarith [hτ.1]⟩

/-- **A square as a handle.**  The sides over `0` and `1` of a closed square are glued to two
intervals of the line, and the rest of the square hangs under the line. -/
theorem exists_handle (hab : a + 1 ≤ b) {p q : I → ℝ} (hp : Continuous p) (hp' : StrictMono p)
    (hp0 : p 0 = a) (hp1 : p 1 = a + 1 / 2) (hq : Continuous q) (hq' : StrictMono q)
    (hq0 : q 0 = b) (hq1 : q 1 = b + 1 / 2) :
    ∃ H : I × I → ℝ × ℝ, Continuous H ∧ Function.Injective H ∧ (∀ t, H (0, t) = (p t, 0)) ∧
      (∀ t, H (1, t) = (q (σ t), 0)) ∧ (∀ s t, s ≠ 0 → s ≠ 1 → (H (s, t)).2 < 0) ∧
      H '' (univ ×ˢ Ioo 0 1) = underLine a b := by
  let mix : I → I → ℝ := fun s t => (1 - s) * (2 * (p t - a)) + s * (2 * (b + 1 / 2 - q (σ t)))
  have hmix : Continuous fun x : I × I => mix x.1 x.2 := by fun_prop
  have hmono : ∀ s, StrictMono (mix s) := fun s t t' ht => by
    have h1 := hp' ht
    have h2 := hq' (strictAnti_symm ht)
    rcases s.2.1.eq_or_lt with h | h
    · simp only [mix, ← h]
      linarith
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 s.2.2))
        (mul_lt_mul_of_pos_left (by linarith) h)
  have hmix0 : ∀ s, mix s 0 = 0 := fun s => by simp [mix, hp0, hq1]
  have hmix1 : ∀ s, mix s 1 = 1 := fun s => by
    simp only [mix, hp1, symm_one, hq0]
    ring
  have hle : ∀ s t, mix s t ≤ 1 := fun s t => (hmix1 s) ▸ (hmono s).monotone le_one'
  have hmem : ∀ s t, t ∈ Ioo (0 : I) 1 → mix s t ∈ Ioo (0 : ℝ) 1 := fun s t ht =>
    ⟨(hmix0 s) ▸ hmono s ht.1, (hmix1 s) ▸ hmono s ht.2⟩
  refine ⟨fun x => frame a b x.1 (mix x.1 x.2), ?_, ?_, fun t => ?_, fun t => ?_,
    fun s t h0 h1 => ?_, ?_⟩
  · unfold frame pathX pathY
    fun_prop
  · rintro ⟨s, t⟩ ⟨s', t'⟩ h
    obtain ⟨h1, h2⟩ := frame_injective hab s.2 (hle s t) s'.2 (hle s' t') h
    obtain rfl := Subtype.ext h1
    rw [(hmono s).injective h2]
  · simp only [frame, mix, Icc.coe_zero, path_zero]
    exact Prod.ext (by ring) (by ring)
  · simp only [frame, mix, Icc.coe_one, path_one]
    exact Prod.ext (by ring) (by ring)
  · have h2 : (0 : ℝ) < min (s : ℝ) (1 - s) :=
      lt_min (coe_pos.2 (unitInterval.pos_iff_ne_zero.2 h0))
        (sub_pos.2 (coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 h1)))
    exact mul_neg_of_pos_of_neg (by linarith [hle s t]) (max_lt (by norm_num) (by linarith))
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact frame_mem_underLine hab s.2 (hmem s t ht)
    · obtain ⟨s, hs, τ, hτ, rfl⟩ := exists_frame_eq hab hx
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (f := mix ⟨s, hs⟩)
        (hmix.comp (Continuous.prodMk_right _)) ⟨0, (hmix0 _).trans_le hτ.1.le⟩
        ⟨1, hτ.2.le.trans_eq (hmix1 _).symm⟩
      refine ⟨(⟨s, hs⟩, t), ⟨mem_univ _, ?_, ?_⟩, congrArg (frame a b s) ht⟩
      · exact (hmono _).lt_iff_lt.1 ((hmix0 _).trans_lt (hτ.1.trans_eq ht.symm))
      · exact (hmono _).lt_iff_lt.1 (ht.trans_lt (hτ.2.trans_eq (hmix1 _).symm))

end GluingPattern.GluedDisc

end
