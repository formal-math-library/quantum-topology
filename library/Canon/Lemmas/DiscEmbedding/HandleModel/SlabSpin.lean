/-
The loop of turns of a slice of the block over the lower hole.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.SpinDisc
import Canon.Lemmas.DiscEmbedding.HandleModel.StageChart

/-!
# Turning the slices above the lower hole

For `|x| < 1` the block times the interval above the lower hole is a cube in each slice. Its face on
the hole is turned rigidly, the rest of its boundary is a disc in the back of the handle, turned
about a point off its middle, and the cube is turned radially from its boundary. Going once round
as `x` crosses the slab gives homeomorphisms of the handle less the lower child.
-/

open Set Metric Filter Topology

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock

noncomputable section

/-- The odd map of `[-1, 1]` which squeezes towards the middle by the factor `k`. -/
def squash (k x : ℝ) : ℝ := k * x / (1 - (1 - k) * min |x| 1)

/-- The inverse of the squeeze. -/
def unsquash (k x : ℝ) : ℝ := x / (k + (1 - k) * min |x| 1)

/-- The squeezing factor at a height: none on the hole, sixteen-fold along the other hole. -/
def squeeze (z : ℝ) : ℝ := max (1 / 16) (min 1 (1 - 15 / 32 * (z + 1)))

/-- The width of the slice at a height. -/
def sliceWidth (z : ℝ) : ℝ := max z (-1) + 2

/-- The coordinates of a slice in a cube. -/
def cubeOf (P : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((squash (squeeze P.1.2.2) (P.1.2.1 / sliceWidth P.1.2.2), P.2), (4 * P.1.2.2 - 3) / 7)

/-- The height with the given last coordinate in the cube. -/
def cubeHeight (c : (ℝ × ℝ) × ℝ) : ℝ := (7 * c.2 + 3) / 4

/-- The point of a slice with given coordinates in the cube. -/
def blockOf (x : ℝ) (c : (ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  ((x, unsquash (squeeze (cubeHeight c)) c.1.1 * sliceWidth (cubeHeight c), cubeHeight c), c.1.2)

theorem squeeze_mem (z : ℝ) : squeeze z ∈ Icc (1 / 16 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem one_le_sliceWidth (z : ℝ) : 1 ≤ sliceWidth z := by
  simp only [sliceWidth]
  linarith [le_max_right z (-1)]

theorem squash_den_ge {k : ℝ} (hk : k ∈ Icc (1 / 16 : ℝ) 1) (x : ℝ) :
    k ≤ 1 - (1 - k) * min |x| 1 ∧ k ≤ k + (1 - k) * min |x| 1 := by
  have h1 : (1 - k) * min |x| 1 ≤ (1 - k) * 1 :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [hk.2])
  have h2 : 0 ≤ (1 - k) * min |x| 1 :=
    mul_nonneg (by linarith [hk.2]) (le_min (abs_nonneg _) zero_le_one)
  constructor <;> linarith

theorem abs_squash {k : ℝ} (hk : k ∈ Icc (1 / 16 : ℝ) 1) {x : ℝ} (hx : |x| ≤ 1) :
    |squash k x| = k * |x| / (1 - (1 - k) * |x|) := by
  have h := (squash_den_ge hk x).1
  rw [min_eq_left hx] at h
  rw [squash, min_eq_left hx, abs_div, abs_mul, abs_of_pos (by linarith [hk.1] : 0 < k),
    abs_of_pos (by linarith [hk.1] : 0 < 1 - (1 - k) * |x|)]

theorem abs_squash_le {k : ℝ} (hk : k ∈ Icc (1 / 16 : ℝ) 1) {x : ℝ} (hx : |x| ≤ 1) :
    |squash k x| ≤ 1 := by
  have h := (squash_den_ge hk x).1
  rw [min_eq_left hx] at h
  rw [abs_squash hk hx, div_le_one (by linarith [hk.1])]
  nlinarith [abs_nonneg x]

theorem abs_unsquash {k : ℝ} (hk : k ∈ Icc (1 / 16 : ℝ) 1) {x : ℝ} (hx : |x| ≤ 1) :
    |unsquash k x| = |x| / (k + (1 - k) * |x|) := by
  have h := (squash_den_ge hk x).2
  rw [min_eq_left hx] at h
  rw [unsquash, min_eq_left hx, abs_div, abs_of_pos (by linarith [hk.1] : 0 < k + (1 - k) * |x|)]

theorem abs_unsquash_le {k : ℝ} (hk : k ∈ Icc (1 / 16 : ℝ) 1) {x : ℝ} (hx : |x| ≤ 1) :
    |unsquash k x| ≤ 1 := by
  have h := (squash_den_ge hk x).2
  rw [min_eq_left hx] at h
  rw [abs_unsquash hk hx, div_le_one (by linarith [hk.1])]
  nlinarith [abs_nonneg x, hk.1]

theorem unsquash_squash {k : ℝ} (hk : k ∈ Icc (1 / 16 : ℝ) 1) {x : ℝ} (hx : |x| ≤ 1) :
    unsquash k (squash k x) = x := by
  have h := (squash_den_ge hk x).1
  rw [min_eq_left hx] at h
  have hk0 : 0 < k := by linarith [hk.1]
  rw [unsquash, min_eq_left (abs_squash_le hk hx), abs_squash hk hx, squash, min_eq_left hx]
  have hd : 1 - (1 - k) * |x| ≠ 0 := by linarith
  rw [show k + (1 - k) * (k * |x| / (1 - (1 - k) * |x|)) = k / (1 - (1 - k) * |x|) by
    field_simp; ring]
  field_simp

theorem squash_unsquash {k : ℝ} (hk : k ∈ Icc (1 / 16 : ℝ) 1) {x : ℝ} (hx : |x| ≤ 1) :
    squash k (unsquash k x) = x := by
  have h := (squash_den_ge hk x).2
  rw [min_eq_left hx] at h
  have hk0 : 0 < k := by linarith [hk.1]
  rw [squash, min_eq_left (abs_unsquash_le hk hx), abs_unsquash hk hx, unsquash, min_eq_left hx]
  have hd : k + (1 - k) * |x| ≠ 0 := by linarith
  rw [show 1 - (1 - k) * (|x| / (k + (1 - k) * |x|)) = k / (k + (1 - k) * |x|) by
    field_simp; ring]
  field_simp

theorem abs_squash_eq_one_iff {k : ℝ} (hk : k ∈ Icc (1 / 16 : ℝ) 1) {x : ℝ} (hx : |x| ≤ 1) :
    |squash k x| = 1 ↔ |x| = 1 := by
  have h := (squash_den_ge hk x).1
  rw [min_eq_left hx] at h
  rw [abs_squash hk hx, div_eq_one_iff_eq (by linarith [hk.1])]
  constructor <;> intro e <;> [skip; rw [e]] <;> [nlinarith; ring]

theorem continuous_cubeOf : Continuous cubeOf := by
  unfold cubeOf squash squeeze sliceWidth
  refine Continuous.prodMk (Continuous.prodMk (Continuous.div (Continuous.mul (by fun_prop) ?_) ?_
    fun P => ?_) (by fun_prop)) (by fun_prop)
  · exact Continuous.div (by fun_prop) (by fun_prop) fun P => by
      linarith [le_max_right P.1.2.2 (-1)]
  · refine continuous_const.sub ((continuous_const.sub (by fun_prop)).mul (Continuous.min ?_
      continuous_const))
    exact (Continuous.div (by fun_prop) (by fun_prop) fun P => by
      linarith [le_max_right P.1.2.2 (-1)]).abs
  · have := (squash_den_ge (squeeze_mem P.1.2.2) (P.1.2.1 / sliceWidth P.1.2.2)).1
    simp only [squeeze, sliceWidth] at this
    linarith [le_max_left (1 / 16 : ℝ) (min 1 (1 - 15 / 32 * (P.1.2.2 + 1)))]

theorem continuous_blockOf : Continuous fun p : ℝ × ((ℝ × ℝ) × ℝ) => blockOf p.1 p.2 := by
  unfold blockOf unsquash squeeze sliceWidth cubeHeight
  refine Continuous.prodMk (continuous_fst.prodMk (Continuous.prodMk
    (Continuous.mul ?_ (by fun_prop)) (by fun_prop))) (by fun_prop)
  refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
  have := (squash_den_ge (squeeze_mem (cubeHeight p.2)) p.2.1.1).2
  simp only [squeeze, cubeHeight] at this
  linarith [le_max_left (1 / 16 : ℝ) (min 1 (1 - 15 / 32 * ((7 * p.2.2 + 3) / 4 + 1)))]

/-- The slab above the lower hole. -/
def upperSlab : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  {P | P ∈ thickBlock ∧ |P.1.1| < 1 ∧ -1 ≤ P.1.2.2}

theorem upperSlab_bounds {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ upperSlab) :
    |P.1.2.1| ≤ sliceWidth P.1.2.2 ∧ P.1.2.2 ≤ 5 / 2 ∧ |P.2| ≤ 1 := by
  obtain ⟨⟨hg, hu⟩, -, hz⟩ := hP
  refine ⟨?_, ?_, abs_le.2 hu⟩ <;>
    rcases min_le_iff.1 (show min _ _ ≤ (1 : ℝ) from hg) with h | h
  · simp only [gaugeA, max_le_iff] at h
    linarith [one_le_sliceWidth P.1.2.2]
  · rw [sliceWidth, max_eq_left hz]
    exact (gaugeA_swap_le_one_iff.1 h).2.2.1
  · simp only [gaugeA, max_le_iff] at h
    linarith
  · exact (gaugeA_swap_le_one_iff.1 h).2.2.2

theorem abs_sliceRatio_le {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ upperSlab) :
    |P.1.2.1 / sliceWidth P.1.2.2| ≤ 1 := by
  have := one_le_sliceWidth P.1.2.2
  rw [abs_div, abs_of_pos (show 0 < sliceWidth P.1.2.2 by linarith), div_le_one (by linarith)]
  exact (upperSlab_bounds hP).1

theorem norm_cubeOf_le {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ upperSlab) : ‖cubeOf P‖ ≤ 1 := by
  obtain ⟨-, hz, hu⟩ := upperSlab_bounds hP
  refine max_le (max_le (abs_squash_le (squeeze_mem _) (abs_sliceRatio_le hP)) hu) ?_
  show |(4 * P.1.2.2 - 3) / 7| ≤ 1
  exact abs_le.2 ⟨by linarith [hP.2.2], by linarith⟩

theorem cube_bounds {c : (ℝ × ℝ) × ℝ} (hc : ‖c‖ ≤ 1) :
    |c.1.1| ≤ 1 ∧ |c.1.2| ≤ 1 ∧ cubeHeight c ∈ Icc (-1 : ℝ) (5 / 2) := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hc
  obtain ⟨h1, h2⟩ := abs_le.1 hc.2
  exact ⟨hc.1.1, hc.1.2, by simp only [cubeHeight]; linarith, by simp only [cubeHeight]; linarith⟩

theorem blockOf_mem {x : ℝ} (hx : |x| < 1) {c : (ℝ × ℝ) × ℝ} (hc : ‖c‖ ≤ 1) :
    blockOf x c ∈ upperSlab := by
  obtain ⟨h1, h2, h3, h4⟩ := cube_bounds hc
  refine ⟨⟨?_, abs_le.1 h2⟩, hx, h3⟩
  refine min_le_of_right_le (gaugeA_swap_le_one_iff.2 ⟨hx.le, h3, ?_, h4⟩)
  show |_ * sliceWidth _| ≤ cubeHeight c + 2
  have hw : sliceWidth (cubeHeight c) = cubeHeight c + 2 := by rw [sliceWidth, max_eq_left h3]
  rw [hw, abs_mul, abs_of_nonneg (a := cubeHeight c + 2) (by linarith)]
  exact mul_le_of_le_one_left (by linarith) (abs_unsquash_le (squeeze_mem _) h1)

theorem cubeOf_blockOf (x : ℝ) {c : (ℝ × ℝ) × ℝ} (hc : ‖c‖ ≤ 1) : cubeOf (blockOf x c) = c := by
  obtain ⟨h1, -, -⟩ := cube_bounds hc
  simp only [cubeOf, blockOf]
  have := one_le_sliceWidth (cubeHeight c)
  rw [mul_div_cancel_right₀ _ (by linarith : sliceWidth (cubeHeight c) ≠ 0),
    squash_unsquash (squeeze_mem _) h1]
  refine Prod.ext rfl ?_
  show (4 * cubeHeight c - 3) / 7 = c.2
  rw [cubeHeight]
  ring

theorem cubeHeight_cubeOf (P : (ℝ × ℝ × ℝ) × ℝ) : cubeHeight (cubeOf P) = P.1.2.2 := by
  simp only [cubeHeight, cubeOf]
  ring

theorem blockOf_cubeOf {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ upperSlab) :
    blockOf P.1.1 (cubeOf P) = P := by
  have := one_le_sliceWidth P.1.2.2
  simp only [blockOf, cubeHeight_cubeOf]
  rw [show (cubeOf P).1.1 = squash (squeeze P.1.2.2) (P.1.2.1 / sliceWidth P.1.2.2) from rfl,
    unsquash_squash (squeeze_mem _) (abs_sliceRatio_le hP),
    div_mul_cancel₀ _ (by linarith : sliceWidth P.1.2.2 ≠ 0)]
  rfl

/-- The boundary of the cube away from the open face on the hole. -/
def cubeBack : Set ((ℝ × ℝ) × ℝ) := {c | ‖c‖ = 1 ∧ (‖c.1‖ = 1 ∨ c.2 = 1)}

theorem isClosed_cubeBack : IsClosed cubeBack :=
  (isClosed_eq continuous_norm continuous_const).inter
    ((isClosed_eq continuous_fst.norm continuous_const).union
      (isClosed_eq continuous_snd continuous_const))

/-- In the slab the back of the handle is the rest of the boundary of the cube. -/
theorem norm_toHandle_snd_eq_one_iff {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ upperSlab) :
    ‖(toHandle P).2‖ = 1 ↔ cubeOf P ∈ cubeBack := by
  obtain ⟨hy, hz, hu⟩ := upperSlab_bounds hP
  have hw : 1 ≤ sliceWidth P.1.2.2 := one_le_sliceWidth _
  have hgle : blockGauge P.1 ≤ 1 := hP.1.1
  have hle : |(blockMap P.1).2| ≤ 1 :=
    (_root_.norm_snd_le _).trans ((norm_blockMap _).trans_le hgle)
  rw [norm_toHandle_snd]
  constructor
  · intro h
    by_contra hc
    have hu1 : |P.2| < 1 ∧ |P.1.2.1| < sliceWidth P.1.2.2 ∧ P.1.2.2 < 5 / 2 := by
      have hn := norm_cubeOf_le hP
      have key : ‖(cubeOf P).1‖ < 1 ∧ (cubeOf P).2 < 1 := by
        simp only [cubeBack, mem_ofPred_eq, not_and_or, not_or] at hc
        rcases hc with hc | ⟨hc, hc'⟩
        · have hlt := lt_of_le_of_ne hn hc
          exact ⟨(_root_.norm_fst_le _).trans_lt hlt,
            (le_abs_self _).trans_lt ((_root_.norm_snd_le (cubeOf P)).trans_lt hlt)⟩
        · exact ⟨lt_of_le_of_ne ((_root_.norm_fst_le _).trans hn) hc,
            lt_of_le_of_ne ((le_abs_self _).trans ((_root_.norm_snd_le (cubeOf P)).trans hn)) hc'⟩
      refine ⟨(_root_.norm_snd_le (cubeOf P).1).trans_lt key.1, ?_, ?_⟩
      · by_contra hge
        have he : |P.1.2.1 / sliceWidth P.1.2.2| = 1 := by
          rw [abs_div, abs_of_pos (show 0 < sliceWidth P.1.2.2 by linarith),
            div_eq_one_iff_eq (by linarith)]
          linarith
        have := (_root_.norm_fst_le (cubeOf P).1).trans_lt key.1
        rw [show ((cubeOf P).1.1) = squash _ _ from rfl, Real.norm_eq_abs,
          (abs_squash_eq_one_iff (squeeze_mem _) he.le).2 he] at this
        exact lt_irrefl _ this
      · have := key.2
        simp only [cubeOf] at this
        linarith
    have hg : blockGauge P.1 < 1 := by
      rw [blockGauge, min_lt_iff]
      rcases lt_or_eq_of_le hP.2.2 with hz' | hz'
      · right
        have hy' := hu1.2.1
        rw [sliceWidth, max_eq_left hz'.le] at hy'
        simp only [gaugeA, swap, max_lt_iff]
        exact ⟨hP.2.1, by linarith, by linarith, by linarith [hu1.2.2]⟩
      · left
        have hy' := hu1.2.1
        rw [sliceWidth, ← hz', max_self] at hy'
        simp only [gaugeA, max_lt_iff]
        exact ⟨by linarith, by linarith, by linarith [hP.2.1], by linarith⟩
    exact (max_lt ((_root_.norm_snd_le (blockMap P.1)).trans_lt ((norm_blockMap _).trans_lt hg))
      hu1.1).ne h
  · rintro ⟨-, hc⟩
    refine le_antisymm (max_le hle hu) ?_
    have band : |P.1.2.1| = P.1.2.2 + 2 ∨ P.1.2.2 = 5 / 2 →
        1 ≤ max |(blockMap P.1).2| |P.2| := fun hor => by
      have hb : P.1 ∈ bottom := Or.inl (mem_band_iff.2 ⟨hP.2.1.le, ⟨hP.2.2, hz⟩, by
        rwa [sliceWidth, max_eq_left hP.2.2] at hy, hor⟩)
      rw [blockMap_bottom hb, abs_neg, abs_one]
      exact le_max_left _ _
    rcases hc with hc | hc
    · rw [Prod.norm_def] at hc
      rcases max_choice ‖(cubeOf P).1.1‖ ‖(cubeOf P).1.2‖ with e | e <;> rw [e] at hc
      · refine band (Or.inl ?_)
        have := (abs_squash_eq_one_iff (squeeze_mem _) (abs_sliceRatio_le hP)).1 hc
        rw [abs_div, abs_of_pos (show 0 < sliceWidth P.1.2.2 by linarith),
          div_eq_one_iff_eq (by linarith), sliceWidth, max_eq_left hP.2.2] at this
        exact this
      · exact hc.ge.trans (le_max_right _ _)
    · refine band (Or.inr ?_)
      simp only [cubeOf] at hc
      linarith

/-- The radius of the back disc at a height. -/
def discHeight (z : ℝ) : ℝ :=
  51 / 100 + 49 / 200 * max 0 (1 - z) - 1 / 25 * max 0 (min (z - 1) (1 / 2)) -
    171 / 400 * max 0 (z - 3 / 2)

/-- The height with the given radius in the back disc. -/
def heightOfRadius (r : ℝ) : ℝ :=
  1 - 200 / 49 * max 0 (r - 51 / 100) + 25 * max 0 (min (51 / 100 - r) (1 / 50)) +
    400 / 171 * max 0 (49 / 100 - r)

theorem discHeight_pieces (z : ℝ) :
    (z ≤ 1 → discHeight z = 51 / 100 + 49 / 200 * (1 - z)) ∧
    (z ∈ Icc (1 : ℝ) (3 / 2) → discHeight z = 51 / 100 - 1 / 25 * (z - 1)) ∧
    (3 / 2 ≤ z → discHeight z = 49 / 100 - 171 / 400 * (z - 3 / 2)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold discHeight
  · rw [max_eq_right (by linarith : 0 ≤ 1 - z), min_eq_left (by linarith : z - 1 ≤ 1 / 2),
      max_eq_left (by linarith : z - 1 ≤ 0), max_eq_left (by linarith : z - 3 / 2 ≤ 0)]
    ring
  · rw [max_eq_left (by linarith [h.1] : 1 - z ≤ 0), min_eq_left (by linarith [h.2]),
      max_eq_right (by linarith [h.1] : 0 ≤ z - 1), max_eq_left (by linarith [h.2] : z - 3 / 2 ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 1 - z ≤ 0), min_eq_right (by linarith : 1 / 2 ≤ z - 1),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), max_eq_right (by linarith : 0 ≤ z - 3 / 2)]
    ring

theorem heightOfRadius_pieces (r : ℝ) :
    (51 / 100 ≤ r → heightOfRadius r = 1 - 200 / 49 * (r - 51 / 100)) ∧
    (r ∈ Icc (49 / 100 : ℝ) (51 / 100) → heightOfRadius r = 1 + 25 * (51 / 100 - r)) ∧
    (r ≤ 49 / 100 → heightOfRadius r = 3 / 2 + 400 / 171 * (49 / 100 - r)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold heightOfRadius
  · rw [max_eq_right (by linarith : 0 ≤ r - 51 / 100), min_eq_left (by linarith),
      max_eq_left (by linarith : 51 / 100 - r ≤ 0), max_eq_left (by linarith : 49 / 100 - r ≤ 0)]
    ring
  · rw [max_eq_left (by linarith [h.2] : r - 51 / 100 ≤ 0), min_eq_left (by linarith [h.1]),
      max_eq_right (by linarith [h.2] : 0 ≤ 51 / 100 - r),
      max_eq_left (by linarith [h.1] : 49 / 100 - r ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : r - 51 / 100 ≤ 0), min_eq_right (by linarith),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 50), max_eq_right (by linarith : 0 ≤ 49 / 100 - r)]
    ring

theorem discHeight_spec {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) (5 / 2)) :
    discHeight z ∈ Icc (1 / 16 : ℝ) 1 ∧ heightOfRadius (discHeight z) = z := by
  obtain ⟨a, b, c⟩ := discHeight_pieces z
  rcases le_total z 1 with h | h
  · rw [a h]
    refine ⟨⟨by linarith, by linarith [hz.1]⟩, ?_⟩
    rw [(heightOfRadius_pieces _).1 (by linarith)]
    ring
  rcases le_total z (3 / 2) with h' | h'
  · rw [b ⟨h, h'⟩]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [(heightOfRadius_pieces _).2.1 ⟨by linarith, by linarith⟩]
    ring
  · rw [c h']
    refine ⟨⟨by linarith [hz.2], by linarith⟩, ?_⟩
    rw [(heightOfRadius_pieces _).2.2 (by linarith)]
    ring

theorem heightOfRadius_spec {r : ℝ} (hr : r ∈ Icc (1 / 16 : ℝ) 1) :
    heightOfRadius r ∈ Icc (-1 : ℝ) (5 / 2) ∧ discHeight (heightOfRadius r) = r := by
  obtain ⟨a, b, c⟩ := heightOfRadius_pieces r
  rcases le_total (51 / 100) r with h | h
  · rw [a h]
    refine ⟨⟨by linarith [hr.2], by linarith⟩, ?_⟩
    rw [(discHeight_pieces _).1 (by linarith)]
    ring
  rcases le_total (49 / 100) r with h' | h'
  · rw [b ⟨h', h⟩]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [(discHeight_pieces _).2.1 ⟨by linarith, by linarith⟩]
    ring
  · rw [c h']
    refine ⟨⟨by linarith, by linarith [hr.1]⟩, ?_⟩
    rw [(discHeight_pieces _).2.2 (by linarith)]
    ring

theorem round_smul {r : ℝ} (hr : 0 ≤ r) (v : ℝ × ℝ) : round (r • v) = r • round v := by
  conv_lhs => rw [← square_round v, ← square_smul hr, round_square]

/-- A point of the back of the cube in the disc. -/
def backDisc (c : (ℝ × ℝ) × ℝ) : ℂ := discHeight (cubeHeight c) • round c.1

/-- The point of the back of the cube given by a point of the disc. -/
def backPoint (q : ℂ) : (ℝ × ℝ) × ℝ :=
  ((max (1 / 16) ‖q‖)⁻¹ • square q, (4 * heightOfRadius (max (1 / 16) ‖q‖) - 3) / 7)

theorem continuous_backDisc : Continuous backDisc := by
  unfold backDisc cubeHeight
  exact ((by unfold discHeight; fun_prop : Continuous discHeight).comp (by fun_prop)).smul
    (continuous_round.comp continuous_fst)

theorem continuous_backPoint : Continuous backPoint := by
  have hr : Continuous fun q : ℂ => max (1 / 16) ‖q‖ := continuous_const.max continuous_norm
  refine ((hr.inv₀ fun q => ?_).smul continuous_square).prodMk
    (((continuous_const.mul ((by unfold heightOfRadius; fun_prop : Continuous heightOfRadius).comp
      hr)).sub continuous_const).div_const _)
  linarith [le_max_left (1 / 16 : ℝ) ‖q‖]

theorem cube_back_height {c : (ℝ × ℝ) × ℝ} (hc : c ∈ cubeBack) :
    discHeight (cubeHeight c) ∈ Icc (1 / 16 : ℝ) 1 ∧
      max (1 / 16) (discHeight (cubeHeight c) * ‖c.1‖) = discHeight (cubeHeight c) := by
  obtain ⟨hc1, hc2⟩ := hc
  have hz := (cube_bounds hc1.le).2.2
  refine ⟨(discHeight_spec hz).1, ?_⟩
  rcases hc2 with h | h
  · rw [h, mul_one, max_eq_right (discHeight_spec hz).1.1]
  · have e : discHeight (cubeHeight c) = 1 / 16 := by
      rw [cubeHeight, h, (discHeight_pieces _).2.2 (by norm_num)]
      norm_num
    rw [e]
    refine max_eq_left (mul_le_of_le_one_right (by norm_num) ?_)
    exact (_root_.norm_fst_le c).trans hc1.le

theorem norm_backDisc_le {c : (ℝ × ℝ) × ℝ} (hc : c ∈ cubeBack) : ‖backDisc c‖ ≤ 1 := by
  obtain ⟨h1, -⟩ := cube_back_height hc
  rw [backDisc, norm_smul, Real.norm_of_nonneg (by linarith [h1.1]), norm_round]
  exact mul_le_one₀ h1.2 (norm_nonneg _) ((_root_.norm_fst_le c).trans hc.1.le)

theorem backPoint_backDisc {c : (ℝ × ℝ) × ℝ} (hc : c ∈ cubeBack) :
    backPoint (backDisc c) = c := by
  obtain ⟨h1, h2⟩ := cube_back_height hc
  have h0 : 0 ≤ discHeight (cubeHeight c) := by linarith [h1.1]
  have hr : max (1 / 16) ‖backDisc c‖ = discHeight (cubeHeight c) := by
    rw [backDisc, norm_smul, Real.norm_of_nonneg h0, norm_round, h2]
  rw [backPoint, hr, (discHeight_spec (cube_bounds hc.1.le).2.2).2, backDisc, square_smul h0,
    square_round, inv_smul_smul₀ (by linarith [h1.1] : discHeight (cubeHeight c) ≠ 0)]
  exact Prod.ext rfl (by show (4 * cubeHeight c - 3) / 7 = c.2; rw [cubeHeight]; ring)

theorem backPoint_mem {q : ℂ} (hq : ‖q‖ ≤ 1) : backPoint q ∈ cubeBack := by
  set r := max (1 / 16) ‖q‖ with hr
  have hr0 : 1 / 16 ≤ r := le_max_left _ _
  obtain ⟨hz, -⟩ := heightOfRadius_spec ⟨hr0, max_le (by norm_num) hq⟩
  have h1 : ‖(backPoint q).1‖ = r⁻¹ * ‖q‖ := by
    rw [backPoint, ← hr, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), norm_square]
  have h2 : |(backPoint q).2| ≤ 1 := by
    show |(4 * heightOfRadius r - 3) / 7| ≤ 1
    exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rcases le_total ‖q‖ (1 / 16) with h | h
  · have htop : (backPoint q).2 = 1 := by
      show (4 * heightOfRadius r - 3) / 7 = 1
      rw [hr, max_eq_left h, (heightOfRadius_pieces _).2.2 (by norm_num)]
      norm_num
    refine ⟨le_antisymm (max_le ?_ h2) ?_, Or.inr htop⟩
    · rw [h1, inv_mul_le_one₀ (by linarith)]
      exact le_max_right _ _
    · refine le_trans (le_of_eq ?_) (_root_.norm_snd_le _)
      rw [htop, norm_one]
  · have h3 : ‖(backPoint q).1‖ = 1 := by
      rw [h1, hr, max_eq_right h, inv_mul_cancel₀ (by linarith)]
    exact ⟨le_antisymm (max_le h3.le h2) (h3.ge.trans (_root_.norm_fst_le _)), Or.inl h3⟩

theorem backDisc_backPoint {q : ℂ} (hq : ‖q‖ ≤ 1) : backDisc (backPoint q) = q := by
  set r := max (1 / 16) ‖q‖ with hr
  have hr0 : 1 / 16 ≤ r := le_max_left _ _
  obtain ⟨-, he⟩ := heightOfRadius_spec ⟨hr0, max_le (by norm_num) hq⟩
  have hz : cubeHeight (backPoint q) = heightOfRadius r := by
    show (7 * ((4 * heightOfRadius r - 3) / 7) + 3) / 4 = _
    ring
  rw [backDisc, hz, he]
  show r • round (r⁻¹ • square q) = q
  rw [round_smul (inv_nonneg.2 (by linarith)), round_square,
    smul_inv_smul₀ (by linarith : r ≠ 0)]

open Classical in
/-- The turn of the boundary of the cube. -/
def spinBoundary (τ : ℝ) (c : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if c ∈ cubeBack then backPoint (spinDisc τ (backDisc c))
  else (square (unitPoint τ * round c.1), -1)

theorem bottom_of_notMem_cubeBack {c : (ℝ × ℝ) × ℝ} (hc : ‖c‖ = 1) (h : c ∉ cubeBack) :
    c.2 = -1 ∧ ‖c.1‖ < 1 := by
  have h1 : ‖c.1‖ ≤ 1 := (_root_.norm_fst_le c).trans hc.le
  have hne1 : ‖c.1‖ ≠ 1 := fun e => h ⟨hc, Or.inl e⟩
  have hne2 : c.2 ≠ 1 := fun e => h ⟨hc, Or.inr e⟩
  refine ⟨?_, lt_of_le_of_ne h1 hne1⟩
  have h2 : |c.2| = 1 := by
    rw [Prod.norm_def] at hc
    rcases max_choice ‖c.1‖ ‖c.2‖ with e | e <;> rw [e] at hc
    exacts [absurd hc hne1, hc]
  rcases abs_choice c.2 with e | e <;> rw [e] at h2
  exacts [absurd h2 hne2, by linarith]

theorem spinBoundary_of_bottom (τ : ℝ) {c : (ℝ × ℝ) × ℝ} (hc : c.2 = -1) :
    spinBoundary τ c = (square (unitPoint τ * round c.1), -1) := by
  rw [spinBoundary]
  split_ifs with h
  · have h1 : ‖c.1‖ = 1 := h.2.resolve_right (by rw [hc]; norm_num)
    have hd : discHeight (cubeHeight c) = 1 := by
      rw [cubeHeight, hc, (discHeight_pieces _).1 (by norm_num)]
      norm_num
    have hq : backDisc c = round c.1 := by rw [backDisc, hd, one_smul]
    have hr : ‖round c.1‖ = 1 := (norm_round _).trans h1
    rw [hq, spinDisc_of_norm_eq_one τ hr, backPoint, norm_unitPoint_mul, hr,
      max_eq_right (by norm_num), inv_one, one_smul, (heightOfRadius_pieces _).1 (by norm_num)]
    exact Prod.ext rfl (by norm_num)
  · rfl

theorem norm_spinBoundary (τ : ℝ) {c : (ℝ × ℝ) × ℝ} (hc : ‖c‖ = 1) :
    ‖spinBoundary τ c‖ = 1 := by
  by_cases h : c ∈ cubeBack
  · rw [spinBoundary, if_pos h]
    exact (backPoint_mem (spinDisc_mem τ (norm_backDisc_le h))).1
  · obtain ⟨-, h1⟩ := bottom_of_notMem_cubeBack hc h
    rw [spinBoundary, if_neg h, Prod.norm_def, norm_square, norm_unitPoint_mul, norm_round,
      norm_neg, norm_one, max_eq_right h1.le]

theorem spinBoundary_mem_cubeBack_iff (τ : ℝ) {c : (ℝ × ℝ) × ℝ} (hc : ‖c‖ = 1) :
    spinBoundary τ c ∈ cubeBack ↔ c ∈ cubeBack := by
  refine ⟨fun h => by_contra fun h' => ?_, fun h => ?_⟩
  · obtain ⟨-, h1⟩ := bottom_of_notMem_cubeBack hc h'
    rw [spinBoundary, if_neg h'] at h
    rcases h.2 with e | e
    · rw [norm_square, norm_unitPoint_mul, norm_round] at e
      exact h1.ne e
    · norm_num at e
  · rw [spinBoundary, if_pos h]
    exact backPoint_mem (spinDisc_mem τ (norm_backDisc_le h))

theorem spinBoundary_spinBoundary (s t : ℝ) {c : (ℝ × ℝ) × ℝ} (hc : ‖c‖ = 1) :
    spinBoundary s (spinBoundary t c) = spinBoundary (s + t) c := by
  by_cases h : c ∈ cubeBack
  · have h' := (spinBoundary_mem_cubeBack_iff t hc).2 h
    rw [spinBoundary, if_pos h', spinBoundary, if_pos h, spinBoundary, if_pos h,
      backDisc_backPoint (spinDisc_mem t (norm_backDisc_le h)),
      spinDisc_spinDisc s t (norm_backDisc_le h)]
  · have h' := mt (spinBoundary_mem_cubeBack_iff t hc).1 h
    rw [spinBoundary, if_neg h', spinBoundary, if_neg h, spinBoundary, if_neg h]
    simp only [round_square, ← mul_assoc, ← unitPoint_add]

theorem spinBoundary_int (n : ℤ) {c : (ℝ × ℝ) × ℝ} (hc : ‖c‖ = 1) :
    spinBoundary n c = c := by
  by_cases h : c ∈ cubeBack
  · rw [spinBoundary, if_pos h, spinDisc_int, backPoint_backDisc h]
  · obtain ⟨h1, -⟩ := bottom_of_notMem_cubeBack hc h
    rw [spinBoundary, if_neg h, show unitPoint (n : ℝ) = 1 by
      simpa [unitPoint_zero] using unitPoint_add_int 0 n, one_mul, square_round, ← h1]

theorem continuousOn_spinBoundary :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) × ℝ => spinBoundary p.1 p.2) (univ ×ˢ sphere 0 1) := by
  have hA : ContinuousOn (fun p : ℝ × (ℝ × ℝ) × ℝ => spinBoundary p.1 p.2)
      ((univ ×ˢ sphere 0 1) ∩ {p | p.2 ∈ cubeBack}) := by
    refine ((continuous_backPoint.comp_continuousOn (continuousOn_spinDisc.comp
      (continuous_fst.prodMk (continuous_backDisc.comp continuous_snd)).continuousOn
      fun p hp => ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_backDisc_le hp.2)⟩))).congr
        fun p hp => ?_
    simp only [spinBoundary, if_pos (show p.2 ∈ cubeBack from hp.2), Function.comp_apply]
  have hu : Continuous fun p : ℝ × (ℝ × ℝ) × ℝ => unitPoint p.1 :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      ((AddCircle.continuous_mk' 1).comp continuous_fst))
  have hB : ContinuousOn (fun p : ℝ × (ℝ × ℝ) × ℝ => spinBoundary p.1 p.2)
      ((univ ×ˢ sphere 0 1) ∩ {p | p.2.2 = -1}) := by
    refine (((continuous_square.comp (hu.mul (continuous_round.comp
      (continuous_fst.comp continuous_snd)))).prodMk continuous_const).continuousOn).congr
        fun p hp => spinBoundary_of_bottom p.1 hp.2
  have hs : IsClosed ((univ : Set ℝ) ×ˢ sphere (0 : (ℝ × ℝ) × ℝ) 1) :=
    isClosed_univ.prod isClosed_sphere
  refine ((hA.union_of_isClosed hB (hs.inter (isClosed_cubeBack.preimage continuous_snd))
    (hs.inter (isClosed_eq continuous_snd.snd continuous_const))).mono fun p hp => ?_)
  by_cases h : p.2 ∈ cubeBack
  · exact Or.inl ⟨hp, h⟩
  · exact Or.inr ⟨hp, (bottom_of_notMem_cubeBack (mem_sphere_zero_iff_norm.1 hp.2) h).1⟩

/-- The turn of the cube, radially from its boundary. -/
def spinCube (τ : ℝ) (c : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  cone (fun v => ‖v‖) (spinBoundary τ) c

theorem mapsTo_spinBoundary (τ : ℝ) :
    MapsTo (spinBoundary τ) {c | ‖c‖ = 1} (sphere 0 1) :=
  fun _ hc => mem_sphere_zero_iff_norm.2 (norm_spinBoundary τ hc)

theorem norm_spinCube (τ : ℝ) (c : (ℝ × ℝ) × ℝ) : ‖spinCube τ c‖ = ‖c‖ :=
  norm_cone .norm (mapsTo_spinBoundary τ) c

theorem spinCube_spinCube (s t : ℝ) (c : (ℝ × ℝ) × ℝ) :
    spinCube s (spinCube t c) = spinCube (s + t) c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [spinCube, cone]
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  have hu : ‖‖c‖⁻¹ • c‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  rw [spinCube, cone, norm_spinCube, spinCube, cone, inv_smul_smul₀ hn, spinCube, cone,
    spinBoundary_spinBoundary s t hu]

theorem spinCube_int (n : ℤ) (c : (ℝ × ℝ) × ℝ) : spinCube n c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [spinCube, cone]
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  rw [spinCube, cone, spinBoundary_int n (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]),
    smul_inv_smul₀ hn]

theorem spinCube_mem_cubeBack_iff (τ : ℝ) {c : (ℝ × ℝ) × ℝ} :
    spinCube τ c ∈ cubeBack ↔ c ∈ cubeBack := by
  by_cases hc : ‖c‖ = 1
  · rw [spinCube, cone_of_eq_one (fun v : (ℝ × ℝ) × ℝ => ‖v‖) _ hc,
      spinBoundary_mem_cubeBack_iff τ hc]
  · exact iff_of_false (fun h => hc (norm_spinCube τ c ▸ h.1)) fun h => hc h.1

theorem continuous_spinCube : Continuous fun p : ℝ × (ℝ × ℝ) × ℝ => spinCube p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ, c⟩
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : spinCube τ 0 = 0 := norm_eq_zero.1 (by rw [norm_spinCube, norm_zero])
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_spinCube]
    simpa using (continuous_snd.norm).tendsto ((τ, 0) : ℝ × (ℝ × ℝ) × ℝ)
  · refine ContinuousOn.continuousAt (s := {p | p.2 ≠ 0}) ?_
      ((isOpen_ne.preimage continuous_snd).mem_nhds hc)
    have hd : ContinuousOn (fun p : ℝ × (ℝ × ℝ) × ℝ => ‖p.2‖⁻¹ • p.2) {p | p.2 ≠ 0} :=
      (continuous_snd.norm.continuousOn.inv₀ fun p hp => norm_ne_zero_iff.2 hp).smul
        continuous_snd.continuousOn
    refine continuous_snd.norm.continuousOn.smul
      (continuousOn_spinBoundary.comp (continuous_fst.continuousOn.prodMk hd) fun p hp => ?_)
    exact ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)])⟩

/-- How far round the slice at `x` is turned. -/
def slabRamp (x : ℝ) : ℝ := max 0 (min 1 (1 / 2 - x))

/-- The handle's block off the lower hole. -/
def offHole : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  {P | P ∈ thickBlock ∧ (|P.1.1| < 1 → P.1.2.2 ≤ -3 / 2 ∨ -1 ≤ P.1.2.2)}

open Classical in
/-- The twist by `n` turns. -/
def twist (n : ℤ) (P : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  if |P.1.1| ≤ 1 / 2 ∧ -5 / 4 ≤ P.1.2.2 then
    blockOf P.1.1 (spinCube (n * slabRamp P.1.1) (cubeOf P))
  else P

theorem mem_upperSlab_of_offHole {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ offHole) (hx : |P.1.1| ≤ 1 / 2)
    (hz : -5 / 4 ≤ P.1.2.2) : P ∈ upperSlab :=
  ⟨hP.1, by linarith, (hP.2 (by linarith)).resolve_left fun h => by linarith⟩

theorem upperSlab_subset_offHole : upperSlab ⊆ offHole := fun _ hP => ⟨hP.1, fun _ => Or.inr hP.2.2⟩

theorem twist_of_upperSlab (n : ℤ) {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ upperSlab) :
    twist n P = blockOf P.1.1 (spinCube (n * slabRamp P.1.1) (cubeOf P)) := by
  rw [twist]
  split_ifs with h
  · rfl
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℝ) * slabRamp P.1.1 = m := by
    have hx : 1 / 2 < |P.1.1| := lt_of_not_ge fun hle => h ⟨hle, by linarith [hP.2.2]⟩
    rcases lt_abs.1 hx with hx | hx
    · exact ⟨0, by rw [slabRamp, max_eq_left (min_le_of_right_le (by linarith))]; simp⟩
    · exact ⟨n, by rw [slabRamp, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]⟩
  rw [hm, spinCube_int, blockOf_cubeOf hP]

theorem twist_of_le (n : ℤ) {P : (ℝ × ℝ × ℝ) × ℝ} (hP : 1 / 2 < |P.1.1| ∨ P.1.2.2 < -5 / 4) :
    twist n P = P :=
  if_neg fun h => hP.elim (fun h' => not_lt.2 h.1 h') fun h' => not_lt.2 h.2 h'

theorem mapsTo_twist (n : ℤ) : MapsTo (twist n) offHole offHole := by
  intro P hP
  by_cases h : |P.1.1| ≤ 1 / 2 ∧ -5 / 4 ≤ P.1.2.2
  · have hu := mem_upperSlab_of_offHole hP h.1 h.2
    rw [twist_of_upperSlab n hu]
    exact upperSlab_subset_offHole
      (blockOf_mem hu.2.1 ((norm_spinCube _ _).trans_le (norm_cubeOf_le hu)))
  · rwa [twist, if_neg h]

theorem twist_twist (m n : ℤ) {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ offHole) :
    twist m (twist n P) = twist (m + n) P := by
  by_cases h : |P.1.1| ≤ 1 / 2 ∧ -5 / 4 ≤ P.1.2.2
  · have hu := mem_upperSlab_of_offHole hP h.1 h.2
    have hc := (norm_spinCube (n * slabRamp P.1.1) _).trans_le (norm_cubeOf_le hu)
    rw [twist_of_upperSlab n hu, twist_of_upperSlab m (blockOf_mem hu.2.1 hc),
      cubeOf_blockOf _ hc, twist_of_upperSlab (m + n) hu]
    show blockOf P.1.1 (spinCube (m * slabRamp P.1.1) _) = _
    rw [spinCube_spinCube, Int.cast_add, add_mul]
  · rw [twist, twist, twist, if_neg h, if_neg h, if_neg h]

theorem twist_zero {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ offHole) : twist 0 P = P := by
  by_cases h : |P.1.1| ≤ 1 / 2 ∧ -5 / 4 ≤ P.1.2.2
  · have hu := mem_upperSlab_of_offHole hP h.1 h.2
    rw [twist_of_upperSlab 0 hu, show ((0 : ℤ) : ℝ) * slabRamp P.1.1 = ((0 : ℤ) : ℝ) by simp,
      spinCube_int, blockOf_cubeOf hu]
  · rw [twist, if_neg h]

/-- The twist is a bijection of the block off the hole. -/
theorem bijOn_twist (n : ℤ) : BijOn (twist n) offHole offHole :=
  ⟨mapsTo_twist n, fun P hP Q hQ h => by
    rw [← twist_zero hP, show (0 : ℤ) = -n + n by ring, ← twist_twist _ _ hP, h,
      twist_twist _ _ hQ, neg_add_cancel, twist_zero hQ],
    fun P hP => ⟨twist (-n) P, mapsTo_twist _ hP, by
      rw [twist_twist _ _ hP, add_neg_cancel, twist_zero hP]⟩⟩

theorem isClosed_thickBlock : IsClosed thickBlock :=
  (isGauge_blockGauge.isClosed_le 1).prod isClosed_Icc

theorem continuousOn_twist (n : ℤ) : ContinuousOn (twist n) offHole := by
  have hx : Continuous fun P : (ℝ × ℝ × ℝ) × ℝ => |P.1.1| := by fun_prop
  have hz : Continuous fun P : (ℝ × ℝ × ℝ) × ℝ => P.1.2.2 := by fun_prop
  let A := {P : (ℝ × ℝ × ℝ) × ℝ | P ∈ thickBlock ∧ |P.1.1| ≤ 3 / 4 ∧ -1 ≤ P.1.2.2}
  let B := {P : (ℝ × ℝ × ℝ) × ℝ | 3 / 4 ≤ |P.1.1| ∨ P.1.2.2 ≤ -3 / 2}
  have hcA : IsClosed A := isClosed_thickBlock.inter
    ((isClosed_le hx continuous_const).inter (isClosed_le continuous_const hz))
  have hcB : IsClosed B :=
    (isClosed_le continuous_const hx).union (isClosed_le hz continuous_const)
  have hr : Continuous fun P : (ℝ × ℝ × ℝ) × ℝ => (n : ℝ) * slabRamp P.1.1 := by
    unfold slabRamp
    fun_prop
  have hA : ContinuousOn (twist n) A := by
    refine (continuous_blockOf.comp (continuous_fst.fst.prodMk
      (continuous_spinCube.comp (hr.prodMk continuous_cubeOf)))).continuousOn.congr fun P hP => ?_
    exact twist_of_upperSlab n ⟨hP.1, by linarith [hP.2.1], hP.2.2⟩
  have hB : ContinuousOn (twist n) B := continuousOn_id.congr fun P hP => twist_of_le n
    (hP.imp (fun h => by linarith) fun h => by linarith)
  refine (hA.union_of_isClosed hB hcA hcB).mono fun P hP => ?_
  rcases le_total (3 / 4) |P.1.1| with h | h
  · exact Or.inr (Or.inl h)
  · rcases hP.2 (by linarith) with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl ⟨hP.1, h, h'⟩

/-- The twist keeps the back of the handle. -/
theorem norm_toHandle_twist_snd_eq_one_iff (n : ℤ) {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ offHole) :
    ‖(toHandle (twist n P)).2‖ = 1 ↔ ‖(toHandle P).2‖ = 1 := by
  by_cases h : |P.1.1| ≤ 1 / 2 ∧ -5 / 4 ≤ P.1.2.2
  · have hu := mem_upperSlab_of_offHole hP h.1 h.2
    have hc := (norm_spinCube (n * slabRamp P.1.1) _).trans_le (norm_cubeOf_le hu)
    rw [twist_of_upperSlab n hu, norm_toHandle_snd_eq_one_iff (blockOf_mem hu.2.1 hc),
      norm_toHandle_snd_eq_one_iff hu, cubeOf_blockOf _ hc, spinCube_mem_cubeBack_iff]
  · rw [twist, if_neg h]

/-- On the hole's upper face the twist turns rigidly. -/
theorem twist_face (n : ℤ) {x y u : ℝ} (hx : |x| < 1) (hy : |y| ≤ 1) (hu : |u| ≤ 1) :
    twist n ((x, y, -1), u) =
      ((x, (square (unitPoint (n * slabRamp x) * round (y, u))).1, -1),
        (square (unitPoint (n * slabRamp x) * round (y, u))).2) := by
  have hg : blockGauge (x, y, -1) ≤ 1 := min_le_of_right_le (gaugeA_swap_le_one_iff.2
    ⟨hx.le, le_rfl, by norm_num; linarith, by norm_num⟩)
  have hP : ((x, y, (-1 : ℝ)), u) ∈ upperSlab := ⟨⟨hg, abs_le.1 hu⟩, hx, le_rfl⟩
  rw [twist_of_upperSlab n hP]
  have hs : squeeze (-1) = 1 := by norm_num [squeeze]
  have hw : sliceWidth (-1) = 1 := by norm_num [sliceWidth]
  have hcube : cubeOf ((x, y, -1), u) = ((y, u), -1) := by
    simp only [cubeOf, hs, hw, squash]
    norm_num
  have hn : ‖((y, u), (-1 : ℝ))‖ = 1 := by
    rw [Prod.norm_def, Prod.norm_def, norm_neg, norm_one]
    exact max_eq_right (max_le hy hu)
  rw [hcube, spinCube, cone_of_eq_one (fun v : (ℝ × ℝ) × ℝ => ‖v‖) _ hn,
    spinBoundary_of_bottom _ rfl]
  have hh : cubeHeight (square (unitPoint (n * slabRamp x) * round (y, u)), (-1 : ℝ)) = -1 := by
    norm_num [cubeHeight]
  simp only [blockOf, hh, hs, hw, unsquash]
  norm_num

/-- The twist fixes the attaching region. -/
theorem twist_edge (n : ℤ) {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (u : ℝ) : twist n (move t p, u) = (move t p, u) := by
  refine twist_of_le n ?_
  have key : 1 ≤ |(move t p).1| ∨ (move t p).2.2 ≤ -3 / 2 := by
    rcases hp with hp | hp
    · rcases outerA_cases hp.1 with h | h
      · left
        rcases le_or_gt 1 |(move t p).1| with h' | h'
        · exact h'
        · exact absurd ((abs_bend_le_one_iff (slope_pos ht)).1 h'.le) (not_le.2 (lt_of_le_of_ne h
            fun e => h'.ne (by rw [show (move t p).1 = bend _ p.1 from rfl, bend_of_abs_le _ e.ge,
              ← e])))
      · right
        simp only [move_z_of_stripA t hp.1.1, h, SaddleBlock.slope]
        linarith [ht.1]
    · left
      have h1 : |(swap p).2.1| = 1 := hp.2
      have h2 : |p.1| = 1 := h1
      show 1 ≤ |bend (slope t) p.1|
      rw [bend_of_abs_le _ h2.le, h2]
  rcases key with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end

end StageHandle

end DiscEmbedding
