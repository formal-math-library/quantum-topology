/-
The closures of the two diagrams on two strands, inside and outside the box.
-/
import Canon.Lemmas.Export.Skein.BoxClosure.Closures

/-!
# The two closures inside and outside the box

The closure of two strands and the closure of a cup under a cap coincide outside the compact box.
Inside the box they are drawings of the two diagrams, continued by vertical half-lines.

## Main results

* `Export.BoxClosure.diff_cube_eq`: the two closures coincide outside the compact box.
* `Export.BoxClosure.strands_inter_range`: the strands in the box.
* `Export.BoxClosure.turn_inter_range`: the cup and the cap in the box.
-/

noncomputable section

open Complex Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Export.BoxClosure

/-- The two closures have the same lines outside the compact box. -/
theorem diff_cube_eq {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) {A : Set ℝ} (hA : ∀ t ∈ A, |t| ≤ 1)
    (hA' : ∀ t ∈ A, ∀ t', |t'| = |t| → t' ∈ A) :
    {q | ∃ i s, ∃ t ∈ A, strands ε i (s, t) = q} \ box '' {p | ∀ i, |p i| ≤ 1} =
      {q | ∃ i s, ∃ t ∈ A, turn ε i (s, t) = q} \ box '' {p | ∀ i, |p i| ≤ 1} := by
  ext q
  constructor
  · rintro ⟨⟨i, s, t, ht, rfl⟩, hq⟩
    have ht1 := abs_le.1 (hA t ht)
    have hre : |(strandLog ε i (s, t)).re| ≤ 2 := by
      rw [re_strandLog, abs_le]
      fin_cases i <;> simp [side] <;> constructor <;> nlinarith
    have hw : (exp (strandLog ε i (s, t))).re < 0 := by
      rwa [strands, plane_exp_mem_cube_iff hre, not_le] at hq
    obtain ⟨s', t', ht', h⟩ := (exists_strandLog_iff hε hε1 (hA t ht) hw).1 ⟨i, s, t, rfl, rfl⟩
    exact ⟨⟨0, s', t', hA' t ht t' ht', congrArg plane h⟩, hq⟩
  · rintro ⟨⟨i, s, t, ht, rfl⟩, hq⟩
    have ht1 := abs_le.1 (hA t ht)
    have hre : |(turnLog ε (s, t)).re| ≤ 2 := by
      have h1 : (turnLog ε (s, t)).re = (stadium (13 / 10 - ε * t) (unit s)).re := by
        simp [turnLog]
      rw [h1]
      exact (abs_re_stadium_le (by nlinarith) _).trans (by nlinarith)
    have hw : (exp (turnLog ε (s, t))).re < 0 := by
      rwa [turn, plane_exp_mem_cube_iff hre, not_le] at hq
    obtain ⟨i', s', t', ht', h⟩ := (exists_strandLog_iff hε hε1 (hA t ht) hw).2 ⟨s, t, rfl, rfl⟩
    exact ⟨⟨i', s', t', hA' t ht t' ht', congrArg plane h⟩, hq⟩

/-- The two points on each row. -/
def ends (i : Fin 2) : ℝ :=
  side i / 2

/-- In the box the centre lines of the strands are the vertical lines through the ends. -/
theorem strands_inter_range (ε : ℝ) :
    {q | ∃ i s, strands ε i (s, 0) = q} ∩ range box =
      (fun w : ℝ × ℝ => box !₂[w.1, w.2, 0]) '' {w | ∃ i, w.1 = ends i} := by
  ext q
  constructor
  · rintro ⟨⟨i, s, rfl⟩, hq⟩
    have h := mem_slitPlane_iff_arg.1 (plane_mem_range_iff.1 hq)
    set w := exp (strandLog ε i (s, 0)) with hw
    have hlt : |(log w).im| < Real.pi := by
      rw [log_im, abs_lt]
      exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) h.1⟩
    refine ⟨((log w).re / 2, Real.tan ((log w).im / 2)), ⟨i, ?_⟩, ?_⟩
    · show (log w).re / 2 = side i / 2
      rw [log_re, hw, norm_exp, Real.log_exp, re_strandLog, mul_zero, sub_zero]
    · show box !₂[(log w).re / 2, Real.tan ((log w).im / 2), 0] = _
      rw [box_plane, boxLog_eq hlt, exp_log h.2]
      rfl
  · rintro ⟨⟨x, y⟩, ⟨i, hx : x = side i / 2⟩, rfl⟩
    refine ⟨⟨i, Real.arctan y / Real.pi, ?_⟩, mem_range_self _⟩
    show _ = box !₂[x, y, 0]
    rw [box_plane, strands]
    congr 2
    apply Complex.ext
    · rw [re_strandLog, boxLog, hx]
      ring
    · rw [im_strandLog, boxLog, mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero]

/-- The point of the upper half of the unit circle with real part `c`. -/
def upper (c : ℝ) : ℂ :=
  ⟨c, Real.sqrt (1 - c ^ 2)⟩

theorem norm_upper {c : ℝ} (hc : |c| ≤ 1) : ‖upper c‖ = 1 := by
  have h : 0 ≤ 1 - c ^ 2 := by nlinarith [abs_le.1 hc]
  have h1 : ‖upper c‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, normSq_apply, upper, Real.mul_self_sqrt h]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- The upper half of the stadium. -/
def cupLog (c : ℝ) : ℂ :=
  stadium (13 / 10) (upper c)

theorem im_cupLog_le {c : ℝ} (hc : |c| ≤ 1) : (cupLog c).im ≤ 13 / 5 :=
  (le_abs_self _).trans ((abs_im_le_norm _).trans
    ((norm_stadium_le (by norm_num) (norm_upper hc)).trans (by norm_num)))

theorem im_cupLog_nonneg (c : ℝ) : 0 ≤ (cupLog c).im := by
  rw [cupLog, im_stadium]
  exact mul_nonneg (div_nonneg (by norm_num) (shape_pos _).le) (Real.sqrt_nonneg _)

theorem im_cupLog_pos {c : ℝ} (hc : |c| < 1) : 0 < (cupLog c).im := by
  have h : 0 < 1 - c ^ 2 := by nlinarith [abs_lt.1 hc]
  rw [cupLog, im_stadium]
  exact mul_pos (div_pos (by norm_num) (shape_pos _)) (Real.sqrt_pos.2 h)

/-- The real part of the direction in which the sides of the stadium enter the square. -/
def corner : ℝ :=
  13 / 10 / Real.sqrt ((13 / 10) ^ 2 + (Real.pi / 2) ^ 2)

theorem corner_pos : 0 < corner :=
  div_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))

theorem corner_sq : corner ^ 2 * ((13 / 10) ^ 2 + (Real.pi / 2) ^ 2) = (13 / 10) ^ 2 := by
  have h : 0 < (13 / 10 : ℝ) ^ 2 + (Real.pi / 2) ^ 2 := by positivity
  rw [corner, div_pow, Real.sq_sqrt h.le, div_mul_cancel₀ _ h.ne']

theorem corner_ge : 3 / 5 ≤ corner := by
  refine le_of_sq_le_sq ?_ corner_pos.le
  have h := corner_sq
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  nlinarith [sq_nonneg corner]

theorem corner_lt : corner < 1 := by
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  have h := corner_sq
  have h1 := Real.pi_gt_three
  nlinarith [sq_nonneg corner]

/-- The upper half of the stadium is below `π / 2` on its sides alone. -/
theorem im_cupLog_le_iff {c : ℝ} (hc : |c| ≤ 1) : (cupLog c).im ≤ Real.pi / 2 ↔ corner ≤ |c| := by
  have hcs := corner_sq
  have hs : 0 ≤ 1 - c ^ 2 := by nlinarith [abs_le.1 hc]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have him : |(cupLog c).im| ≤ Real.pi / 2 := by rwa [abs_of_nonneg (im_cupLog_nonneg c)]
    have hre := re_stadium_eq (r := 13 / 10) (by norm_num) (norm_upper hc) him
    have hsp := shape_pos c
    rw [re_stadium, abs_mul, abs_of_nonneg (div_nonneg (by norm_num) (shape_pos _).le),
      div_mul_eq_mul_div, div_eq_iff (shape_pos _).ne'] at hre
    have hc1 : |c| = shape c := mul_left_cancel₀ (by norm_num) hre
    rw [cupLog, im_stadium, div_mul_eq_mul_div, div_le_iff₀ (shape_pos _)] at h
    change 13 / 10 * Real.sqrt (1 - c ^ 2) ≤ Real.pi / 2 * shape c at h
    have h1 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt hs, mul_pow, ← hc1, sq_abs] at h1
    refine le_of_sq_le_sq ?_ (abs_nonneg c)
    rw [sq_abs]
    have h2 : 0 < (13 / 10 : ℝ) ^ 2 + (Real.pi / 2) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    rw [hcs]
    linarith
  · intro h
    have h35 : 3 / 5 ≤ |(upper c).re| := corner_ge.trans h
    have hc0 : 0 < |c| := corner_pos.trans_le h
    rw [cupLog, im_stadium, shape_of_le h35, div_mul_eq_mul_div]
    change 13 / 10 * Real.sqrt (1 - c ^ 2) / |c| ≤ Real.pi / 2
    rw [div_le_iff₀ hc0]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hs, mul_pow, sq_abs]
    have h1 : corner ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs c]
      exact pow_le_pow_left₀ corner_pos.le h 2
    nlinarith [sq_nonneg Real.pi]

/-- The sides of the stadium enter the square at height `π / 2`. -/
theorem cupLog_corner {c : ℝ} (hc : |c| = corner) :
    |(cupLog c).re| = 13 / 10 ∧ (cupLog c).im = Real.pi / 2 := by
  have hc1 : |c| ≤ 1 := hc.trans_le corner_lt.le
  have hs : 0 ≤ 1 - c ^ 2 := by nlinarith [abs_le.1 hc1]
  have h35 : 3 / 5 ≤ |(upper c).re| := corner_ge.trans hc.ge
  have hc0 : 0 < |c| := corner_pos.trans_le hc.ge
  have him : (cupLog c).im = Real.pi / 2 := by
    rw [cupLog, im_stadium, shape_of_le h35, div_mul_eq_mul_div]
    change 13 / 10 * Real.sqrt (1 - c ^ 2) / |c| = Real.pi / 2
    rw [div_eq_iff hc0.ne']
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have h1 := corner_sq
    rw [← hc, sq_abs] at h1
    rw [mul_pow, Real.sq_sqrt hs, mul_pow, sq_abs]
    linarith
  refine ⟨re_stadium_eq (by norm_num) (norm_upper hc1) ?_, him⟩
  change |(cupLog c).im| ≤ _
  rw [him, abs_of_pos (by positivity)]

/-- The cup, in the coordinates of the box. -/
def cup (c : ℝ) : ℝ × ℝ :=
  ((cupLog c).re / 2, Real.tan (((cupLog c).im - Real.pi) / 2))

theorem abs_lt_one_of_le_corner {c : ℝ} (hc : |c| ≤ corner) : |c| < 1 :=
  hc.trans_lt corner_lt

/-- The cup is on the band, in the lower half of the box. -/
theorem box_cup {c : ℝ} (hc : |c| < 1) :
    box !₂[(cup c).1, (cup c).2, 0] = plane (-exp (cupLog c)) := by
  have h1 := im_cupLog_pos hc
  have h2 := im_cupLog_le hc.le
  have h3 := Real.pi_gt_three
  have h4 := boxLog_eq (z := cupLog c - Real.pi * I) (by
    rw [abs_lt]
    constructor <;> simp <;> linarith)
  rw [box_plane, ← exp_sub_pi_mul_I, ← h4]
  simp [cup]

/-- The cup is below the middle of the box, and in the open square except for its ends. -/
theorem cup_mem {c : ℝ} (hc : |c| ≤ corner) :
    |(cup c).1| < 1 ∧ -1 ≤ (cup c).2 ∧ (cup c).2 < 0 ∧ (|c| < corner → -1 < (cup c).2) := by
  have hc1 := abs_lt_one_of_le_corner hc
  have h1 := im_cupLog_pos hc1
  have h2 := im_cupLog_le hc1.le
  have h3 := Real.pi_gt_three
  have hmem : ((cupLog c).im - Real.pi) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have h4 : -(Real.pi / 4) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by constructor <;> linarith
  have h5 : Real.tan (-(Real.pi / 4)) = -1 := by rw [Real.tan_neg, Real.tan_pi_div_four]
  have key : |c| < corner → -1 < (cup c).2 := fun h => by
    have h6 : ¬ (cupLog c).im ≤ Real.pi / 2 := fun h7 =>
      not_le.2 h ((im_cupLog_le_iff hc1.le).1 h7)
    rw [← h5]
    exact Real.strictMonoOn_tan h4 hmem (by linarith)
  refine ⟨?_, ?_, Real.tan_neg_of_neg_of_pi_div_two_lt (by linarith) hmem.1, key⟩
  · have h6 := abs_re_stadium_le (r := 13 / 10) (by norm_num) (upper c)
    show |(stadium (13 / 10) (upper c)).re / 2| < 1
    rw [abs_div, abs_two]
    linarith
  · rcases hc.lt_or_eq with h | h
    · exact (key h).le
    · rw [← h5]
      exact Real.strictMonoOn_tan.monotoneOn h4 hmem (by linarith [(cupLog_corner h).2])

theorem re_cupLog (c : ℝ) : (cupLog c).re = 13 / 10 / shape c * c :=
  re_stadium _ _

/-- The ends of the cup. -/
theorem cup_corner : cup corner = (13 / 20, -1) ∧ cup (-corner) = (-(13 / 20), -1) := by
  have htan : Real.tan ((Real.pi / 2 - Real.pi) / 2) = -1 := by
    rw [show (Real.pi / 2 - Real.pi) / 2 = -(Real.pi / 4) by ring, Real.tan_neg,
      Real.tan_pi_div_four]
  have h0 : 0 ≤ (cupLog corner).re := by
    rw [re_cupLog]
    exact mul_nonneg (div_nonneg (by norm_num) (shape_pos _).le) corner_pos.le
  have h1 : (cupLog (-corner)).re ≤ 0 := by
    rw [re_cupLog]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) (shape_pos _).le)
      (neg_nonpos.2 corner_pos.le)
  obtain ⟨h2, h3⟩ := cupLog_corner (abs_of_pos corner_pos)
  obtain ⟨h4, h5⟩ := cupLog_corner ((abs_neg corner).trans (abs_of_pos corner_pos))
  rw [abs_of_nonneg h0] at h2
  rw [abs_of_nonpos h1] at h4
  constructor
  · rw [cup, h2, h3, htan]
    norm_num
  · rw [cup, h5, htan, ← neg_neg (cupLog (-corner)).re, h4]
    norm_num

theorem continuousOn_cup : ContinuousOn cup {c | |c| ≤ corner} := by
  have h : Continuous cupLog := by
    have h1 : Continuous upper := by
      have h2 : upper = fun c : ℝ => (c : ℂ) + (Real.sqrt (1 - c ^ 2) : ℂ) * I :=
        funext fun c => mk_eq_add_mul_I _ _
      rw [h2]
      fun_prop
    exact (continuous_ofReal.comp (continuous_const.div
      (contDiff_shape.continuous.comp (continuous_re.comp h1)) fun c => (shape_pos _).ne')).mul h1
  refine ((continuous_re.comp h).div_const 2).continuousOn.prodMk fun c hc => ?_
  have hc1 := abs_lt_one_of_le_corner hc
  have h1 := im_cupLog_pos hc1
  have h2 := im_cupLog_le hc1.le
  have h3 := Real.pi_gt_three
  have h4 : Real.cos (((cupLog c).im - Real.pi) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  exact (ContinuousAt.comp (f := fun c => ((cupLog c).im - Real.pi) / 2)
    (Real.continuousAt_tan.2 h4)
    (((continuous_im.comp h).sub continuous_const).div_const 2).continuousAt).continuousWithinAt

theorem injOn_cup : InjOn cup {c | |c| ≤ corner} := fun c hc c' hc' h => by
  have hc1 := abs_lt_one_of_le_corner hc
  have hc1' := abs_lt_one_of_le_corner hc'
  have h1 : -exp (cupLog c) = -exp (cupLog c') := plane_injective (by
    rw [← box_cup hc1, ← box_cup hc1', h])
  have h2 := im_cupLog_pos hc1
  have h3 := im_cupLog_le hc1.le
  have h2' := im_cupLog_pos hc1'
  have h3' := im_cupLog_le hc1'.le
  have h4 := Real.pi_gt_three
  have h5 := exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith) (by linarith)
    (neg_injective h1)
  exact congrArg re (stadium_injective (by norm_num) (by norm_num) (norm_upper hc1.le)
    (norm_upper hc1'.le) h5).2

theorem stadium_conj (r : ℝ) (e : ℂ) : stadium r (conj e) = conj (stadium r e) := by
  rw [stadium, stadium, map_mul, conj_ofReal, conj_re]

/-- A point reflected in the horizontal axis of the box. -/
theorem box_neg (x y : ℝ) : box !₂[x, -y, 0] = plane (conj (exp (boxLog x y))) := by
  rw [box_plane, ← exp_conj]
  congr 2
  rw [boxLog, boxLog, Real.arctan_neg, mul_neg]
  rfl

theorem turn_zero (ε : ℝ) (i : Fin 1) (s : ℝ) :
    turn ε i (s, 0) = plane (-exp (stadium (13 / 10) (unit s))) := by
  rw [turn, turnLog, exp_add, exp_pi_mul_I, mul_neg_one, mul_zero, sub_zero]

/-- The cup and the lower half-lines. -/
def lowerHalf : Set (ℝ × ℝ) :=
  {w | ∃ c, |c| ≤ corner ∧ cup c = w} ∪ {w | w.2 ≤ -1 ∧ ∃ i, w.1 = ends i}

/-- The lower half of the stadium's exponential is drawn by the cup and the lower half-lines. -/
theorem mem_lowerHalf_iff {w : ℂ} :
    (∃ e : ℂ, ‖e‖ = 1 ∧ 0 < e.im ∧ -exp (stadium (13 / 10) e) = w) ↔
      ∃ v ∈ lowerHalf, exp (boxLog v.1 v.2) = w := by
  constructor
  · rintro ⟨e, he, him, rfl⟩
    have hsq : e.re ^ 2 + e.im ^ 2 = 1 := by
      have := Complex.sq_norm e
      rw [he, normSq_apply] at this
      linarith
    have hc : |e.re| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    have hup : upper e.re = e := Complex.ext rfl (by
      show Real.sqrt (1 - e.re ^ 2) = e.im
      rw [← hsq, add_sub_cancel_left, Real.sqrt_sq him.le])
    refine ⟨cup e.re, ?_, plane_injective ?_⟩
    · rcases le_or_gt |e.re| corner with h | h
      · exact Or.inl ⟨_, h, rfl⟩
      · have h1 := (im_cupLog_le_iff hc.le).2 h.le
        have h2 := im_cupLog_pos hc
        have h3 := Real.pi_gt_three
        refine Or.inr ⟨?_, ?_⟩
        · rw [show (-1 : ℝ) = Real.tan (-(Real.pi / 4)) by rw [Real.tan_neg, Real.tan_pi_div_four]]
          exact Real.strictMonoOn_tan.monotoneOn (by constructor <;> linarith)
            (by constructor <;> linarith) (by linarith)
        · have h4 := re_stadium_eq (r := 13 / 10) (by norm_num) (norm_upper hc.le)
            (show |(cupLog e.re).im| ≤ _ by rwa [abs_of_pos h2])
          rcases abs_choice (cupLog e.re).re with h5 | h5
          · refine ⟨1, ?_⟩
            show (cupLog e.re).re / 2 = 13 / 10 / 2
            rw [← h5]
            exact congrArg (· / 2) h4
          · refine ⟨0, ?_⟩
            show (cupLog e.re).re / 2 = -(13 / 10) / 2
            rw [← neg_neg (cupLog e.re).re, ← h5]
            exact congrArg (- · / 2) h4
    · rw [← box_plane, box_cup hc, cupLog, hup]
  · rintro ⟨v, ⟨c, hc, rfl⟩ | ⟨hy, i, hx⟩, rfl⟩
    · have hc1 := abs_lt_one_of_le_corner hc
      refine ⟨upper c, norm_upper hc1.le, Real.sqrt_pos.2 (by nlinarith [abs_lt.1 hc1]),
        plane_injective ?_⟩
      rw [← box_plane, box_cup hc1, cupLog]
    · set z := boxLog v.1 v.2 + Real.pi * I with hz
      have hre : |z.re| = 13 / 10 := by
        have h1 : z.re = side i := by
          rw [hz, hx]
          simp [boxLog, ends, mul_div_cancel₀]
        rw [h1]
        fin_cases i <;> simp [side] <;> norm_num
      have him : z.im = 2 * Real.arctan v.2 + Real.pi := by simp [hz, boxLog]
      have h2 := Real.neg_pi_div_two_lt_arctan v.2
      have h3 := Real.arctan_le_arctan_iff.2 hy
      rw [Real.arctan_neg, Real.arctan_one] at h3
      have him0 : 0 < z.im := by linarith
      have hz0 : z ≠ 0 := fun h0 => by simp [h0] at him0
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      refine ⟨z / ‖z‖, by rw [norm_div, norm_real, norm_norm, div_self hn.ne'], ?_, ?_⟩
      · rw [div_ofReal_im]
        exact div_pos him0 hn
      · rw [stadium_div_norm (by norm_num) hre (by rw [abs_of_pos him0]; linarith), hz, exp_add,
          exp_pi_mul_I]
        ring

/-- In the box the centre line of the second closure is the cup, its mirror image the cap, and the
vertical half-lines. -/
theorem turn_inter_range (ε : ℝ) :
    {q | ∃ i s, turn ε i (s, 0) = q} ∩ range box =
      (fun w : ℝ × ℝ => box !₂[w.1, w.2, 0]) '' (lowerHalf ∪ {w | (w.1, -w.2) ∈ lowerHalf}) := by
  ext q
  constructor
  · rintro ⟨⟨i, s, rfl⟩, hq⟩
    rw [turn_zero] at hq ⊢
    have hslit := plane_mem_range_iff.1 hq
    have h0 : (unit s).im ≠ 0 := fun h0 => by
      have h1 : (stadium (13 / 10) (unit s)).im = 0 := by rw [im_stadium, h0, mul_zero]
      rw [mem_slitPlane_iff, neg_re, neg_im, exp_re, exp_im, h1, Real.cos_zero, Real.sin_zero,
        mul_zero, mul_one, neg_zero, neg_pos] at hslit
      exact hslit.elim (fun h => absurd (Real.exp_pos _) h.asymm) fun h => h rfl
    rcases h0.lt_or_gt with h1 | h1
    · obtain ⟨v, hv, he⟩ := mem_lowerHalf_iff.1 ⟨conj (unit s), (norm_conj _).trans (norm_unit s),
        by rwa [conj_im, neg_pos], rfl⟩
      refine ⟨(v.1, -v.2), Or.inr (by simpa using hv), ?_⟩
      show box !₂[v.1, -v.2, 0] = _
      rw [box_neg, he, stadium_conj, exp_conj, ← map_neg, conj_conj]
    · obtain ⟨v, hv, he⟩ := mem_lowerHalf_iff.1 ⟨unit s, norm_unit s, h1, rfl⟩
      exact ⟨v, Or.inl hv, (box_plane _ _).trans (congrArg plane he)⟩
  · rintro ⟨v, hv | hv, rfl⟩
    · obtain ⟨e, he, -, h⟩ := mem_lowerHalf_iff.2 ⟨v, hv, rfl⟩
      obtain ⟨s, rfl⟩ := exists_unit_eq he
      refine ⟨⟨0, s, ?_⟩, mem_range_self _⟩
      rw [turn_zero, h]
      exact (box_plane _ _).symm
    · obtain ⟨e, he, -, h⟩ := mem_lowerHalf_iff.2 ⟨(v.1, -v.2), hv, rfl⟩
      obtain ⟨s, hs⟩ := exists_unit_eq (e := conj e) ((norm_conj _).trans he)
      refine ⟨⟨0, s, ?_⟩, mem_range_self _⟩
      have h1 := box_neg v.1 (-v.2)
      rw [neg_neg] at h1
      rw [turn_zero, hs, stadium_conj, exp_conj, ← map_neg, h]
      exact h1.symm

/-- The second closure does not pass the middle of the box. -/
theorem turn_ne_middle {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (ht : |t| ≤ 1) (i : Fin 1)
    (s x : ℝ) : turn ε i (s, t) ≠ box !₂[x, 0, 0] := fun h => by
  rw [box_plane] at h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (plane_injective h)
  have h1 : (stadium (13 / 10 - ε * t) (unit s)).im + Real.pi = n * (2 * Real.pi) := by
    have := congrArg im hn
    simpa [turnLog, boxLog] using this
  have h2 := abs_le.1 (abs_im_stadium_le hε hε1 ht s)
  have h3 := Real.pi_gt_three
  have h4 : (0 : ℝ) < n := by nlinarith
  have h5 : (n : ℝ) < 1 := by nlinarith
  have h6 : 0 < n := by exact_mod_cast h4
  have h7 : n < 1 := by exact_mod_cast h5
  omega

/-- The second closure is within the outer circle of its band. -/
theorem norm_of_turn_eq {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (ht : |t| ≤ 1) {i : Fin 1}
    {s : ℝ} {w : ℂ} (h : turn ε i (s, t) = plane w) : ‖w‖ ≤ Real.exp (13 / 10 + ε) := by
  rw [← plane_injective h, norm_exp, Real.exp_le_exp]
  rw [abs_le] at ht
  have h1 : (turnLog ε (s, t)).re = (stadium (13 / 10 - ε * t) (unit s)).re := by simp [turnLog]
  rw [h1]
  refine (le_abs_self _).trans ((abs_re_stadium_le (by nlinarith) _).trans ?_)
  nlinarith

end Export.BoxClosure
