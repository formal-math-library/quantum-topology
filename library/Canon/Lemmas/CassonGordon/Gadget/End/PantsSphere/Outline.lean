/-
The outline of the upper hexagon of the sphere, parametrised by the boundary of a square.
-/
import Canon.Lemmas.Knot.PretzelCover.Outer

/-!
# The outline of the upper hexagon of the sphere

The upper half of the sphere without the three discs is the set of points whose horizontal part is
at most `rim` in each direction: it is star shaped about the pole.  The boundary of the square
`‖Z‖ = 1` is sent onto the directions so that three of its stretches follow the three half
circles.

## Main definitions and results

* `CassonGordon.PantsSphere.gap`, `CassonGordon.PantsSphere.lowest`,
  `CassonGordon.PantsSphere.rim`.
* `CassonGordon.PantsSphere.forall_one_le_iff`: the upper hexagon is star shaped.
* `CassonGordon.PantsSphere.outline`, `CassonGordon.PantsSphere.outline_injOn`,
  `CassonGordon.PantsSphere.exists_outline_eq`.
-/

open Set Real Knot.PretzelCover
open scoped ComplexConjugate

noncomputable section

namespace CassonGordon.PantsSphere

/-! ### The upper hexagon -/

variable (σ : ℝ)

/-- The product of the distances, cut off at one, of a direction from the three centres. -/
def gap (e : Circle) : ℝ := ∏ i, discRadius σ i ((e : ℂ), 0)

/-- The least height of the upper hexagon over a direction. -/
def lowest (e : Circle) : ℝ := σ * √(1 - gap σ e ^ 2)

/-- The horizontal extent of the upper hexagon in a direction. -/
def rim (e : Circle) : ℝ := √(1 - lowest σ e ^ 2)

theorem equator_mem (e : Circle) : ((e : ℂ), (0 : ℝ)) ∈ sphereTwo :=
  show ‖(e : ℂ)‖ ^ 2 + (0 : ℝ) ^ 2 = 1 by simp [Circle.norm_coe]

theorem gap_nonneg (e : Circle) : 0 ≤ gap σ e :=
  Finset.prod_nonneg fun i _ => discRadius_nonneg σ i _

theorem gap_le_one (e : Circle) : gap σ e ≤ 1 :=
  Finset.prod_le_one (fun i _ => discRadius_nonneg σ i _) fun i _ => discRadius_le_one σ i _

theorem disc_ofReal (i : Fin 3) (u : ℝ) :
    disc σ i u = ((Circle.exp (bandAngle i + u) : ℂ), 0) := by simp [disc, discLongitude]

variable {σ}
variable (hσ : 0 < σ) (hσ1 : σ < 1)
include hσ hσ1

omit hσ1 in
theorem lowest_nonneg (e : Circle) : 0 ≤ lowest σ e := mul_nonneg hσ.le (sqrt_nonneg _)

theorem lowest_lt_one (e : Circle) : lowest σ e < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right hσ.le (sqrt_le_one.2 (by nlinarith [sq_nonneg (gap σ e)])))
    hσ1

theorem rim_pos (e : Circle) : 0 < rim σ e :=
  sqrt_pos.2 (by nlinarith [lowest_nonneg hσ e, lowest_lt_one hσ hσ1 e])

omit hσ hσ1 in
theorem rim_le_one (e : Circle) : rim σ e ≤ 1 := sqrt_le_one.2 (by nlinarith)

theorem rim_eq_one_iff (e : Circle) : rim σ e = 1 ↔ gap σ e = 1 := by
  have h0 := gap_nonneg σ e
  have h1 : 0 ≤ 1 - gap σ e ^ 2 := by nlinarith [gap_le_one σ e]
  rw [rim, sqrt_eq_one, sub_eq_self, sq_eq_zero_iff, lowest, mul_eq_zero, or_iff_right hσ.ne',
    sqrt_eq_zero h1, sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg h0 two_ne_zero]

theorem continuous_rim : Continuous (rim σ) := by
  have h : ∀ i, Continuous fun e : Circle => discRadius σ i ((e : ℂ), 0) := fun i =>
    (continuous_discRadius hσ hσ1 i).comp (f := fun e : Circle => (⟨_, equator_mem e⟩ : sphereTwo))
      (by fun_prop)
  have hg : Continuous (gap σ) := continuous_finsetProd _ fun i _ => h i
  unfold rim lowest
  fun_prop

/-- **The upper hexagon is star shaped about the pole.** -/
theorem forall_one_le_iff {q : ℂ × ℝ} (hq : q ∈ sphereTwo) {e : Circle}
    (he : q.1 = (‖q.1‖ : ℂ) * e) (h1 : q.1 ≠ 0) :
    (∀ i, 1 ≤ discRadius σ i q) ↔ ‖q.1‖ ≤ rim σ e := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h1
  have hsq : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
  have he0 : (e : ℂ) ≠ 0 := Circle.coe_ne_zero e
  let u : Fin 3 → ℝ := fun i => Complex.arg ((e : ℂ) * conj (bandDirection i : ℂ))
  have hqr : ∀ i, discRadius σ i q = min 1 √(u i ^ 2 + (q.2 / σ) ^ 2) := fun i => by
    rw [discRadius_eq_min h1, Complex.norm_eq_sqrt_sq_add_sq]
    simp only [discCoord, u]
    rw [show q.1 * conj (bandDirection i : ℂ) =
      (‖q.1‖ : ℂ) * ((e : ℂ) * conj (bandDirection i : ℂ)) by rw [← mul_assoc, ← he],
      Complex.arg_real_mul _ hn]
  have her : ∀ i, discRadius σ i ((e : ℂ), 0) = min 1 |u i| := fun i => by
    rw [discRadius_eq_min he0, Complex.norm_eq_sqrt_sq_add_sq]
    simp [discCoord, u, sqrt_sq_eq_abs]
  have hle : ∀ i, (1 ≤ discRadius σ i q ↔ 1 ≤ u i ^ 2 + (q.2 / σ) ^ 2) := fun i => by
    rw [hqr i, le_min_iff, one_le_sqrt]
    exact and_iff_right le_rfl
  simp only [hle]
  rw [rim, le_sqrt hn.le (by nlinarith [lowest_lt_one hσ hσ1 e, lowest_nonneg hσ e]),
    lowest, mul_pow, sq_sqrt (by nlinarith [gap_le_one σ e, gap_nonneg σ e])]
  have hscale : ∀ x : ℝ, (1 ≤ x ^ 2 + (q.2 / σ) ^ 2 ↔ σ ^ 2 * (1 - x ^ 2) ≤ q.2 ^ 2) := fun x => by
    rw [div_pow, ← sub_le_iff_le_add', le_div_iff₀ (by positivity), mul_comm]
  by_cases hall : ∀ i, 1 ≤ |u i|
  · have hg : gap σ e = 1 := Finset.prod_eq_one fun i _ => by rw [her i, min_eq_left (hall i)]
    rw [hg]
    refine iff_of_true (fun i => ?_) (by nlinarith [sq_nonneg q.2])
    nlinarith [sq_abs (u i), hall i, sq_nonneg (q.2 / σ)]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hlt : discRadius σ i ((e : ℂ), 0) < 1 := by rw [her i]; exact min_lt_iff.2 (Or.inr hi)
    have hoth : ∀ j ≠ i, 1 ≤ |u j| := fun j hj => by
      have := discRadius_eq_one_of_lt hσ hσ1 hj.symm (equator_mem e) hlt
      rw [her j] at this
      exact min_eq_left_iff.1 this
    have hg : gap σ e = |u i| := by
      rw [gap, Finset.prod_eq_single i (fun j _ hj =>
        discRadius_eq_one_of_lt hσ hσ1 hj.symm (equator_mem e) hlt) (by simp), her i,
        min_eq_right hi.le]
    rw [hg, sq_abs]
    refine ⟨fun h => ?_, fun h j => ?_⟩
    · have := (hscale _).1 (h i)
      linarith
    · rcases eq_or_ne j i with rfl | hj
      · exact (hscale _).2 (by linarith)
      · nlinarith [sq_abs (u j), hoth j hj, sq_nonneg (q.2 / σ)]

/-- A direction at distance at least one from a centre. -/
theorem discRadius_exp_eq_one {j : Fin 3} {φ : ℝ} (h : 1 ≤ |φ - bandAngle j|)
    (h' : |φ - bandAngle j| ≤ 2 * π - 1) : discRadius σ j ((Circle.exp φ : ℂ), 0) = 1 := by
  have hq := equator_mem (Circle.exp φ)
  by_contra hne
  have hlt := lt_of_le_of_ne (discRadius_le_one _ _ _) hne
  have hd := disc_discCoord hσ (i := j) hq
  have him : (discCoord σ j ((Circle.exp φ : ℂ), 0)).im = 0 := by simp [discCoord]
  have hre := (Complex.abs_re_le_norm _).trans_lt ((norm_discCoord hσ hσ1 hq hlt).trans_lt hlt)
  rw [← Complex.re_add_im (discCoord σ j _), him, Complex.ofReal_zero, zero_mul, add_zero,
    disc_ofReal] at hd
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext (congrArg Prod.fst hd))
  generalize (discCoord σ j ((Circle.exp φ : ℂ), 0)).re = u at hre hn
  rw [abs_lt] at hre
  rw [le_abs] at h
  rw [abs_le] at h'
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith [pi_gt_three]
  · simp only [Int.cast_zero, zero_mul, add_zero] at hn
    rcases h with h | h <;> linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith [pi_gt_three]

/-- The point of the outline in a direction near a centre is on the half circle. -/
theorem rim_mul_eq_disc (i : Fin 3) {w : ℂ} (hw : ‖w‖ = 1) (him : 0 ≤ w.im) :
    ((rim σ (Circle.exp (bandAngle i + w.re)) : ℂ) * Circle.exp (bandAngle i + w.re),
        lowest σ (Circle.exp (bandAngle i + w.re))) = disc σ i w := by
  set e := Circle.exp (bandAngle i + w.re)
  have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw.le
  have hg : gap σ e = |w.re| := by
    have hi : discRadius σ i ((e : ℂ), 0) = |w.re| := by
      rw [← disc_ofReal, discRadius_disc hσ hσ1 i (by simpa using hre), Complex.norm_real,
        norm_eq_abs]
    rw [gap, Finset.prod_eq_single i (fun j _ hj => ?_) (by simp), hi]
    have h1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| ∧
        |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| ≤ 2 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | norm_num
    have hb : |bandAngle i - bandAngle j| =
        2 * π / 3 * |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| := by
      rw [abs_sub_comm, bandAngle, bandAngle,
        ← abs_of_pos (show (0 : ℝ) < 2 * π / 3 by positivity), ← abs_mul]
      congr 1
      ring
    have hlo := abs_sub_abs_le_abs_sub (bandAngle i - bandAngle j) (-w.re)
    have hhi := abs_add_le (bandAngle i - bandAngle j) w.re
    rw [abs_neg, sub_neg_eq_add] at hlo
    refine discRadius_exp_eq_one hσ hσ1 ?_ ?_ <;>
      rw [show bandAngle i + w.re - bandAngle j = bandAngle i - bandAngle j + w.re by ring] <;>
      nlinarith [pi_gt_three, pi_pos]
  have hlow : lowest σ e = σ * w.im := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    rw [lowest, hg, sq_abs, show 1 - w.re ^ 2 = w.im ^ 2 by linarith, sqrt_sq him]
  rw [rim, hlow]
  rfl

omit hσ hσ1

/-! ### The directions along the boundary of the square -/

/-- The angle along the left side. -/
def leftAngle (c : ℝ) : ℝ := cos (π * (c + 1) / 2)

/-- The angle over the positive reals between `1 / 4` and `4`. -/
def bump (X : ℝ) : ℝ :=
  1 + (2 * π / 3 - 2) * (2 * (min X (3 / 4) - 1 / 4)) +
    (2 * max (3 / 4) (min X (5 / 4)) ^ 2 - 9 / 8) +
    (2 * π / 3 - 2) * (4 / 11 * (max X (5 / 4) - 5 / 4))

/-- The angle along the lower side. -/
def bottomAngle (a : ℝ) : ℝ := bump (exp (log 4 * a))

/-- The angle along the right side. -/
def rightAngle (c : ℝ) : ℝ := 4 * π / 3 - cos (π * (c + 1) / 2)

/-- The angle along the upper side. -/
def topAngle (a : ℝ) : ℝ := 2 * π - 1 - (a + 1) / 2 * (2 * π / 3 - 2)

/-- The angle along the boundary of the square, from `-1` to `2π - 1`. -/
def angle (Z : ℝ × ℝ) : ℝ :=
  if Z.1 = -1 then leftAngle Z.2 else if Z.2 = -1 then bottomAngle Z.1
  else if Z.1 = 1 then rightAngle Z.2 else topAngle Z.1

/-- **The direction along the boundary of the square.** -/
def outline (Z : ℝ × ℝ) : Circle := Circle.exp (angle Z)

/-- The boundary of the square. -/
def border : Set (ℝ × ℝ) := {Z | ‖Z‖ = 1}

theorem mem_border {Z : ℝ × ℝ} : Z ∈ border ↔ Z.1 ∈ Icc (-1) 1 ∧ Z.2 ∈ Icc (-1) 1 ∧
    (Z.1 = -1 ∨ Z.2 = -1 ∨ Z.1 = 1 ∨ Z.2 = 1) := by
  rw [border, mem_ofPred_eq, Prod.norm_def, norm_eq_abs, norm_eq_abs, mem_Icc, mem_Icc, ← abs_le,
    ← abs_le]
  constructor
  · intro h
    refine ⟨h ▸ le_max_left _ _, h ▸ le_max_right _ _, ?_⟩
    rcases max_choice |Z.1| |Z.2| with h' | h' <;> rw [h', abs_eq zero_le_one] at h <;> tauto
  · rintro ⟨h1, h2, h⟩
    refine le_antisymm (max_le h1 h2) ?_
    rcases h with h | h | h | h <;> simp [h]

theorem leftAngle_mem (c : ℝ) : leftAngle c ∈ Icc (-1) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩

theorem strictAntiOn_leftAngle : StrictAntiOn leftAngle (Icc (-1) 1) := fun c hc d hd h =>
  strictAntiOn_cos ⟨by nlinarith [pi_pos, hc.1], by nlinarith [pi_pos, hc.2]⟩
    ⟨by nlinarith [pi_pos, hd.1], by nlinarith [pi_pos, hd.2]⟩ (by nlinarith [pi_pos])

theorem leftAngle_neg_one : leftAngle (-1) = 1 := by simp [leftAngle]

theorem leftAngle_one : leftAngle 1 = -1 := by
  rw [leftAngle, show π * (1 + 1) / 2 = π by ring, cos_pi]

theorem rightAngle_eq (c : ℝ) : rightAngle c = 4 * π / 3 - leftAngle c := rfl

theorem strictMonoOn_bump : StrictMonoOn bump (Icc (1 / 4) 4) := by
  intro x hx y hy h
  have hpi := pi_gt_three
  have h1 : min x (3 / 4) ≤ min y (3 / 4) := min_le_min_right _ h.le
  have h2 : max (3 / 4) (min x (5 / 4)) ≤ max (3 / 4) (min y (5 / 4)) :=
    max_le_max_left _ (min_le_min_right _ h.le)
  have h3 : max x (5 / 4) ≤ max y (5 / 4) := max_le_max_right _ h.le
  have h0 : (3 / 4 : ℝ) ≤ max (3 / 4) (min x (5 / 4)) := le_max_left _ _
  unfold bump
  rcases lt_or_ge x (3 / 4) with hxa | hxa
  · have : min x (3 / 4) < min y (3 / 4) := by
      rw [min_eq_left hxa.le]
      exact lt_min h hxa
    nlinarith
  · rcases lt_or_ge x (5 / 4) with hxb | hxb
    · have : max (3 / 4) (min x (5 / 4)) < max (3 / 4) (min y (5 / 4)) := by
        rw [min_eq_left hxb.le, max_eq_right hxa]
        exact lt_of_lt_of_le (lt_min h hxb) (le_max_right _ _)
      nlinarith
    · have : max x (5 / 4) < max y (5 / 4) := by
        rw [max_eq_left hxb, max_eq_left (hxb.trans h.le)]
        exact h
      nlinarith

theorem bump_quarter : bump (1 / 4) = 1 := by norm_num [bump]

theorem bump_four : bump 4 = 4 * π / 3 - 1 := by norm_num [bump]; ring

theorem exp_log_four_mul_mem {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    exp (log 4 * a) ∈ Icc (1 / 4) 4 := by
  have hl : 0 < log (4 : ℝ) := log_pos (by norm_num)
  constructor
  · rw [← exp_log (by norm_num : (0 : ℝ) < 1 / 4), exp_le_exp, one_div, log_inv]
    nlinarith [ha.1]
  · calc exp (log 4 * a) ≤ exp (log 4) := exp_le_exp.2 (mul_le_of_le_one_right hl.le ha.2)
      _ = 4 := exp_log (by norm_num)

theorem strictMonoOn_bottomAngle : StrictMonoOn bottomAngle (Icc (-1) 1) := fun _ hx _ hy h =>
  strictMonoOn_bump (exp_log_four_mul_mem hx) (exp_log_four_mul_mem hy)
    (exp_lt_exp.2 (mul_lt_mul_of_pos_left h (log_pos (by norm_num))))

theorem bottomAngle_neg_one : bottomAngle (-1) = 1 := by
  rw [bottomAngle, mul_neg_one, exp_neg, exp_log (by norm_num), ← one_div, bump_quarter]

theorem bottomAngle_one : bottomAngle 1 = 4 * π / 3 - 1 := by
  rw [bottomAngle, mul_one, exp_log (by norm_num), bump_four]

theorem outline_left {Z : ℝ × ℝ} (h : Z.1 = -1) : outline Z = Circle.exp (leftAngle Z.2) := by
  rw [outline, angle, if_pos h]

theorem outline_bottom {Z : ℝ × ℝ} (h : Z.2 = -1) :
    outline Z = Circle.exp (bottomAngle Z.1) := by
  rw [outline, angle]
  split_ifs with h1
  · rw [h, h1, leftAngle_neg_one, bottomAngle_neg_one]
  · rfl

theorem outline_right {Z : ℝ × ℝ} (h : Z.1 = 1) : outline Z = Circle.exp (rightAngle Z.2) := by
  rw [outline, angle, if_neg (by norm_num [h]), if_pos h]
  split_ifs with h1
  · rw [h, h1, rightAngle_eq, leftAngle_neg_one, bottomAngle_one]
  · rfl

theorem outline_top {Z : ℝ × ℝ} (h : Z.2 = 1) : outline Z = Circle.exp (topAngle Z.1) := by
  rw [outline, angle]
  split_ifs with h1 h2 h3
  · rw [h, h1, leftAngle_one, topAngle, show (2 * π - 1 - (-1 + 1) / 2 * (2 * π / 3 - 2)) =
      -1 + 2 * π by ring, Circle.exp_add_two_pi]
  · norm_num [h] at h2
  · rw [h, h3, rightAngle_eq, leftAngle_one, topAngle]
    congr 1
    ring
  · rfl

theorem continuousOn_outline : ContinuousOn outline border := by
  let s : Fin 4 → Set (ℝ × ℝ) :=
    ![{Z | Z.1 = -1}, {Z | Z.2 = -1}, {Z | Z.1 = 1}, {Z | Z.2 = 1}]
  have hsub : border ⊆ ⋃ k, s k := fun Z hZ => by
    rcases (mem_border.1 hZ).2.2 with h | h | h | h
    exacts [mem_iUnion.2 ⟨0, h⟩, mem_iUnion.2 ⟨1, h⟩, mem_iUnion.2 ⟨2, h⟩, mem_iUnion.2 ⟨3, h⟩]
  refine ContinuousOn.mono ((locallyFinite_of_finite s).continuousOn_iUnion ?_ ?_) hsub <;>
    intro k <;> fin_cases k
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact (by unfold leftAngle; fun_prop : Continuous fun Z : ℝ × ℝ =>
      Circle.exp (leftAngle Z.2)).continuousOn.congr fun Z hZ => outline_left hZ
  · exact (by unfold bottomAngle bump; fun_prop : Continuous fun Z : ℝ × ℝ =>
      Circle.exp (bottomAngle Z.1)).continuousOn.congr fun Z hZ => outline_bottom hZ
  · exact (by unfold rightAngle; fun_prop : Continuous fun Z : ℝ × ℝ =>
      Circle.exp (rightAngle Z.2)).continuousOn.congr fun Z hZ => outline_right hZ
  · exact (by unfold topAngle; fun_prop : Continuous fun Z : ℝ × ℝ =>
      Circle.exp (topAngle Z.1)).continuousOn.congr fun Z hZ => outline_top hZ

theorem angle_cases {Z : ℝ × ℝ} (hZ : Z ∈ border) :
    (Z.1 = -1 ∧ angle Z = leftAngle Z.2 ∧ angle Z ∈ Icc (-1) 1) ∨
    (Z.2 = -1 ∧ angle Z = bottomAngle Z.1 ∧ angle Z ∈ Ioc 1 (4 * π / 3 - 1)) ∨
    (Z.1 = 1 ∧ angle Z = rightAngle Z.2 ∧ angle Z ∈ Ioc (4 * π / 3 - 1) (4 * π / 3 + 1)) ∨
    (Z.2 = 1 ∧ angle Z = topAngle Z.1 ∧ angle Z ∈ Ioo (4 * π / 3 + 1) (2 * π - 1)) := by
  obtain ⟨ha, hc, hside⟩ := mem_border.1 hZ
  unfold angle
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl, leftAngle_mem _⟩
  · refine Or.inr (Or.inl ⟨h2, rfl, ?_, ?_⟩)
    · exact bottomAngle_neg_one.symm.trans_lt (strictMonoOn_bottomAngle ⟨le_rfl, by norm_num⟩ ha
        (lt_of_le_of_ne ha.1 (Ne.symm h1)))
    · exact (strictMonoOn_bottomAngle.monotoneOn ha ⟨by norm_num, le_rfl⟩ ha.2).trans_eq
        bottomAngle_one
  · refine Or.inr (Or.inr (Or.inl ⟨h3, rfl, ?_, ?_⟩)) <;> rw [rightAngle_eq]
    · have := strictAntiOn_leftAngle ⟨le_rfl, by norm_num⟩ hc (lt_of_le_of_ne hc.1 (Ne.symm h2))
      rw [leftAngle_neg_one] at this
      linarith
    · linarith [(leftAngle_mem Z.2).1]
  · have h4 : Z.2 = 1 := by tauto
    refine Or.inr (Or.inr (Or.inr ⟨h4, rfl, ?_, ?_⟩)) <;> unfold topAngle
    · nlinarith [pi_gt_three, lt_of_le_of_ne ha.2 h3]
    · nlinarith [pi_gt_three, lt_of_le_of_ne ha.1 (Ne.symm h1)]

theorem outline_injOn : InjOn outline border := by
  intro Z hZ Z' hZ' he
  have hb : ∀ {W}, W ∈ border → angle W ∈ Ico (-1) (2 * π - 1) := fun {W} hW => by
    have hpi := pi_gt_three
    rcases angle_cases hW with h | h | h | h <;> obtain ⟨-, -, h1, h2⟩ := h <;>
      constructor <;> linarith
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  have e : angle Z = angle Z' := by
    obtain ⟨h1, h2⟩ := hb hZ
    obtain ⟨h3, h4⟩ := hb hZ'
    rcases lt_trichotomy n 0 with hn0 | rfl | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      nlinarith [pi_pos]
    · simpa using hn
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith [pi_pos]
  obtain ⟨ha, hc, -⟩ := mem_border.1 hZ
  obtain ⟨ha', hc', -⟩ := mem_border.1 hZ'
  have hpi := pi_gt_three
  rcases angle_cases hZ with ⟨s, f, r⟩ | ⟨s, f, r⟩ | ⟨s, f, r⟩ | ⟨s, f, r⟩ <;>
    rcases angle_cases hZ' with ⟨s', f', r'⟩ | ⟨s', f', r'⟩ | ⟨s', f', r'⟩ | ⟨s', f', r'⟩ <;>
      first
      | (exfalso; linarith [r.1, r.2, r'.1, r'.2])
      | skip
  · exact Prod.ext (s.trans s'.symm) (strictAntiOn_leftAngle.injOn hc hc' (f ▸ f' ▸ e))
  · exact Prod.ext (strictMonoOn_bottomAngle.injOn ha ha' (f ▸ f' ▸ e)) (s.trans s'.symm)
  · refine Prod.ext (s.trans s'.symm) (strictAntiOn_leftAngle.injOn hc hc' ?_)
    rw [f, f', rightAngle_eq, rightAngle_eq] at e
    linarith
  · refine Prod.ext ?_ (s.trans s'.symm)
    rw [f, f', topAngle, topAngle] at e
    nlinarith

/-- **Every direction is met.** -/
theorem exists_outline_eq (e : Circle) : ∃ Z ∈ border, outline Z = e := by
  obtain ⟨φ, hφ, rfl⟩ : ∃ φ ∈ Ico (-1) (2 * π - 1), Circle.exp φ = e := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective e
    refine ⟨toIcoMod two_pi_pos (-1) t, ?_, ?_⟩
    · have h := toIcoMod_mem_Ico two_pi_pos (-1) t
      exact ⟨h.1, h.2.trans_eq (by ring)⟩
    · rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq]
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  rcases le_or_gt φ 1 with h | h
  · obtain ⟨c, hc, rfl⟩ := intermediate_value_Icc' h1
      (f := leftAngle) (by unfold leftAngle; fun_prop)
      (show φ ∈ Icc (leftAngle 1) (leftAngle (-1)) by
        rw [leftAngle_one, leftAngle_neg_one]; exact ⟨hφ.1, h⟩)
    exact ⟨(-1, c), mem_border.2 ⟨⟨le_rfl, h1⟩, hc, Or.inl rfl⟩, outline_left rfl⟩
  rcases le_or_gt φ (4 * π / 3 - 1) with h' | h'
  · obtain ⟨a, ha, rfl⟩ := intermediate_value_Icc h1
      (f := bottomAngle) (by unfold bottomAngle bump; fun_prop)
      (show φ ∈ Icc (bottomAngle (-1)) (bottomAngle 1) by
        rw [bottomAngle_one, bottomAngle_neg_one]; exact ⟨h.le, h'⟩)
    exact ⟨(a, -1), mem_border.2 ⟨ha, ⟨le_rfl, h1⟩, Or.inr (Or.inl rfl)⟩, outline_bottom rfl⟩
  rcases le_or_gt φ (4 * π / 3 + 1) with h'' | h''
  · obtain ⟨c, hc, rfl⟩ := intermediate_value_Icc h1
      (f := rightAngle) (by unfold rightAngle; fun_prop)
      (show φ ∈ Icc (rightAngle (-1)) (rightAngle 1) by
        rw [rightAngle_eq, rightAngle_eq, leftAngle_one, leftAngle_neg_one]
        exact ⟨h'.le, by linarith⟩)
    exact ⟨(1, c), mem_border.2 ⟨⟨h1, le_rfl⟩, hc, Or.inr (Or.inr (Or.inl rfl))⟩,
      outline_right rfl⟩
  · obtain ⟨a, ha, rfl⟩ := intermediate_value_Icc' h1
      (f := topAngle) (by unfold topAngle; fun_prop)
      (show φ ∈ Icc (topAngle 1) (topAngle (-1)) by
        unfold topAngle; exact ⟨by linarith, by linarith [hφ.2]⟩)
    exact ⟨(a, 1), mem_border.2 ⟨ha, ⟨h1, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩,
      outline_top rfl⟩

end CassonGordon.PantsSphere
