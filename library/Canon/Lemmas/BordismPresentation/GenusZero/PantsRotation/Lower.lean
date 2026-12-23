/-
The lower half of the standard pair of pants as a disc.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation.Slice
import Canon.Surface.PlanarModel

/-!
# The lower half of the standard pair of pants

The part of the standard pair of pants in the closed lower half plane is mapped onto the closed
disc of radius `2` along vertical segments, so that the triangle of the standard seams goes by an
affine map onto the inscribed equilateral triangle with lowest vertex `-2i`.

## Main results

* `BordismPresentation.GenusZero.exists_lowerChart`.
-/

open Set Metric

noncomputable section

namespace BordismPresentation.GenusZero

open Surface.Planar (pantsHoles holedDisc openHoledDisc)

/-- The height of the circle of radius `2` about the origin. -/
def outerArc (u : ℝ) : ℝ :=
  √(4 - u ^ 2)

/-- The height of the upper arcs of the two holes of the standard pair of pants, and `0` outside
them. -/
def holeArc (x : ℝ) : ℝ :=
  √(max 0 (1 / 4 - (|x| - 1) ^ 2))

/-- The abscissae of the chart of the lower half. -/
def abscissa (x : ℝ) : ℝ :=
  (2 - √3) * x + (2 * √3 - 2) * max (-1) (min 1 x)

theorem continuous_outerArc : Continuous outerArc := by
  unfold outerArc; fun_prop

theorem continuous_holeArc : Continuous holeArc := by
  unfold holeArc; fun_prop

theorem continuous_abscissa : Continuous abscissa := by
  unfold abscissa; fun_prop

theorem outerArc_nonneg (u : ℝ) : 0 ≤ outerArc u :=
  Real.sqrt_nonneg _

theorem holeArc_nonneg (x : ℝ) : 0 ≤ holeArc x :=
  Real.sqrt_nonneg _

theorem sqrt_three_bounds : (1 : ℝ) < √3 ∧ √3 < 2 ∧ √3 * √3 = 3 := by
  refine ⟨?_, ?_, Real.mul_self_sqrt (by norm_num)⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num

theorem outerArc_sq {u : ℝ} (hu : |u| ≤ 2) : outerArc u ^ 2 = 4 - u ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_abs u, abs_nonneg u])

theorem le_outerArc_iff {u y : ℝ} (hy : 0 ≤ y) (hu : |u| ≤ 2) :
    y ≤ outerArc u ↔ u ^ 2 + y ^ 2 ≤ 4 := by
  rw [outerArc, Real.le_sqrt hy (by nlinarith [sq_abs u, abs_nonneg u])]
  constructor <;> intro h <;> linarith

theorem holeArc_le_iff {x y : ℝ} (hy : 0 ≤ y) :
    holeArc x ≤ y ↔ 1 / 4 ≤ (|x| - 1) ^ 2 + y ^ 2 := by
  rw [holeArc, Real.sqrt_le_iff, and_iff_right hy, max_le_iff, and_iff_right (sq_nonneg y)]
  constructor <;> intro h <;> linarith

theorem holeArc_le_half (x : ℝ) : holeArc x ≤ 1 / 2 := by
  rw [holeArc_le_iff (by norm_num)]
  nlinarith

theorem holeArc_eq_half_iff {x : ℝ} : holeArc x = 1 / 2 ↔ |x| = 1 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < (|x| - 1) ^ 2 := by
      have : |x| - 1 ≠ 0 := sub_ne_zero.2 hne
      positivity
    rcases le_total (1 / 4 - (|x| - 1) ^ 2) 0 with h1 | h1
    · rw [holeArc, max_eq_left h1, Real.sqrt_zero] at h
      norm_num at h
    · have h2 : holeArc x ^ 2 = 1 / 4 - (|x| - 1) ^ 2 := by
        rw [holeArc, max_eq_right h1, Real.sq_sqrt h1]
      rw [h] at h2
      nlinarith
  · intro h
    rw [holeArc, h, show max 0 (1 / 4 - ((1 : ℝ) - 1) ^ 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

theorem holeArc_two {x : ℝ} (hx : |x| = 2) : holeArc x = 0 := by
  rw [holeArc, hx]
  norm_num

theorem outerArc_two {x : ℝ} (hx : |x| = 2) : outerArc x = 0 := by
  rw [outerArc, ← sq_abs, hx]
  norm_num

theorem outerArc_zero : outerArc 0 = 2 := by
  rw [outerArc, show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem abscissa_eq_of_abs_le {x : ℝ} (h : |x| ≤ 1) : abscissa x = √3 * x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [abscissa, min_eq_right h2, max_eq_right h1]
  ring

theorem strictMono_abscissa : StrictMono abscissa := by
  obtain ⟨h1, h2, -⟩ := sqrt_three_bounds
  intro x y h
  have : max (-1) (min 1 x) ≤ max (-1) (min 1 y) :=
    max_le_max_left _ (min_le_min_left _ h.le)
  simp only [abscissa]
  nlinarith

theorem abscissa_two : abscissa 2 = 2 ∧ abscissa (-2) = -2 := by
  constructor <;> simp [abscissa] <;> ring

theorem abscissa_image : abscissa '' Icc (-2) 2 = Icc (-2) 2 := by
  refine subset_antisymm ?_ fun u hu => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨abscissa_two.2 ▸ strictMono_abscissa.monotone hx.1,
      abscissa_two.1 ▸ strictMono_abscissa.monotone hx.2⟩
  · exact intermediate_value_Icc (by norm_num) continuous_abscissa.continuousOn
      (by rw [abscissa_two.1, abscissa_two.2]; exact hu)

theorem abs_abscissa (x : ℝ) : |abscissa x| = abscissa |x| := by
  obtain ⟨h1, h2, -⟩ := sqrt_three_bounds
  have hodd : abscissa (-x) = -abscissa x := by
    simp only [abscissa]
    have hneg : max (-1 : ℝ) (min 1 (-x)) = -max (-1) (min 1 x) := by
      rcases le_total x (-1) with h | h
      · rw [min_eq_left (by linarith : (1 : ℝ) ≤ -x), max_eq_right (by norm_num),
          min_eq_right (by linarith : x ≤ 1), max_eq_left h, neg_neg]
      · rcases le_total x 1 with h' | h'
        · rw [min_eq_right (by linarith : -x ≤ 1), max_eq_right (by linarith : -1 ≤ -x),
            min_eq_right h', max_eq_right h]
        · rw [min_eq_right (by linarith : -x ≤ 1), max_eq_left (by linarith : -x ≤ -1),
            min_eq_left h', max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [hneg]
    ring
  have h0 : abscissa 0 = 0 := by simp [abscissa]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    exact h0 ▸ strictMono_abscissa.monotone h
  · rw [abs_of_nonpos h, hodd, abs_of_nonpos]
    exact h0 ▸ strictMono_abscissa.monotone h

theorem abscissa_one : abscissa 1 = √3 := by
  rw [abscissa_eq_of_abs_le (by norm_num), mul_one]

/-- The knots over the abscissa `x` of the lower half of the standard pair of pants: the outer
circle, the two seams to its lowest point, the seam between the holes, and the upper edge. -/
def pantsKnot : Fin 4 → ℝ → ℝ :=
  ![fun x => -outerArc x, fun x => min (-holeArc x) (3 / 2 * |x| - 2),
    fun x => max (min (-holeArc x) (3 / 2 * |x| - 2)) (-(1 / 2)), fun x => -holeArc x]

/-- The knots of the disc over the abscissa of `x`. -/
def discKnot : Fin 4 → ℝ → ℝ :=
  ![fun x => -outerArc (abscissa x),
    fun x => min (outerArc (abscissa x)) (√3 * |abscissa x| - 2),
    fun x => min (outerArc (abscissa x))
      (max (min (outerArc (abscissa x)) (√3 * |abscissa x| - 2)) 1),
    fun x => outerArc (abscissa x)]

theorem continuous_pantsKnot (i : Fin 4) : Continuous (pantsKnot i) := by
  have := continuous_holeArc
  have := continuous_outerArc
  fin_cases i <;> simp [pantsKnot] <;> fun_prop

theorem continuous_discKnot (i : Fin 4) : Continuous (discKnot i) := by
  have := continuous_outerArc
  have := continuous_abscissa
  fin_cases i <;> simp [discKnot] <;> fun_prop

theorem pantsKnot_le {x : ℝ} (hx : |x| ≤ 2) :
    pantsKnot 0 x ≤ pantsKnot 1 x ∧ pantsKnot 1 x ≤ pantsKnot 2 x ∧
      pantsKnot 2 x ≤ pantsKnot 3 x := by
  have hg := holeArc_le_half x
  refine ⟨le_min ?_ ?_, le_max_left _ _, max_le (min_le_left _ _) (by
    simp only [pantsKnot, Matrix.cons_val]; linarith)⟩
  · simp only [pantsKnot, Matrix.cons_val]
    rw [neg_le_neg_iff, holeArc_le_iff (outerArc_nonneg x), outerArc_sq hx]
    nlinarith [sq_abs x]
  · simp only [pantsKnot, Matrix.cons_val]
    by_cases h : 4 / 3 ≤ |x|
    · linarith [outerArc_nonneg x]
    · rw [not_le] at h
      have h2 : 2 - 3 / 2 * |x| ≤ outerArc x := by
        rw [le_outerArc_iff (by linarith) hx]
        nlinarith [sq_abs x, abs_nonneg x]
      linarith

theorem discKnot_le {x : ℝ} (hx : |abscissa x| ≤ 2) :
    discKnot 0 x ≤ discKnot 1 x ∧ discKnot 1 x ≤ discKnot 2 x ∧
      discKnot 2 x ≤ discKnot 3 x := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  refine ⟨le_min ?_ ?_, ?_, min_le_left _ _⟩
  · simp only [discKnot, Matrix.cons_val]
    linarith [outerArc_nonneg (abscissa x)]
  · simp only [discKnot, Matrix.cons_val]
    by_cases h : 2 ≤ √3 * |abscissa x|
    · linarith [outerArc_nonneg (abscissa x)]
    · rw [not_le] at h
      have h4 : 2 - √3 * |abscissa x| ≤ outerArc (abscissa x) := by
        rw [le_outerArc_iff (by linarith) hx, ← sq_abs]
        have ha : |abscissa x| ≤ √3 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg (abscissa x))]
      linarith
  · simp only [discKnot, Matrix.cons_val]
    exact le_min (min_le_left _ _) (le_max_left _ _)

theorem knot_eq_iff {x : ℝ} (hx : |x| ≤ 2) :
    (pantsKnot 0 x = pantsKnot 1 x ↔ discKnot 0 x = discKnot 1 x) ∧
      (pantsKnot 1 x = pantsKnot 2 x ↔ discKnot 1 x = discKnot 2 x) ∧
      (pantsKnot 2 x = pantsKnot 3 x ↔ discKnot 2 x = discKnot 3 x) := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  have hg := holeArc_le_half x
  have hg0 := holeArc_nonneg x
  have hf0 := outerArc_nonneg x
  set u := abscissa x with hudef
  have hF0 := outerArc_nonneg u
  have habs : |u| = abscissa |x| := abs_abscissa x
  have hu : |u| ≤ 2 := habs ▸ abscissa_two.1 ▸ strictMono_abscissa.monotone hx
  simp only [pantsKnot, discKnot, Matrix.cons_val, ← hudef]
  by_cases hx1 : |x| < 1
  · have hu1 : |u| = √3 * |x| := by
      rw [habs, abscissa_eq_of_abs_le (by rw [abs_abs]; exact hx1.le)]
    have hu3 : √3 * |u| - 2 = 3 * |x| - 2 := by rw [hu1, ← mul_assoc, h3]
    have hF1 : 1 < outerArc u := by
      rw [outerArc, Real.lt_sqrt zero_le_one, ← sq_abs u, hu1]
      nlinarith [abs_nonneg x]
    have hghalf : holeArc x < 1 / 2 :=
      lt_of_le_of_ne hg fun h => hx1.ne (holeArc_eq_half_iff.1 h)
    rw [min_eq_right (by linarith : 3 / 2 * |x| - 2 ≤ -holeArc x),
      max_eq_right (by linarith : 3 / 2 * |x| - 2 ≤ -(1 / 2)),
      min_eq_right (by linarith : √3 * |u| - 2 ≤ outerArc u),
      max_eq_right (by linarith : √3 * |u| - 2 ≤ 1), min_eq_right hF1.le]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hs := outerArc_sq hx
      have h' : outerArc x = 2 - 3 / 2 * |x| := by linarith
      rw [h'] at hs
      have hz : |x| * (13 / 4 * |x| - 6) = 0 := by nlinarith [sq_abs x]
      have hx0 : |x| = 0 := by
        rcases mul_eq_zero.1 hz with h0 | h0
        · exact h0
        · linarith
      rw [abs_eq_zero] at hx0
      subst hx0
      rw [hudef, show abscissa 0 = 0 by simp [abscissa], outerArc_zero]
      simp
    · have hs := outerArc_sq hu
      have h' : outerArc u = 2 - 3 * |x| := by linarith
      rw [h', ← sq_abs u, hu1] at hs
      have hz : |x| * (12 * |x| - 12) = 0 := by nlinarith
      have hx0 : |x| = 0 := by
        rcases mul_eq_zero.1 hz with h0 | h0
        · exact h0
        · linarith
      rw [abs_eq_zero] at hx0
      subst hx0
      rw [outerArc_zero]
      simp
    all_goals linarith
  · rw [not_lt] at hx1
    have hu1 : √3 ≤ |u| := by
      rw [habs, ← abscissa_one]
      exact strictMono_abscissa.monotone hx1
    have hline : 1 ≤ √3 * |u| - 2 := by nlinarith
    have hF1 : outerArc u ≤ 1 := by
      rw [outerArc, Real.sqrt_le_iff, ← sq_abs u]
      exact ⟨zero_le_one, by nlinarith⟩
    rw [min_eq_left (by linarith : outerArc u ≤ √3 * |u| - 2),
      min_eq_left (hF1.trans (le_max_right _ _))]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => rfl, fun _ => ?_⟩, ⟨fun _ => rfl, fun _ => ?_⟩⟩
    · rcases le_total (-holeArc x) (3 / 2 * |x| - 2) with hm | hm
      · rw [min_eq_left hm] at h
        have he : holeArc x = outerArc x := by linarith
        have hx2 : |x| = 2 := by
          by_contra hne
          have hlt : |x| < 2 := lt_of_le_of_ne hx hne
          have hs := outerArc_sq hx
          have hp : 0 < outerArc x := Real.sqrt_pos.2 (by nlinarith [sq_abs x, abs_nonneg x])
          rcases le_total (1 / 4 - (|x| - 1) ^ 2) 0 with h4 | h4
          · rw [holeArc, max_eq_left h4, Real.sqrt_zero] at he
            linarith
          · rw [← he, holeArc, max_eq_right h4, Real.sq_sqrt h4] at hs
            nlinarith [sq_abs x]
        have hu2 : |u| = 2 := by rw [habs, hx2, abscissa_two.1]
        rw [outerArc_two hu2, neg_zero]
      · rw [min_eq_right hm] at h
        have hs := outerArc_sq hx
        have h' : outerArc x = 2 - 3 / 2 * |x| := by linarith
        rw [h'] at hs
        nlinarith [sq_abs x]
    · have hF : outerArc u = 0 := by linarith
      have hs := outerArc_sq hu
      rw [hF, ← sq_abs u] at hs
      have hu2 : |u| = 2 := by nlinarith [abs_nonneg u]
      have hx2 : |x| = 2 := strictMono_abscissa.injective (by rw [← habs, hu2, abscissa_two.1])
      rw [holeArc_two hx2, outerArc_two hx2, hx2]
      norm_num
    · exact (max_eq_left (le_min (by linarith) (by linarith))).symm
    · rw [max_eq_left (le_min (by linarith) (by linarith))]
      refine min_eq_left ?_
      by_cases hx2 : |x| ≤ 3 / 2
      · rcases le_total (1 / 4 - (|x| - 1) ^ 2) 0 with h4 | h4
        · rw [holeArc, max_eq_left h4, Real.sqrt_zero]
          nlinarith
        · have hsq : holeArc x ^ 2 = 1 / 4 - (|x| - 1) ^ 2 := by
            rw [holeArc, max_eq_right h4, Real.sq_sqrt h4]
          by_cases h5 : 4 / 3 ≤ |x|
          · linarith
          · have : 2 - 3 / 2 * |x| ≤ holeArc x := by
              rw [not_le] at h5
              nlinarith
            linarith
      · linarith [not_le.1 hx2]

/-- The lower half of the standard pair of pants is the region between the outer circle and the
upper edge. -/
theorem mem_lower_iff {z : ℂ} :
    z ∈ holedDisc 2 pantsHoles ∧ z.im ≤ 0 ↔
      z.re ∈ Icc (-2) 2 ∧ z.im ∈ Icc (-outerArc z.re) (-holeArc z.re) := by
  have key : ∀ {a : ℝ}, a = 1 ∨ a = -1 →
      (1 / 2 ≤ ‖z - (a : ℂ)‖ ↔ 1 / 4 ≤ (z.re - a) ^ 2 + z.im ^ 2) := by
    intro a _
    have h := Complex.sq_norm (z - (a : ℂ))
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero] at h
    constructor <;> intro h' <;> nlinarith [norm_nonneg (z - (a : ℂ))]
  have k1 := key (a := 1) (Or.inl rfl)
  have k2 := key (a := -1) (Or.inr rfl)
  have hn : ‖z‖ ≤ 2 ↔ z.re ^ 2 + z.im ^ 2 ≤ 4 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    constructor <;> intro h' <;> nlinarith [norm_nonneg z]
  simp only [holedDisc, pantsHoles, mem_sdiff, mem_closedBall, mem_iUnion,
    Finset.mem_insert, Finset.mem_singleton, mem_ball, dist_eq_norm, sub_zero, mem_Icc, hn]
  push Not
  constructor
  · rintro ⟨⟨hd, hh⟩, him⟩
    have hr : |z.re| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    have a1 := k1.1 (by simpa using hh 1 (Or.inr rfl))
    have a2 := k2.1 (by simpa using hh (-1) (Or.inl rfl))
    refine ⟨abs_le.1 hr, ?_, ?_⟩
    · have := (le_outerArc_iff (neg_nonneg.2 him) hr).2 (by rw [neg_sq]; exact hd)
      linarith
    · have := (holeArc_le_iff (x := z.re) (neg_nonneg.2 him)).2 ?_
      · linarith
      · rw [neg_sq]
        rcases le_total 0 z.re with h | h
        · rw [abs_of_nonneg h]; exact a1
        · rw [abs_of_nonpos h]; nlinarith
  · rintro ⟨hr, hlo, hhi⟩
    have him : z.im ≤ 0 := by linarith [holeArc_nonneg z.re]
    have hd := (le_outerArc_iff (y := -z.im) (by linarith) (abs_le.2 hr)).1 (by linarith)
    have hh := (holeArc_le_iff (x := z.re) (y := -z.im) (by linarith)).1 (by linarith)
    rw [neg_sq] at hd hh
    refine ⟨⟨hd, ?_⟩, him⟩
    rintro a (rfl | rfl)
    · have : 1 / 4 ≤ (z.re - -1) ^ 2 + z.im ^ 2 := by
        rcases le_total 0 z.re with h | h
        · rw [abs_of_nonneg h] at hh; nlinarith
        · rw [abs_of_nonpos h] at hh; nlinarith
      simpa using k2.2 this
    · have : 1 / 4 ≤ (z.re - 1) ^ 2 + z.im ^ 2 := by
        rcases le_total 0 z.re with h | h
        · rw [abs_of_nonneg h] at hh; nlinarith
        · rw [abs_of_nonpos h] at hh; nlinarith
      simpa using k1.2 this

/-- **The chart of the lower half.**  The two slice parametrisations induce a homeomorphism from
the lower half of the standard pair of pants onto the disc of radius `2`. -/
theorem exists_lowerChart :
    ∃ F G : ℂ → ℂ, ContinuousOn F {z | z ∈ holedDisc 2 pantsHoles ∧ z.im ≤ 0} ∧
      ContinuousOn G (closedBall 0 2) ∧
      MapsTo F {z | z ∈ holedDisc 2 pantsHoles ∧ z.im ≤ 0} (closedBall 0 2) ∧
      MapsTo G (closedBall 0 2) {z | z ∈ holedDisc 2 pantsHoles ∧ z.im ≤ 0} ∧
      (∀ z, z ∈ holedDisc 2 pantsHoles ∧ z.im ≤ 0 → G (F z) = z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 2, F (G z) = z) ∧
      ∀ p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3,
        F (slice id pantsKnot p) = slice abscissa discKnot p ∧
        G (slice abscissa discKnot p) = slice id pantsKnot p := by
  have habs : ∀ x ∈ Icc (-2 : ℝ) 2, |x| ≤ 2 := fun x hx => abs_le.2 hx
  have habs' : ∀ x ∈ Icc (-2 : ℝ) 2, |abscissa x| ≤ 2 := fun x hx =>
    abs_le.2 (abscissa_image.subset (mem_image_of_mem _ hx))
  have hP : slice id pantsKnot '' (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3) =
      {z | z ∈ holedDisc 2 pantsHoles ∧ z.im ≤ 0} := by
    rw [slice_image (lo := fun x => -outerArc x) (hi := fun x => -holeArc x) (image_id _)
      (fun x _ => rfl) (fun x _ => rfl) fun x hx => pantsKnot_le (habs x hx)]
    ext z
    exact mem_lower_iff.symm
  have hQ : slice abscissa discKnot '' (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3) = closedBall 0 2 := by
    rw [slice_image (lo := fun u => -outerArc u) (hi := outerArc) abscissa_image
      (fun x _ => rfl) (fun x _ => rfl) fun x hx => discKnot_le (habs' x hx)]
    ext z
    simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right]
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    constructor
    · rintro ⟨hr, h1, h2⟩
      have := (le_outerArc_iff (abs_nonneg z.im) (abs_le.2 hr)).1 (abs_le.2 ⟨h1, h2⟩)
      rw [sq_abs] at this
      nlinarith [norm_nonneg z]
    · intro hz
      have hr : |z.re| ≤ 2 := (Complex.abs_re_le_norm z).trans hz
      refine ⟨abs_le.1 hr, abs_le.1 ((le_outerArc_iff (abs_nonneg _) hr).2 ?_)⟩
      rw [sq_abs]
      nlinarith [norm_nonneg z]
  have hK : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3) := isCompact_Icc.prod isCompact_Icc
  have hc := continuousOn_slice (a := -2) (b := 2) continuous_id continuous_pantsKnot
  have hc' := continuousOn_slice (a := -2) (b := 2) continuous_abscissa continuous_discKnot
  have hiff := slice_eq_iff (a := -2) (b := 2) Function.injective_id.injOn
    strictMono_abscissa.injective.injOn
    (fun x hx => pantsKnot_le (habs x hx)) (fun x hx => discKnot_le (habs' x hx))
    (fun x hx => knot_eq_iff (habs x hx))
  obtain ⟨F, hFc, -, hFi, hFP⟩ := exists_map_of_fibres hK hc hc' hiff
  obtain ⟨G, hGc, -, hGi, hGQ⟩ := exists_map_of_fibres hK hc' hc
    fun a ha b hb => (hiff a ha b hb).symm
  rw [hP] at hFc hFi
  rw [hQ] at hFi hGc hGi
  rw [hP] at hGi
  refine ⟨F, G, hFc, hGc, hFi ▸ mapsTo_image _ _, hGi ▸ mapsTo_image _ _, fun z hz => ?_,
    fun z hz => ?_, fun p hp => ⟨hFP p hp, hGQ p hp⟩⟩
  · obtain ⟨p, hp, rfl⟩ := hP.symm.subset hz
    rw [hFP p hp, hGQ p hp]
  · obtain ⟨p, hp, rfl⟩ := hQ.symm.subset hz
    rw [hGQ p hp, hFP p hp]

end BordismPresentation.GenusZero
