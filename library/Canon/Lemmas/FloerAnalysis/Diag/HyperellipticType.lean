/-
The hyperelliptic model is a surface of genus g.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticModel
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType

/-!
# The type of the hyperelliptic model

A quarter of the standard surface, the part `y ≥ 0`, `z ≥ 0`, is a half disc with bottom the first
axis once the semicircles are straightened; `w ↦ (2 w : 1 + w²)` carries the half disc onto the
closed upper half plane with `∞`, and a continuous square root of the form gives the sheet.  The
four quarters fit to a homeomorphism with the hyperelliptic curve.

## Main results

* `FloerAnalysis.Diag.Hyperelliptic.exists_homeomorph_standard`: the homeomorphism.
* `FloerAnalysis.Diag.Hyperelliptic.isOfType`: the curve has type `(g, 0, 0)`.
-/

open Set Topology Filter Surface Surface.StandardModel
open scoped ComplexConjugate

noncomputable section

namespace FloerAnalysis.Diag.Hyperelliptic

variable {g : ℕ}

/-- The height of the semicircle over a point of the first axis, zero off the holes. -/
def low (g : ℕ) (x : ℝ) : ℝ := √(∑ i : Fin g, max 0 (-hole g i x 0))

/-- The height of the unit circle over a point of the first axis. -/
def up (x : ℝ) : ℝ := √(1 - x ^ 2)

/-- The straightened height. -/
def straight (g : ℕ) (x η : ℝ) : ℝ := η - low g x * (up x - η) / (up x - low g x)

/-- The point of the half disc under a point of a quarter. -/
def halfPoint (g : ℕ) (x η : ℝ) : ℂ := ⟨x, straight g x η⟩

/-- The hole of an axis value, at a height. -/
theorem hole_eq_add (i : Fin g) (x η : ℝ) : hole g i x η = hole g i x 0 + η ^ 2 := by
  simp [hole]; ring

/-- Either no hole is over `x`, or the semicircle of exactly one hole is. -/
theorem low_cases (g : ℕ) (x : ℝ) :
    (low g x = 0 ∧ ∀ i, 0 ≤ hole g i x 0) ∨
      ∃ i, hole g i x 0 < 0 ∧ low g x ^ 2 = -hole g i x 0 ∧ 0 < low g x := by
  by_cases h : ∃ i, hole g i x 0 < 0
  · obtain ⟨i, hi⟩ := h
    have hsum : ∑ j : Fin g, max 0 (-hole g j x 0) = -hole g i x 0 := by
      rw [Finset.sum_eq_single i (fun j _ hj => max_eq_left (by
        linarith [hole_pos_of_hole_nonpos (Ne.symm hj) hi.le])) (fun h => absurd (Finset.mem_univ i) h),
        max_eq_right (by linarith)]
    exact Or.inr ⟨i, hi, by rw [low, hsum, Real.sq_sqrt (by linarith)],
      by rw [low, hsum]; exact Real.sqrt_pos.2 (by linarith)⟩
  · push Not at h
    refine Or.inl ⟨?_, h⟩
    rw [low, Finset.sum_eq_zero fun j _ => max_eq_left (by linarith [h j]), Real.sqrt_zero]

/-- The semicircle height is non-negative. -/
theorem low_nonneg (g : ℕ) (x : ℝ) : 0 ≤ low g x := Real.sqrt_nonneg _

/-- The circle height is non-negative. -/
theorem up_nonneg (x : ℝ) : 0 ≤ up x := Real.sqrt_nonneg _

/-- A semicircle stays below the unit circle. -/
theorem low_lt_up {x : ℝ} (h : 0 < low g x) : low g x < up x := by
  rcases low_cases g x with ⟨h0, -⟩ | ⟨i, -, hsq, -⟩
  · linarith
  · have h1 : hole g i x (low g x) ≤ 0 := by rw [hole_eq_add, hsq]; linarith
    exact (Real.lt_sqrt h.le).2 (by linarith [disc_pos_of_hole_nonpos h1])

/-- The point `(x, η)` with `η ≥ 0` is in the domain exactly between the two heights. -/
theorem profile_nonneg_iff_le {x η : ℝ} (hη : 0 ≤ η) :
    0 ≤ profile g x η ↔ x ^ 2 ≤ 1 ∧ low g x ≤ η ∧ η ≤ up x := by
  rw [profile_nonneg_iff]
  constructor
  · rintro ⟨hu, hh⟩
    refine ⟨by nlinarith [sq_nonneg η], ?_, Real.le_sqrt_of_sq_le (by linarith)⟩
    rcases low_cases g x with ⟨h0, -⟩ | ⟨i, -, hsq, -⟩
    · linarith
    · have := hh i
      rw [hole_eq_add] at this
      nlinarith [low_nonneg g x]
  · rintro ⟨hx, hl, hu⟩
    have hu' : η ^ 2 ≤ 1 - x ^ 2 := by
      have := pow_le_pow_left₀ hη hu 2
      rwa [up, Real.sq_sqrt (by linarith)] at this
    refine ⟨by linarith, fun i => ?_⟩
    rw [hole_eq_add]
    rcases low_cases g x with ⟨-, h0⟩ | ⟨j, hj, hsq, -⟩
    · linarith [h0 i, sq_nonneg η]
    · by_cases hij : i = j
      · subst hij
        nlinarith [low_nonneg g x]
      · linarith [hole_pos_of_hole_nonpos (Ne.symm hij) hj.le, sq_nonneg η]

/-- On the boundary of the domain the height is one of the two boundary heights. -/
theorem eq_low_or_eq_up {x η : ℝ} (hη : 0 ≤ η) (h : profile g x η = 0) :
    η = low g x ∨ η = up x := by
  obtain ⟨hx, hl, -⟩ := (profile_nonneg_iff_le hη).1 h.ge
  rcases profile_eq_zero_iff.1 h with h' | ⟨i, hi⟩
  · exact Or.inr (by rw [up, show 1 - x ^ 2 = η ^ 2 by linarith, Real.sqrt_sq hη])
  · left
    rw [hole_eq_add] at hi
    rcases low_cases g x with ⟨h0, hh⟩ | ⟨j, hj, hsq, -⟩
    · nlinarith [hh i]
    · by_cases hij : i = j
      · subst hij
        nlinarith [low_nonneg g x]
      · linarith [hole_pos_of_hole_nonpos (Ne.symm hij) hj.le, sq_nonneg η]

/-- Under the domain the axis value is outside the domain only over a semicircle. -/
theorem profile_axis_nonpos {x η : ℝ} (hη : η = low g x) (h : profile g x η = 0) :
    profile g x 0 ≤ 0 := by
  rcases low_cases g x with ⟨h0, -⟩ | ⟨i, hi, -, -⟩
  · obtain rfl : η = 0 := hη.trans h0
    exact h.le
  · by_contra hn
    linarith [(profile_nonneg_iff.1 (not_le.1 hn).le).2 i]

/-- The straightened height lies between zero and the height. -/
theorem straight_mem {x η : ℝ} (hη : 0 ≤ η) (h : 0 ≤ profile g x η) :
    0 ≤ straight g x η ∧ straight g x η ≤ η := by
  obtain ⟨hx, hl, hu⟩ := (profile_nonneg_iff_le hη).1 h
  unfold straight
  rcases (low_nonneg g x).eq_or_lt with h0 | h0
  · rw [← h0]; simp [hη]
  · have hd : 0 < up x - low g x := by linarith [low_lt_up h0]
    have e : η - low g x * (up x - η) / (up x - low g x) =
        (η - low g x) * up x / (up x - low g x) := by field_simp; ring
    have h1 : 0 ≤ low g x * (up x - η) / (up x - low g x) :=
      div_nonneg (mul_nonneg h0.le (by linarith)) hd.le
    refine ⟨?_, by linarith⟩
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (up_nonneg x)) hd.le

/-- The half point lies in the closed half disc. -/
theorem halfPoint_mem {x η : ℝ} (hη : 0 ≤ η) (h : 0 ≤ profile g x η) :
    0 ≤ (halfPoint g x η).im ∧ ‖halfPoint g x η‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := straight_mem hη h
  refine ⟨h0, ?_⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one]
  obtain ⟨hu, -⟩ := profile_nonneg_iff.1 h
  show x ^ 2 + straight g x η ^ 2 ≤ 1
  nlinarith [pow_le_pow_left₀ h0 h1 2]

/-- The straightened height at the two ends. -/
theorem straight_ends (g : ℕ) (x : ℝ) :
    straight g x (low g x) = 0 ∧ straight g x (up x) = up x := by
  refine ⟨?_, by simp [straight]⟩
  unfold straight
  rcases (low_nonneg g x).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [mul_div_assoc, div_self (sub_ne_zero.2 (low_lt_up h0).ne'), mul_one, sub_self]

/-- The straightened height determines the height. -/
theorem straight_injective {x η η' : ℝ} (e : straight g x η = straight g x η') : η = η' := by
  unfold straight at e
  rcases (low_nonneg g x).eq_or_lt with h0 | h0
  · simpa [← h0] using e
  · have hd : 0 < up x - low g x := by linarith [low_lt_up h0]
    have hU : 0 < up x := by linarith
    have := congrArg (fun t => t * (up x - low g x)) e
    simp only [sub_mul, div_mul_cancel₀ _ hd.ne'] at this
    nlinarith

/-- The square root with non-negative imaginary part, continuous everywhere and exact on the
closed upper half plane. -/
def sqrtUp (u : ℂ) : ℂ := ⟨√((‖u‖ + u.re) / 2), √((‖u‖ - u.re) / 2)⟩

/-- The upper square root is continuous. -/
theorem continuous_sqrtUp : Continuous sqrtUp := by
  have : sqrtUp = fun u => Complex.equivRealProdCLM.symm
      (√((‖u‖ + u.re) / 2), √((‖u‖ - u.re) / 2)) := by
    funext u; apply Complex.ext <;> simp [sqrtUp]
  rw [this]
  fun_prop

/-- On the closed upper half plane it is a square root. -/
theorem sqrtUp_sq {u : ℂ} (h : 0 ≤ u.im) : sqrtUp u ^ 2 = u := by
  have h1 : 0 ≤ (‖u‖ + u.re) / 2 := by linarith [Complex.abs_re_le_norm u, neg_abs_le u.re]
  have h2 : 0 ≤ (‖u‖ - u.re) / 2 := by linarith [Complex.re_le_norm u]
  rw [sq]
  apply Complex.ext
  · simp only [Complex.mul_re, sqrtUp]
    rw [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]; ring
  · simp only [Complex.mul_im, sqrtUp]
    rw [mul_comm (√((‖u‖ - u.re) / 2)), ← Real.sqrt_mul h1]
    have : (‖u‖ + u.re) / 2 * ((‖u‖ - u.re) / 2) = (u.im / 2) ^ 2 := by
      have := Complex.sq_norm u
      rw [Complex.normSq_apply] at this
      linear_combination this / 4
    rw [this, Real.sqrt_sq (by linarith)]; ring

/-- The continuous branch of the square root of the form over the half disc. -/
def branch (g : ℕ) (w : ℂ) : ℂ :=
  Complex.I * ∏ j, sqrtUp ((2 / (1 + axisPoint g j ^ 2) : ℝ) * (w - axisPoint g j)) *
    (sqrtUp (Complex.I * (1 - w * axisPoint g j)) / sqrtUp Complex.I)

/-- The branch is continuous. -/
theorem continuous_branch (g : ℕ) : Continuous (branch g) := by
  unfold branch
  refine continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)
  exact (continuous_sqrtUp.comp (by fun_prop)).mul
    ((continuous_sqrtUp.comp (by fun_prop)).div_const _)

/-- The branch squares to the form. -/
theorem branch_sq {w : ℂ} (hw : 0 ≤ w.im) (hn : ‖w‖ ≤ 1) :
    branch g w ^ 2 = form g (2 * w) (1 + w ^ 2) := by
  have hI : sqrtUp Complex.I ≠ 0 := fun h => by
    have := sqrtUp_sq (u := Complex.I) (by simp)
    rw [h] at this
    simp at this
    exact Complex.I_ne_zero this.symm
  rw [branch, form, mul_pow, Complex.I_sq, neg_one_mul, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have he := abs_axisPoint_le_one j
  set e := axisPoint g j with hedef
  have h1 : 0 ≤ (((2 / (1 + e ^ 2) : ℝ) : ℂ) * (w - e)).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.sub_im, sub_zero]
    positivity
  have h2 : 0 ≤ (Complex.I * (1 - w * e)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hn)
    have he' := abs_le.1 he
    nlinarith [mul_le_mul (abs_le.2 hre) he (abs_nonneg _) zero_le_one, abs_mul w.re e,
      le_abs_self (w.re * e)]
  rw [mul_pow, div_pow, sqrtUp_sq h1, sqrtUp_sq h2, sqrtUp_sq (by simp),
    mul_div_cancel_left₀ _ Complex.I_ne_zero]
  simp only [root, ← hedef]
  have hpos : (1 : ℂ) + (e : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + e ^ 2).ne'
  push_cast
  field_simp
  ring

/-- The weights `(2 w, 1 + w²)` are never both zero. -/
theorem pair_ne_zero (w : ℂ) : 2 * w ≠ 0 ∨ 1 + w ^ 2 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have : w = 0 := by simpa using h1
  simp [this] at h2

/-- The form over the axis is a non-negative multiple of the profile. -/
theorem form_axis {x : ℝ} (hx : x ^ 2 ≤ 1) :
    ∃ Q : ℝ, 0 ≤ Q ∧ form g (2 * x) (1 + (x : ℂ) ^ 2) = ((Q * profile g x 0 : ℝ) : ℂ) := by
  refine ⟨∏ j, (2 / (1 + axisPoint g j ^ 2)) * (1 - x * axisPoint g j),
    Finset.prod_nonneg fun j _ => mul_nonneg (by positivity) ?_, ?_⟩
  · have he := abs_axisPoint_le_one j
    have hx' : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    nlinarith [mul_le_mul hx' he (abs_nonneg _) zero_le_one, abs_mul x (axisPoint g j),
      le_abs_self (x * axisPoint g j)]
  · have hprof : profile g x 0 = -∏ j, (x - axisPoint g j) := by
      rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fintype.prod_option, Fintype.prod_option,
        profile_eq]
      simp only [axisPoint, Fin.reduceEq, if_true, if_false, hole]
      have hh : ∀ i : Fin g, (x - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + 0 ^ 2 - (1 / (3 * (g : ℝ))) ^ 2 =
          (x - (-1 + (2 * (i : ℝ) + 1) / g + -1 * (1 / (3 * (g : ℝ))))) *
          (x - (-1 + (2 * (i : ℝ) + 1) / g + 1 * (1 / (3 * (g : ℝ))))) := fun i => by ring
      rw [Finset.prod_congr rfl fun i _ => hh i, Finset.prod_mul_distrib]
      ring
    rw [hprof, mul_neg, ← Finset.prod_mul_distrib, form]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hpos : (1 : ℂ) + (axisPoint g j : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + axisPoint g j ^ 2).ne'
    simp only [root]
    push_cast
    field_simp
    ring

/-- The form over the arc is a non-positive multiple of `w ^ (2 g + 2)`. -/
theorem form_arc {w : ℂ} (hn : ‖w‖ = 1) :
    1 + w ^ 2 = w * (2 * w.re : ℝ) ∧
      ∃ P : ℝ, P ≤ 0 ∧ form g 2 ((2 * w.re : ℝ) : ℂ) = (P : ℂ) := by
  have h : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  refine ⟨by rw [← Complex.add_conj, mul_add, h]; ring, ?_⟩
  refine ⟨-∏ j, (2 - root g j * (2 * w.re)), neg_nonpos.2 (Finset.prod_nonneg fun j _ => ?_), ?_⟩
  · have hre := (Complex.abs_re_le_norm w).trans hn.le
    have hr : |root g j| ≤ 1 := by
      have he := abs_axisPoint_le_one j
      rw [root, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + axisPoint g j ^ 2),
        div_le_one (by positivity), abs_mul, abs_two]
      nlinarith [sq_abs (axisPoint g j), sq_nonneg (|axisPoint g j| - 1)]
    nlinarith [mul_le_mul hr hre (abs_nonneg _) zero_le_one, abs_mul (root g j) w.re,
      le_abs_self (root g j * w.re)]
  · simp [form]

/-- Conjugation switched on and off. -/
def cj (c : Bool) (u : ℂ) : ℂ := bif c then conj u else u

/-- The sign of a sheet. -/
def sgn (b : Bool) : ℂ := bif b then 1 else -1

/-- The ambient point of a quarter: `b` says whether `y ≥ 0` and `b'` whether `z ≥ 0`. -/
def quarter (g : ℕ) (w : ℂ) (b b' : Bool) : Ambient :=
  enc g (cj (b != b') (2 * w)) (cj (b != b') (1 + w ^ 2))
    (sgn b' * cj (b != b') (branch g w))

/-- The quarters are points of the curve. -/
theorem quarter_mem {w : ℂ} (hw : 0 ≤ w.im) (hn : ‖w‖ ≤ 1) (b b' : Bool) :
    quarter g w b b' ∈ carrier g := by
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · cases (b != b') <;> simp only [cj, cond_true, cond_false]
    · exact pair_ne_zero w
    · exact (pair_ne_zero w).imp (map_ne_zero _).2 (map_ne_zero _).2
  · have hs : sgn b' ^ 2 = 1 := by cases b' <;> simp [sgn]
    rw [mul_pow, hs, one_mul]
    cases (b != b') <;> simp only [cj, cond_true, cond_false]
    · exact branch_sq hw hn
    · rw [← map_pow, branch_sq hw hn, form_conj]

/-- Over the first axis the side of `y` does not matter. -/
theorem quarter_flip_y {x η : ℝ} (hη : 0 ≤ η) (h : 0 ≤ profile g x η) (h0 : η = 0)
    (b c b' : Bool) :
    quarter g (halfPoint g x η) b b' = quarter g (halfPoint g x η) c b' := by
  subst h0
  have hs : straight g x 0 = 0 := le_antisymm (straight_mem hη h).2 (straight_mem hη h).1
  obtain ⟨hx, -, -⟩ := (profile_nonneg_iff_le hη).1 h
  obtain ⟨hw, hn⟩ := halfPoint_mem hη h
  obtain ⟨Q, hQ, hf⟩ := form_axis (g := g) hx
  have hwx : halfPoint g x 0 = (x : ℂ) := Complex.ext rfl hs
  have hb := branch_sq (g := g) hw hn
  rw [hwx] at hb ⊢
  rw [hf] at hb
  have hY : conj (branch g (x : ℂ)) = branch g (x : ℂ) := by
    refine Complex.conj_eq_iff_im.2 ?_
    have hre := congrArg Complex.re hb
    have him := congrArg Complex.im hb
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    rcases mul_eq_zero.1 (show (branch g (x : ℂ)).re * (branch g (x : ℂ)).im = 0 by linarith) with
      hz | hz
    · rw [hz] at hre
      nlinarith [mul_nonneg hQ h]
    · exact hz
  have hcj : ∀ d : Bool, cj d (branch g (x : ℂ)) = branch g (x : ℂ) ∧
      cj d (2 * (x : ℂ)) = 2 * (x : ℂ) ∧ cj d (1 + (x : ℂ) ^ 2) = 1 + (x : ℂ) ^ 2 := by
    intro d; cases d <;> simp [cj, hY, map_ofNat]
  simp only [quarter, hcj]

/-- The relation that makes the sheet irrelevant on the boundary of the domain. -/
theorem enc_conj_neg_of_boundary {x η : ℝ} (hη : 0 ≤ η) (h : profile g x η = 0) :
    enc g (conj (2 * halfPoint g x η)) (conj (1 + halfPoint g x η ^ 2))
        (-conj (branch g (halfPoint g x η))) =
      enc g (2 * halfPoint g x η) (1 + halfPoint g x η ^ 2) (branch g (halfPoint g x η)) := by
  obtain ⟨hx, -, -⟩ := (profile_nonneg_iff_le hη).1 h.ge
  obtain ⟨hw, hn⟩ := halfPoint_mem hη h.ge
  have hb := branch_sq (g := g) hw hn
  have himag : ∀ {Y : ℂ} {P : ℝ}, P ≤ 0 → Y ^ 2 = (P : ℂ) → -conj Y = Y := by
    intro Y P hP hY
    have hre := congrArg Complex.re hY
    have him := congrArg Complex.im hY
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    have hz : Y.re = 0 := by
      rcases mul_eq_zero.1 (show Y.re * Y.im = 0 by linarith) with hz | hz
      · exact hz
      · rw [hz] at hre; nlinarith
    apply Complex.ext <;> simp [hz]
  rcases eq_low_or_eq_up hη h with he | he
  · have hwx : halfPoint g x η = (x : ℂ) :=
      Complex.ext rfl (by show straight g x η = _; rw [he, (straight_ends g x).1]; rfl)
    obtain ⟨Q, hQ, hf⟩ := form_axis (g := g) hx
    rw [hwx, hf] at hb
    rw [hwx, himag (mul_nonpos_of_nonneg_of_nonpos hQ (profile_axis_nonpos he h)) hb]
    simp [map_ofNat]
  · have hn1 : ‖halfPoint g x η‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      show √(x ^ 2 + straight g x η ^ 2) = 1
      rw [he, (straight_ends g x).2, up, Real.sq_sqrt (by linarith)]; simp
    set w := halfPoint g x η
    have hw0 : w ≠ 0 := fun e => by simp [e] at hn1
    obtain ⟨hq, P, hP, hf⟩ := form_arc (g := g) hn1
    set Y := branch g w / w ^ (g + 1) with hYdef
    have hY : branch g w = w ^ (g + 1) * Y := by rw [hYdef]; field_simp
    have hYsq : Y ^ 2 = (P : ℂ) := by
      rw [hYdef, div_pow, hb, hq, mul_comm 2 w, form_mul, hf, ← pow_mul, mul_comm (g + 1) 2,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hw0)]
    rw [hY, hq, mul_comm 2 w, map_mul, map_mul, map_mul, map_pow, ← mul_neg, himag hP hYsq,
      Complex.conj_ofReal, map_ofNat, enc_mul ((map_ne_zero _).2 hw0), enc_mul hw0]

/-- Over the boundary of the domain the sheet does not matter. -/
theorem quarter_flip_z {x η : ℝ} (hη : 0 ≤ η) (h : profile g x η = 0) (b b' c' : Bool) :
    quarter g (halfPoint g x η) b b' = quarter g (halfPoint g x η) b c' := by
  have h1 := enc_conj_neg_of_boundary hη h
  set w := halfPoint g x η
  have h2 : enc g (2 * w) (1 + w ^ 2) (-branch g w) =
      enc g (conj (2 * w)) (conj (1 + w ^ 2)) (conj (branch g w)) := by
    have hneg : ∀ p q Y : ℂ, enc g p q (-Y) =
        ((enc g p q Y).1, (enc g p q Y).2.1, (enc g p q Y).2.2.1, -(enc g p q Y).2.2.2.1,
          -(enc g p q Y).2.2.2.2) := fun p q Y => by simp [enc, neg_div]
    rw [hneg, ← h1, ← hneg, neg_neg]
  cases b <;> cases b' <;> cases c' <;> simp [quarter, cj, sgn] <;>
    first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact (by simpa using h1) |
      exact (by simpa using h1.symm) | exact (by simpa using h2) | exact (by simpa using h2.symm)

/-- A point of the standard surface gives a domain point of non-negative height. -/
theorem profile_abs (q : ↥(standard g)) :
    profile g ((q : EuclideanSpace ℝ (Fin 3)) 0) |(q : EuclideanSpace ℝ (Fin 3)) 1| =
      (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
  refine Eq.trans ?_ q.2.symm
  simp only [profile, sq_abs]

/-- The half point under a point of the standard surface. -/
def basePoint (q : ↥(standard g)) : ℂ :=
  halfPoint g ((q : EuclideanSpace ℝ (Fin 3)) 0) |(q : EuclideanSpace ℝ (Fin 3)) 1|

/-- The ambient image of a point of the standard surface. -/
def image (q : ↥(standard g)) : Ambient :=
  if 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 1 then
    (if 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 then quarter g (basePoint q) true true
      else quarter g (basePoint q) true false)
  else
    (if 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 then quarter g (basePoint q) false true
      else quarter g (basePoint q) false false)

/-- The image, with the signs in one formula. -/
theorem image_eq (q : ↥(standard g)) :
    image q = quarter g (basePoint q) (decide (0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 1))
      (decide (0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2)) := by
  unfold image
  split_ifs with h1 h2 h2 <;> simp [h1, h2]

/-- The image lies on the curve. -/
theorem image_mem (q : ↥(standard g)) : image q ∈ carrier g := by
  have hp : 0 ≤ profile g ((q : EuclideanSpace ℝ (Fin 3)) 0)
      |(q : EuclideanSpace ℝ (Fin 3)) 1| := profile_abs q ▸ sq_nonneg _
  obtain ⟨hw, hn⟩ := halfPoint_mem (abs_nonneg _) hp
  rw [image_eq]
  exact quarter_mem hw hn _ _

/-- The half point depends continuously on the point. -/
theorem continuous_basePoint : Continuous (basePoint (g := g)) := by
  have hx : Continuous fun q : ↥(standard g) => (q : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have hy : Continuous fun q : ↥(standard g) => |(q : EuclideanSpace ℝ (Fin 3)) 1| := by fun_prop
  have hL : Continuous (low g) := by unfold low hole; fun_prop
  have hU : Continuous up := by unfold up; fun_prop
  have hs : Continuous fun q : ↥(standard g) =>
      straight g ((q : EuclideanSpace ℝ (Fin 3)) 0) |(q : EuclideanSpace ℝ (Fin 3)) 1| := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hd : up ((q : EuclideanSpace ℝ (Fin 3)) 0) - low g ((q : EuclideanSpace ℝ (Fin 3)) 0) = 0
    · have hl0 : low g ((q : EuclideanSpace ℝ (Fin 3)) 0) = 0 := by
        by_contra hne
        exact absurd (sub_eq_zero.1 hd) (low_lt_up ((low_nonneg g _).lt_of_ne' hne)).ne'
      have hx1 : 1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 ≤ 0 :=
        Real.sqrt_eq_zero'.1 (by rw [hl0, sub_zero] at hd; exact hd)
      have hpos : ∀ i : Fin g, 0 < hole g i ((q : EuclideanSpace ℝ (Fin 3)) 0) 0 := fun i => by
        by_contra hn
        have := disc_pos_of_hole_nonpos (not_lt.1 hn)
        nlinarith
      have hev : ∀ᶠ p : ↥(standard g) in 𝓝 q,
          ∀ i : Fin g, 0 < hole g i ((p : EuclideanSpace ℝ (Fin 3)) 0) 0 := by
        refine eventually_all.2 fun i => ?_
        exact ((show Continuous fun p : ↥(standard g) =>
          hole g i ((p : EuclideanSpace ℝ (Fin 3)) 0) 0 by unfold hole; fun_prop).continuousAt).eventually
            (lt_mem_nhds (hpos i))
      refine hy.continuousAt.congr ?_
      filter_upwards [hev] with p hp
      rcases low_cases g ((p : EuclideanSpace ℝ (Fin 3)) 0) with ⟨h0, -⟩ | ⟨i, hi, -, -⟩
      · simp [straight, h0]
      · linarith [hp i]
    · exact hy.continuousAt.sub ((((hL.comp hx).mul ((hU.comp hx).sub hy)).continuousAt).div
        ((hU.comp hx).sub (hL.comp hx)).continuousAt hd)
  have : (basePoint (g := g)) = fun q : ↥(standard g) => Complex.equivRealProdCLM.symm
      ((q : EuclideanSpace ℝ (Fin 3)) 0,
        straight g ((q : EuclideanSpace ℝ (Fin 3)) 0) |(q : EuclideanSpace ℝ (Fin 3)) 1|) := by
    funext q; apply Complex.ext <;> simp [basePoint, halfPoint]
  rw [this]
  exact Complex.equivRealProdCLM.symm.continuous.comp (hx.prodMk hs)

/-- A quarter depends continuously on its half point. -/
theorem continuous_quarter (g : ℕ) (b b' : Bool) : Continuous fun w => quarter g w b b' := by
  have hb := continuous_branch g
  have hN : ∀ w : ℂ, Complex.normSq (cj (b != b') (2 * w)) +
      Complex.normSq (cj (b != b') (1 + w ^ 2)) ≠ 0 := fun w => by
    refine (normSq_add_pos ?_).ne'
    cases (b != b') <;> simp only [cj, cond_true, cond_false]
    · exact pair_ne_zero w
    · exact (pair_ne_zero w).imp (map_ne_zero _).2 (map_ne_zero _).2
  have hc : Continuous (cj (b != b')) := by
    cases (b != b') <;> unfold cj <;> simp only [cond_true, cond_false] <;> fun_prop
  have hNc := fun w => Complex.ofReal_ne_zero.2 (hN w)
  unfold quarter enc
  exact Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) hNc)
    (Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) hN)
      (Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) hN)
        (Continuous.prodMk
          (Continuous.div₀ (by fun_prop) (by fun_prop) fun w => pow_ne_zero _ (hNc w))
          (Continuous.div₀ (by fun_prop) (by fun_prop) fun w => pow_ne_zero _ (hNc w)))))

/-- The image depends continuously on the point. -/
theorem continuous_image : Continuous (image (g := g)) := by
  have hy : Continuous fun q : ↥(standard g) => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  have hz : Continuous fun q : ↥(standard g) => (q : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
  have hq : ∀ b b', Continuous fun q : ↥(standard g) => quarter g (basePoint q) b b' :=
    fun b b' => (continuous_quarter g b b').comp continuous_basePoint
  have hin : ∀ b, Continuous fun q : ↥(standard g) =>
      if 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 then quarter g (basePoint q) b true
        else quarter g (basePoint q) b false := by
    intro b
    refine Continuous.if (fun q hq' => ?_) (hq _ _) (hq _ _)
    have h0 := (frontier_le_subset_eq continuous_const hz) hq'
    refine quarter_flip_z (abs_nonneg _) ?_ _ _ _
    rw [profile_abs]
    simp [show (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 from h0.symm]
  refine Continuous.if (fun q hq' => ?_) (hin true) (hin false)
  have h0 : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 :=
    ((frontier_le_subset_eq continuous_const hy) hq').symm
  have hp := (profile_abs q).ge.trans' (sq_nonneg _)
  split_ifs <;> exact quarter_flip_y (abs_nonneg _) hp (by simp [h0]) _ _ _

/-- Equal points have proportional weighted coordinates. -/
theorem exists_scale {p q Y p' q' Y' : ℂ} (h : p ≠ 0 ∨ q ≠ 0) (h' : p' ≠ 0 ∨ q' ≠ 0)
    (hY : Y ^ 2 = form g p q) (e : enc g p q Y = enc g p' q' Y') :
    ∃ l : ℂ, l ≠ 0 ∧ p = l * p' ∧ q = l * q' ∧ Y = l ^ (g + 1) * Y' := by
  let r : Curve g := ⟨enc g p q Y, p, q, Y, h, hY, rfl⟩
  obtain ⟨hf, ht, hcf, hct⟩ := coords_of_eq_enc (r := r) h rfl
  obtain ⟨hf', ht', hcf', hct'⟩ := coords_of_eq_enc (r := r) h' e
  by_cases hq : q = 0
  · have hp := h.resolve_right (fun hn => hn hq)
    have hp' := ht'.1 (ht.2 hp)
    have hq' : q' = 0 := by
      by_contra hn; exact hf.1 (hf'.2 hn) hq
    have e2 := congrArg Prod.snd ((hct hp).symm.trans (hct' hp'))
    simp only at e2
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp')] at e2
    refine ⟨p / p', div_ne_zero hp hp', by field_simp, by simp [hq, hq'], ?_⟩
    rw [div_pow]; field_simp; linear_combination e2
  · have hq' := hf'.1 (hf.2 hq)
    have e1 := congrArg Prod.fst ((hcf hq).symm.trans (hcf' hq'))
    have e2 := congrArg Prod.snd ((hcf hq).symm.trans (hcf' hq'))
    simp only at e1 e2
    rw [div_eq_div_iff hq hq'] at e1
    rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq')] at e2
    refine ⟨q / q', div_ne_zero hq hq', by field_simp; linear_combination e1, by field_simp, ?_⟩
    rw [div_pow]; field_simp; linear_combination e2

/-- A quarter determines its half point. -/
theorem quarter_injective {w w' : ℂ} (hw : 0 ≤ w.im) (hw' : 0 ≤ w'.im) (hn : ‖w‖ ≤ 1)
    (hn' : ‖w'‖ ≤ 1) {b b' c c' : Bool} (e : quarter g w b b' = quarter g w' c c') :
    w = w' ∧ ((b != b') ≠ (c != c') → w.im = 0 ∨ ‖w‖ = 1) := by
  have hne : ∀ (d : Bool) (v : ℂ), cj d (2 * v) ≠ 0 ∨ cj d (1 + v ^ 2) ≠ 0 := fun d v => by
    cases d <;> simp only [cj, cond_true, cond_false]
    · exact pair_ne_zero v
    · exact (pair_ne_zero v).imp (map_ne_zero _).2 (map_ne_zero _).2
  obtain ⟨-, -, -, -, hY, -⟩ := quarter_mem (g := g) hw hn b b'
  have hsq : (sgn b' * cj (b != b') (branch g w)) ^ 2 =
      form g (cj (b != b') (2 * w)) (cj (b != b') (1 + w ^ 2)) := by
    have hs : sgn b' ^ 2 = 1 := by cases b' <;> simp [sgn]
    rw [mul_pow, hs, one_mul]
    cases (b != b') <;> simp only [cj, cond_true, cond_false]
    · exact branch_sq hw hn
    · rw [← map_pow, branch_sq hw hn, form_conj]
  obtain ⟨l, -, hp, hq, -⟩ := exists_scale (hne _ w) (hne _ w') hsq e
  set W := cj (b != b') w with hW
  set W' := cj (c != c') w' with hW'
  have e1 : cj (b != b') (2 * w) = 2 * W ∧ cj (b != b') (1 + w ^ 2) = 1 + W ^ 2 := by
    rw [hW]; cases (b != b') <;> simp [cj, map_ofNat]
  have e2 : cj (c != c') (2 * w') = 2 * W' ∧ cj (c != c') (1 + w' ^ 2) = 1 + W' ^ 2 := by
    rw [hW']; cases (c != c') <;> simp [cj, map_ofNat]
  rw [e1.1, e2.1] at hp
  rw [e1.2, e2.2] at hq
  have hcross : (W - W') * (1 - W * W') = 0 := by
    linear_combination (1 + W' ^ 2) / 2 * hp - W' * hq
  have hrel : W = W' ∨ (W' = conj W ∧ ‖w‖ = 1) := by
    rcases mul_eq_zero.1 hcross with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · right
      have hWW : W * W' = 1 := (sub_eq_zero.1 h).symm
      have hnW : ‖W‖ = ‖w‖ := by rw [hW]; cases (b != b') <;> simp [cj]
      have hnW' : ‖W'‖ = ‖w'‖ := by rw [hW']; cases (c != c') <;> simp [cj]
      have h1 := congrArg norm hWW
      rw [norm_mul, hnW, hnW', norm_one] at h1
      have hw1 : ‖w‖ = 1 := le_antisymm hn (by nlinarith [norm_nonneg w])
      refine ⟨mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hWW) ?_, hw1⟩
      rw [hWW, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnW, hw1]
      simp
  have hconj : ∀ {u v : ℂ}, 0 ≤ u.im → 0 ≤ v.im → v = conj u → v = u ∧ u.im = 0 := by
    intro u v hu hv huv
    have h0 : u.im = 0 := by
      have := congrArg Complex.im huv
      simp at this; linarith
    exact ⟨huv.trans (Complex.conj_eq_iff_im.2 h0), h0⟩
  rcases hrel with hr | ⟨hr, hn1⟩
  · rw [hW, hW'] at hr
    revert hr
    cases (b != b') <;> cases (c != c') <;> simp only [cj, cond_true, cond_false] <;> intro hr
    · exact ⟨hr, fun h => absurd rfl h⟩
    · obtain ⟨h1, h2⟩ := hconj hw' hw hr
      exact ⟨h1, fun _ => Or.inl (h1 ▸ h2)⟩
    · obtain ⟨h1, h2⟩ := hconj hw hw' hr.symm
      exact ⟨h1.symm, fun _ => Or.inl h2⟩
    · exact ⟨(RingHom.injective _) hr, fun h => absurd rfl h⟩
  · rw [hW, hW'] at hr
    refine ⟨?_, fun _ => Or.inr hn1⟩
    revert hr
    cases (b != b') <;> cases (c != c') <;>
      simp only [cj, cond_true, cond_false, Complex.conj_conj] <;> intro hr
    · exact (hconj hw hw' hr).1.symm
    · exact ((RingHom.injective _) hr).symm
    · exact hr.symm
    · exact (hconj hw hw' ((RingHom.injective (starRingEnd ℂ))
        (hr.trans (Complex.conj_conj w).symm))).1.symm

/-- The branch vanishes only at the ends of the axis segments. -/
theorem branch_eq_zero {x η : ℝ} (hη : 0 ≤ η) (h : 0 ≤ profile g x η)
    (h0 : branch g (halfPoint g x η) = 0) : η = 0 ∧ profile g x η = 0 := by
  obtain ⟨hw, hn⟩ := halfPoint_mem hη h
  obtain ⟨hx, hl, hu⟩ := (profile_nonneg_iff_le hη).1 h
  have hb := branch_sq (g := g) hw hn
  rw [h0, zero_pow two_ne_zero, form] at hb
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 (neg_eq_zero.1 hb.symm)
  set e := axisPoint g j
  have he := abs_axisPoint_le_one j
  have hfac : (halfPoint g x η - e) * (1 - halfPoint g x η * e) = 0 := by
    have hpos : (1 : ℂ) + (e : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + e ^ 2).ne'
    have h2 : (2 * halfPoint g x η - root g j * (1 + halfPoint g x η ^ 2)) * (1 + (e : ℂ) ^ 2) =
        2 * ((halfPoint g x η - e) * (1 - halfPoint g x η * e)) := by
      have hpos' : (1 : ℂ) + (axisPoint g j : ℂ) ^ 2 ≠ 0 := hpos
      simp only [root, e]
      push_cast
      field_simp
      ring
    rw [hj, zero_mul] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left two_ne_zero
  have hwe : halfPoint g x η = (e : ℂ) := by
    rcases mul_eq_zero.1 hfac with h1 | h1
    · exact sub_eq_zero.1 h1
    · have h2 : halfPoint g x η * e = 1 := (sub_eq_zero.1 h1).symm
      have h3 := congrArg norm h2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one] at h3
      have he1 : |e| = 1 := le_antisymm he (by
        nlinarith [norm_nonneg (halfPoint g x η), abs_nonneg e,
          mul_le_mul_of_nonneg_right hn (abs_nonneg e)])
      have he2 : (e : ℂ) * e = 1 := by exact_mod_cast by rw [← abs_mul_abs_self, he1, one_mul]
      exact mul_right_cancel₀ (fun h => by simp [h] at he2) (h2.trans he2.symm)
  have hxe : x = e := congrArg Complex.re hwe
  have hs : straight g x η = 0 := congrArg Complex.im hwe
  have hprod : profile g x 0 = 0 := by
    obtain ⟨Q, -, -⟩ := form_axis (g := g) hx
    rw [profile_eq_zero_iff]
    rcases hje : j with ⟨s, _ | i⟩
    · left
      rw [hxe, show e = axisPoint g j from rfl, hje]
      fin_cases s <;> norm_num [axisPoint]
    · right
      refine ⟨i, ?_⟩
      rw [hxe, show e = axisPoint g j from rfl, hje]
      fin_cases s <;> simp [axisPoint, hole]
  have hl0 : low g x = 0 := by
    rcases low_cases g x with ⟨h1, -⟩ | ⟨i, hi, -, -⟩
    · exact h1
    · exact absurd ((profile_nonneg_iff.1 hprod.ge).2 i) hi.not_ge
  have hη0 : η = 0 := by simpa [straight, hl0] using hs
  exact ⟨hη0, hη0 ▸ hprod⟩

/-- The image map is injective. -/
theorem image_injective : Function.Injective (image (g := g)) := by
  intro p q e
  set x := (p : EuclideanSpace ℝ (Fin 3)) 0 with hxdef
  set y := (p : EuclideanSpace ℝ (Fin 3)) 1 with hydef
  set z := (p : EuclideanSpace ℝ (Fin 3)) 2 with hzdef
  set x' := (q : EuclideanSpace ℝ (Fin 3)) 0
  set y' := (q : EuclideanSpace ℝ (Fin 3)) 1
  set z' := (q : EuclideanSpace ℝ (Fin 3)) 2
  have hp : 0 ≤ profile g x |y| := profile_abs p ▸ sq_nonneg _
  have hq : 0 ≤ profile g x' |y'| := profile_abs q ▸ sq_nonneg _
  rw [image_eq, image_eq] at e
  obtain ⟨hw, hc⟩ := quarter_injective (halfPoint_mem (abs_nonneg _) hp).1
    (halfPoint_mem (abs_nonneg _) hq).1 (halfPoint_mem (abs_nonneg _) hp).2
    (halfPoint_mem (abs_nonneg _) hq).2 e
  have hx : x = x' := congrArg Complex.re hw
  have hy : |y| = |y'| := by
    refine straight_injective (g := g) (x := x) ?_
    exact (congrArg Complex.im hw).trans (by rw [hx]; rfl)
  have hz : |z| = |z'| := by
    refine (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).1 ?_
    rw [sq_abs, sq_abs, ← profile_abs p, ← profile_abs q]
    show profile g x |y| = profile g x' |y'|
    rw [hx, hy]
  have hwb : basePoint p = basePoint q := hw
  rw [← hwb] at e
  set b := decide (0 ≤ y)
  set b' := decide (0 ≤ z)
  set c := decide (0 ≤ y')
  set c' := decide (0 ≤ z')
  have hY0 : |y| ≠ 0 ∨ z ≠ 0 → branch g (basePoint p) ≠ 0 := fun hor h0 => by
    obtain ⟨h1, h2⟩ := branch_eq_zero (abs_nonneg _) hp h0
    rcases hor with h | h
    · exact h h1
    · exact h (pow_eq_zero_iff two_ne_zero |>.1 ((profile_abs p).symm.trans h2))
  have hsheets : branch g (basePoint p) ≠ 0 →
      ∀ (d : Bool) (s t : Bool), enc g (cj d (2 * basePoint p)) (cj d (1 + basePoint p ^ 2))
        (sgn s * cj d (branch g (basePoint p))) = enc g (cj d (2 * basePoint p))
        (cj d (1 + basePoint p ^ 2)) (sgn t * cj d (branch g (basePoint p))) → s = t := by
    intro hY d s t hst
    obtain ⟨hwm, hnm⟩ := halfPoint_mem (abs_nonneg _) hp
    have hne : cj d (2 * basePoint p) ≠ 0 ∨ cj d (1 + basePoint p ^ 2) ≠ 0 := by
      cases d <;> simp only [cj, cond_true, cond_false]
      · exact pair_ne_zero _
      · exact (pair_ne_zero _).imp (map_ne_zero _).2 (map_ne_zero _).2
    have hsq : (sgn s * cj d (branch g (basePoint p))) ^ 2 =
        form g (cj d (2 * basePoint p)) (cj d (1 + basePoint p ^ 2)) := by
      have hs : sgn s ^ 2 = 1 := by cases s <;> simp [sgn]
      rw [mul_pow, hs, one_mul]
      cases d <;> simp only [cj, cond_true, cond_false]
      · exact branch_sq hwm hnm
      · rw [← map_pow, show branch g (basePoint p) ^ 2 = _ from branch_sq hwm hnm, form_conj]
    obtain ⟨l, -, h1, h2, h3⟩ := exists_scale hne hne hsq hst
    have hl : l = 1 := by
      rcases hne with h | h
      · exact (mul_eq_right₀ h).1 h1.symm
      · exact (mul_eq_right₀ h).1 h2.symm
    have hcY : cj d (branch g (basePoint p)) ≠ 0 := by
      cases d <;> simp only [cj, cond_true, cond_false] <;> simp [hY]
    rw [hl, one_pow, one_mul] at h3
    have := mul_right_cancel₀ hcY h3
    cases s <;> cases t <;> first | rfl | (simp [sgn] at this; norm_num at this)
  suffices h : (y = y' ∧ z = z') by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    exacts [hx, h.1, h.2]
  have habs : ∀ {u v : ℝ}, |u| = |v| → (u ≠ 0 → decide (0 ≤ u) = decide (0 ≤ v)) → u = v := by
    intro u v huv hd
    by_cases hu : u = 0
    · rw [hu, abs_zero] at huv
      rw [hu, abs_eq_zero.1 huv.symm]
    · have := hd hu
      rw [decide_eq_decide] at this
      rcases abs_eq_abs.1 huv with h | h
      · exact h
      · exfalso
        rcases lt_or_gt_of_ne hu with hlt | hgt
        · exact hlt.not_ge (this.2 (by linarith))
        · exact absurd (this.1 hgt.le) (by linarith)
  by_cases hy0 : y = 0
  · refine ⟨habs hy (fun h => absurd hy0 h), habs hz fun hz0 => ?_⟩
    have e' := ((quarter_flip_y (abs_nonneg _) hp (by simp [hy0]) b' b b').trans e).trans
      (quarter_flip_y (abs_nonneg _) hp (by simp [hy0]) c c' c')
    simp only [quarter, bne_self_eq_false] at e'
    exact hsheets (hY0 (Or.inr hz0)) false _ _ e'
  by_cases hz0 : z = 0
  · refine ⟨habs hy fun _ => ?_, habs hz (fun h => absurd hz0 h)⟩
    have hp0 : profile g x |y| = 0 := (profile_abs p).trans ((pow_eq_zero_iff two_ne_zero).2 hz0)
    have e' := ((quarter_flip_z (abs_nonneg _) hp0 b b b').trans e).trans
      (quarter_flip_z (abs_nonneg _) hp0 c c' c)
    simp only [quarter, bne_self_eq_false] at e'
    exact hsheets (hY0 (Or.inl (by simpa using hy0))) false _ _ e'
  have hbb : (b != b') = (c != c') := by
    by_contra hne
    rcases hc hne with h | h
    · have hs : straight g x |y| = 0 := h
      have h' := straight_injective (hs.trans (straight_ends g x).1.symm)
      rcases low_cases g x with ⟨hl0, -⟩ | ⟨i, -, hsq, -⟩
      · exact hy0 (abs_eq_zero.1 (h'.trans hl0))
      · refine hz0 (pow_eq_zero_iff two_ne_zero |>.1 ((profile_abs p).symm.trans ?_))
        show profile g x |y| = 0
        exact profile_eq_zero_iff.2 (Or.inr ⟨i, by rw [hole_eq_add, h', hsq]; ring⟩)
    · have hsm := straight_mem (abs_nonneg _) hp
      obtain ⟨hu, -⟩ := profile_nonneg_iff.1 hp
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at h
      have hsq : x ^ 2 + straight g x |y| ^ 2 = 1 := h
      refine hz0 (pow_eq_zero_iff two_ne_zero |>.1 ((profile_abs p).symm.trans ?_))
      show profile g x |y| = 0
      exact profile_eq_zero_iff.2
        (Or.inl (by nlinarith [pow_le_pow_left₀ hsm.1 hsm.2 2]))
  have hs' : b' = c' := by
    simp only [quarter, ← hbb] at e
    exact hsheets (hY0 (Or.inr hz0)) _ _ _ e
  have hb : b = c := by
    revert hbb; rw [hs']
    cases b <;> cases c <;> cases c' <;> simp
  exact ⟨habs hy fun _ => hb, habs hz fun _ => hs'⟩

/-- Every ratio is `2 W : 1 + W²` for some `W` in the closed disc. -/
theorem exists_disc_param {p q : ℂ} (h : p ≠ 0 ∨ q ≠ 0) :
    ∃ W l : ℂ, ‖W‖ ≤ 1 ∧ l ≠ 0 ∧ 2 * W = l * p ∧ 1 + W ^ 2 = l * q := by
  by_cases hp : p = 0
  · have hq := h.resolve_left fun hn => hn hp
    exact ⟨0, q⁻¹, by simp, inv_ne_zero hq, by simp [hp], by simp [hq]⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = q ^ 2 - p ^ 2 := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  obtain ⟨W, hW, heq⟩ : ∃ W : ℂ, ‖W‖ ≤ 1 ∧ p * W ^ 2 - 2 * q * W + p = 0 := by
    have h1 : p * ((q + s) / p) ^ 2 - 2 * q * ((q + s) / p) + p = 0 := by
      field_simp; linear_combination hs
    have h2 : p * ((q - s) / p) ^ 2 - 2 * q * ((q - s) / p) + p = 0 := by
      field_simp; linear_combination hs
    rcases le_total ‖(q + s) / p‖ 1 with hle | hge
    · exact ⟨_, hle, h1⟩
    · refine ⟨_, ?_, h2⟩
      have hprod : ((q + s) / p) * ((q - s) / p) = 1 := by
        field_simp; linear_combination -hs
      have := congrArg norm hprod
      rw [norm_mul, norm_one] at this
      nlinarith [norm_nonneg ((q - s) / p)]
  have hW0 : W ≠ 0 := fun h0 => hp (by simpa [h0] using heq)
  refine ⟨W, 2 * W / p, hW, div_ne_zero (mul_ne_zero two_ne_zero hW0) hp, by field_simp, ?_⟩
  field_simp
  linear_combination heq

/-- Every half disc point comes from the domain. -/
theorem exists_height {w : ℂ} (hw : 0 ≤ w.im) (hn : ‖w‖ ≤ 1) :
    ∃ η, 0 ≤ η ∧ 0 ≤ profile g w.re η ∧ halfPoint g w.re η = w := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one] at hn
  have hx : w.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.im]
  have hwU : w.im ≤ up w.re := Real.le_sqrt_of_sq_le (by linarith)
  rcases (low_nonneg g w.re).eq_or_lt with h0 | h0
  · exact ⟨w.im, hw, (profile_nonneg_iff_le hw).2 ⟨hx, h0 ▸ hw, hwU⟩,
      Complex.ext rfl (by simp [halfPoint, straight, ← h0])⟩
  · have hd : 0 < up w.re - low g w.re := by linarith [low_lt_up h0]
    have hU : 0 < up w.re := by linarith
    set η := low g w.re + w.im * (up w.re - low g w.re) / up w.re with hη
    have h1 : low g w.re ≤ η := by
      have : 0 ≤ w.im * (up w.re - low g w.re) / up w.re := by positivity
      linarith
    have h2 : η ≤ up w.re := by
      have : w.im * (up w.re - low g w.re) / up w.re ≤ up w.re - low g w.re := by
        rw [div_le_iff₀ hU]; nlinarith
      linarith
    refine ⟨η, h0.le.trans h1, (profile_nonneg_iff_le (h0.le.trans h1)).2 ⟨hx, h1, h2⟩,
      Complex.ext rfl ?_⟩
    show straight g w.re η = w.im
    rw [straight, hη]
    field_simp
    ring

/-- The image map is onto the curve. -/
theorem image_surjective {r : Ambient} (hr : r ∈ carrier g) :
    ∃ q : ↥(standard g), image q = r := by
  obtain ⟨p, q, Y, hpq, hY, rfl⟩ := hr
  obtain ⟨W, l, hW, hl, hp, hq⟩ := exists_disc_param hpq
  obtain ⟨d, w, hw, hWw⟩ : ∃ (d : Bool) (w : ℂ), 0 ≤ w.im ∧ cj d w = W := by
    rcases le_total 0 W.im with h | h
    · exact ⟨false, W, h, rfl⟩
    · exact ⟨true, conj W, by simpa using h, by simp [cj]⟩
  have hn : ‖w‖ ≤ 1 := by
    rw [← hWw] at hW; cases d <;> simpa [cj] using hW
  have hsq : cj d (branch g w) ^ 2 = (l ^ (g + 1) * Y) ^ 2 := by
    rw [mul_pow, hY, ← pow_mul, mul_comm (g + 1) 2, ← form_mul, ← hp, ← hq, ← hWw]
    cases d <;> simp only [cj, cond_true, cond_false]
    · exact branch_sq hw hn
    · rw [← map_pow, branch_sq hw hn, ← form_conj]; simp [map_ofNat]
  obtain ⟨s, hs⟩ : ∃ s : Bool, sgn s * cj d (branch g w) = l ^ (g + 1) * Y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact ⟨true, by simp [sgn, h]⟩
    · exact ⟨false, by simp [sgn, h]⟩
  obtain ⟨η, hη, hprof, hhalf⟩ := exists_height (g := g) hw hn
  set b : Bool := d != s
  set z : ℝ := (bif s then 1 else -1) * √(profile g w.re η)
  set y : ℝ := (bif b then 1 else -1) * η
  have hy2 : y ^ 2 = η ^ 2 := by simp only [y]; cases b <;> simp
  have hz2 : z ^ 2 = profile g w.re η := by
    simp only [z]; cases s <;> simp [Real.sq_sqrt hprof]
  have hmem : !₂[w.re, y, z] ∈ standard g := by
    show z ^ 2 = _
    rw [hz2]
    simp [profile, hy2]
  refine ⟨⟨_, hmem⟩, ?_⟩
  have hyabs : |y| = η := by simp only [y]; cases b <;> simp [abs_of_nonneg hη]
  have hbase : basePoint (⟨_, hmem⟩ : ↥(standard g)) = w := by
    simp only [basePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hyabs, hhalf]
  have hbd : (b != s) = d := by simp only [b]; cases d <;> cases s <;> rfl
  have hgoal : quarter g w b s = enc g p q Y := by
    rw [quarter, hbd, hs]
    have e1 : cj d (2 * w) = l * p := by
      rw [← hp, ← hWw]; cases d <;> simp [cj, map_ofNat]
    have e2 : cj d (1 + w ^ 2) = l * q := by
      rw [← hq, ← hWw]; cases d <;> simp [cj]
    rw [e1, e2, enc_mul hl]
  rw [image_eq, hbase, ← hgoal]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_zero]
  suffices key : quarter g (halfPoint g w.re η) (decide (0 ≤ y)) (decide (0 ≤ z)) =
      quarter g (halfPoint g w.re η) b s by rwa [hhalf] at key
  refine (?_ : _ = quarter g (halfPoint g w.re η) b (decide (0 ≤ z))).trans ?_
  · by_cases h0 : η = 0
    · exact quarter_flip_y hη hprof h0 _ _ _
    · congr 1
      simp only [y]
      rcases Bool.eq_false_or_eq_true b with hb | hb <;>
        simp [hb, hη, lt_of_le_of_ne hη (Ne.symm h0)]
  · by_cases h0 : profile g w.re η = 0
    · exact quarter_flip_z hη h0 _ _ _
    · have : 0 < √(profile g w.re η) := Real.sqrt_pos.2 (hprof.lt_of_ne' h0)
      congr 1
      simp only [z]
      cases s <;> simp [this, this.le]

/-- **The hyperelliptic model is the standard surface.** -/
theorem exists_homeomorph_standard (g : ℕ) : Nonempty (↥(standard g) ≃ₜ Curve g) := by
  have hc : CompactSpace ↥(standard g) :=
    isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)
  let F : ↥(standard g) → Curve g := fun q => ⟨image q, image_mem q⟩
  have hF : Continuous F := Continuous.subtype_mk continuous_image _
  have hb : Function.Bijective F := by
    refine ⟨fun p q h => image_injective (congrArg val h), fun r => ?_⟩
    obtain ⟨q, hq⟩ := image_surjective r.2
    exact ⟨q, val_injective hq⟩
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb)⟩

/-- The hyperelliptic model has type `(g, 0, 0)`. -/
theorem isOfType (g : ℕ) : Surface.IsOfType (Curve g) g 0 0 :=
  isOfType_of_homeomorph_standard (exists_homeomorph_standard g).some.symm

instance : CompactSpace (Curve g) :=
  have : CompactSpace ↥(standard g) :=
    isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)
  (exists_homeomorph_standard g).some.compactSpace

instance : ConnectedSpace (Curve g) :=
  have : ConnectedSpace ↥(standard g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  (exists_homeomorph_standard g).some.surjective.connectedSpace
    (exists_homeomorph_standard g).some.continuous

end FloerAnalysis.Diag.Hyperelliptic

end
