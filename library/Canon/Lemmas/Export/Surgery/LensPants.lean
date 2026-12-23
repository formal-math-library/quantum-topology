/-
A pair of pants in a periodic strip outside a lens.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The pair of pants outside a lens

A lens in one period of a strip is the inside of a loop that crosses no vertical line more than
twice.  Outside the lenses the strip, up to the period, is a disc with two holes.

## Main results

* `Export.exists_lensPants`: the pair of pants in a surface.
* `Export.exists_slidePants`: the lens is the inside of the loop of a slide.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology
open scoped Real

noncomputable section

namespace Export

/-! ### Points outside a gap -/

/-- The point that is the part `m` of the way from an end `p` or `q` to the near side of the gap
between `lo` and `hi`. -/
def gapPoint (p lo hi q m : ℝ) : Bool → ℝ
  | false => m * lo + (1 - m) * p
  | true => m * hi + (1 - m) * q

variable {p lo hi q m m' t : ℝ} {ε ε' : Bool}

theorem gapPoint_mem (h₁ : p < lo) (h₃ : hi < q) (hm : m ∈ Icc (0 : ℝ) 1) :
    gapPoint p lo hi q m ε ∈ Icc p lo ∪ Icc hi q := by
  obtain ⟨h0, h1⟩ := hm
  cases ε <;> simp only [gapPoint]
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

theorem exists_gapPoint (h₁ : p < lo) (h₃ : hi < q) (ht : t ∈ Icc p lo ∪ Icc hi q) :
    ∃ m ∈ Icc (0 : ℝ) 1, ∃ ε, gapPoint p lo hi q m ε = t := by
  rcases ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨(t - p) / (lo - p), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, false, ?_⟩
    have : lo - p ≠ 0 := by linarith
    simp only [gapPoint]
    field_simp
    ring
  · refine ⟨(q - t) / (q - hi), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, true, ?_⟩
    have : q - hi ≠ 0 := by linarith
    simp only [gapPoint]
    field_simp
    ring

/-- Two of the points agree only if they are the same, or the two sides of an empty gap. -/
theorem gapPoint_eq_iff (h₁ : p < lo) (h₂ : lo ≤ hi) (h₃ : hi < q) (hm : m ∈ Icc (0 : ℝ) 1)
    (hm' : m' ∈ Icc (0 : ℝ) 1) :
    gapPoint p lo hi q m ε = gapPoint p lo hi q m' ε' ↔
      m = m' ∧ (ε = ε' ∨ m = 1 ∧ lo = hi) := by
  have key : ∀ {m m' : ℝ}, m ∈ Icc (0 : ℝ) 1 → m' ∈ Icc (0 : ℝ) 1 →
      m * lo + (1 - m) * p = m' * hi + (1 - m') * q → m = 1 ∧ m' = 1 ∧ lo = hi := by
    rintro m m' ⟨h0, h1⟩ ⟨h0', h1'⟩ h
    have e1 : (1 - m) * (lo - p) = 0 := by nlinarith
    have e2 : (1 - m') * (q - hi) = 0 := by nlinarith
    have e3 : m = 1 := by
      rcases mul_eq_zero.1 e1 with h | h <;> linarith
    have e4 : m' = 1 := by
      rcases mul_eq_zero.1 e2 with h | h <;> linarith
    subst e3 e4
    exact ⟨rfl, rfl, by linarith⟩
  constructor
  · intro h
    cases ε <;> cases ε' <;> simp only [gapPoint] at h
    · refine ⟨?_, Or.inl rfl⟩
      have : (m - m') * (lo - p) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    · obtain ⟨e, e', he⟩ := key hm hm' h
      exact ⟨e.trans e'.symm, Or.inr ⟨e, he⟩⟩
    · obtain ⟨e', e, he⟩ := key hm' hm h.symm
      exact ⟨e.trans e'.symm, Or.inr ⟨e, he⟩⟩
    · refine ⟨?_, Or.inl rfl⟩
      have : (m - m') * (q - hi) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
  · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
    · rfl
    · cases ε <;> cases ε' <;> simp [gapPoint]

/-! ### The rays of the disc -/

/-- The place of `x` in the lens about `1 / 2` with half width `a`, from `-1` to `1`. -/
def place (a x : ℝ) : ℝ := max (-1) (min 1 ((x - 1 / 2) / a))

/-- The angle of the ray for `x`, which meets the round hole when `x` is in the lens. -/
def rayAngle (a x : ℝ) : ℝ :=
  Real.arcsin (place a x / 4) +
    (π - Real.arcsin (1 / 4)) / (1 / 2 - a) * (x - 1 / 2 - a * place a x)

variable {a x x' : ℝ}

theorem place_mem (a x : ℝ) : place a x ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem place_of_abs_le (ha : 0 < a) (hx : |x - 1 / 2| ≤ a) : a * place a x = x - 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [place, min_eq_right ((div_le_one ha).2 h2), max_eq_right ((le_div_iff₀ ha).2 (by linarith)),
    mul_div_cancel₀ _ ha.ne']

theorem place_of_ge (ha : 0 < a) (hx : a ≤ x - 1 / 2) : place a x = 1 := by
  rw [place, min_eq_left ((one_le_div ha).2 hx), max_eq_right (by norm_num)]

theorem place_of_le (ha : 0 < a) (hx : x - 1 / 2 ≤ -a) : place a x = -1 := by
  rw [place, max_eq_left]
  exact (min_le_right _ _).trans ((div_le_iff₀ ha).2 (by linarith))

theorem place_sub (ha : 0 < a) (h : x ≤ x') :
    place a x ≤ place a x' ∧ a * (place a x' - place a x) ≤ x' - x := by
  have hd : a * ((x' - 1 / 2) / a - (x - 1 / 2) / a) = x' - x := by field_simp; ring
  have hm : (x - 1 / 2) / a ≤ (x' - 1 / 2) / a := div_le_div_of_nonneg_right (by linarith) ha.le
  refine ⟨max_le_max le_rfl (min_le_min le_rfl hm), ?_⟩
  rw [← hd]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  simp only [place, max_def, min_def]
  split_ifs <;> linarith

theorem arcsin_quarter_mem : Real.arcsin (1 / 4) ∈ Ioo 0 (π / 2) :=
  ⟨Real.arcsin_pos.2 (by norm_num), Real.arcsin_lt_pi_div_two.2 (by norm_num)⟩

theorem strictMono_rayAngle (ha : 0 < a) (ha' : a < 1 / 2) : StrictMono (rayAngle a) := by
  intro x x' h
  obtain ⟨h1, h2⟩ := place_sub ha h.le
  have hM : 0 < (π - Real.arcsin (1 / 4)) / (1 / 2 - a) :=
    div_pos (by linarith [arcsin_quarter_mem.2, Real.pi_pos]) (by linarith)
  obtain ⟨l1, l2⟩ := place_mem a x
  obtain ⟨l1', l2'⟩ := place_mem a x'
  rcases h1.eq_or_lt with h3 | h3
  · rw [rayAngle, rayAngle, h3]
    nlinarith
  · have := Real.strictMonoOn_arcsin (a := place a x / 4) (b := place a x' / 4)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [rayAngle, rayAngle]
    nlinarith

theorem rayAngle_one (ha : 0 < a) (ha' : a < 1 / 2) : rayAngle a 1 = π := by
  have : 1 / 2 - a ≠ 0 := by linarith
  rw [rayAngle, place_of_ge ha (by linarith), show (1 : ℝ) - 1 / 2 - a * 1 = 1 / 2 - a by ring,
    div_mul_cancel₀ _ this]
  ring

theorem rayAngle_zero (ha : 0 < a) (ha' : a < 1 / 2) : rayAngle a 0 = -π := by
  have : 1 / 2 - a ≠ 0 := by linarith
  rw [rayAngle, place_of_le ha (by linarith), neg_div, Real.arcsin_neg,
    show (0 : ℝ) - 1 / 2 - a * -1 = -(1 / 2 - a) by ring, mul_neg, div_mul_cancel₀ _ this]
  ring

/-- Two points of the period that differ by an integer are equal or its two ends. -/
theorem exists_int_iff (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    (∃ n : ℤ, x' = x + n) ↔ x' = x ∨ x = 0 ∧ x' = 1 ∨ x = 1 ∧ x' = 0 := by
  obtain ⟨h0, h1⟩ := hx
  obtain ⟨h0', h1'⟩ := hx'
  constructor
  · rintro ⟨n, rfl⟩
    have hn : (n : ℝ) < 2 := by linarith
    have hn' : (-2 : ℝ) < n := by linarith
    have h2 : n < 2 := by exact_mod_cast hn
    have h3 : -2 < n := by exact_mod_cast hn'
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · push_cast at *
      exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inl (by simp)
    · push_cast at *
      exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩]

theorem place_sq_eq (ha : 0 < a) (ha' : a < 1 / 2) (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (h : ∃ n : ℤ, x' = x + n) : place a x ^ 2 = place a x' ^ 2 := by
  have h0 : place a 0 = -1 := place_of_le ha (by linarith)
  have h1 : place a 1 = 1 := place_of_ge ha (by linarith)
  rcases (exists_int_iff hx hx').1 h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  all_goals rw [h0, h1]; norm_num

theorem rayAngle_mem (ha : 0 < a) (ha' : a < 1 / 2) (hx : x ∈ Icc (0 : ℝ) 1) :
    rayAngle a x ∈ Icc (-π) π := by
  have hm := (strictMono_rayAngle ha ha').monotone
  rw [← rayAngle_zero ha ha', ← rayAngle_one ha ha']
  exact ⟨hm hx.1, hm hx.2⟩

/-- Two rays agree when their places differ by an integer. -/
theorem exp_rayAngle_eq_iff (ha : 0 < a) (ha' : a < 1 / 2) (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    Complex.exp (rayAngle a x * Complex.I) = Complex.exp (rayAngle a x' * Complex.I) ↔
      ∃ n : ℤ, x' = x + n := by
  have hpi := Real.pi_pos
  have hi := (strictMono_rayAngle ha ha').injective
  have h0 := rayAngle_zero ha ha'
  have h1 := rayAngle_one ha ha'
  have hends : Complex.exp (((-π : ℝ) : ℂ) * Complex.I) = Complex.exp ((π : ℝ) * Complex.I) := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [exists_int_iff hx hx']
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hn : rayAngle a x = rayAngle a x' + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    obtain ⟨l, u⟩ := rayAngle_mem ha ha' hx
    obtain ⟨l', u'⟩ := rayAngle_mem ha ha' hx'
    have h2 : (n : ℝ) < 2 := by nlinarith
    have h3 : (-2 : ℝ) < n := by nlinarith
    have h2 : n < 2 := by exact_mod_cast h2
    have h3 : -2 < n := by exact_mod_cast h3
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · push_cast at hn
      exact Or.inr (Or.inl ⟨hi (h0 ▸ by linarith), hi (h1 ▸ by linarith)⟩)
    · exact Or.inl (hi (by simpa using hn.symm))
    · push_cast at hn
      exact Or.inr (Or.inr ⟨hi (h1 ▸ by linarith), hi (h0 ▸ by linarith)⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [h0, h1, hends]
    · rw [h0, h1, hends]

/-- The ray for `x` meets the disc about `1` only if `x` is in the lens. -/
theorem cos_rayAngle (ha : 0 < a) (ha' : a < 1 / 2) (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.cos (rayAngle a x) ≤ √(1 - place a x ^ 2 / 16) ∧
      (Real.cos (rayAngle a x) = √(1 - place a x ^ 2 / 16) ↔ |x - 1 / 2| ≤ a) := by
  have hm := strictMono_rayAngle ha ha'
  have hθ := arcsin_quarter_mem
  have hcos : Real.cos (Real.arcsin (1 / 4)) = √(1 - 1 ^ 2 / 16) := by
    rw [Real.cos_arcsin]; norm_num
  by_cases h : |x - 1 / 2| ≤ a
  · have : Real.cos (rayAngle a x) = √(1 - place a x ^ 2 / 16) := by
      rw [rayAngle, place_of_abs_le ha h, sub_self, mul_zero, add_zero, Real.cos_arcsin]
      congr 1
      ring
    exact ⟨this.le, iff_of_true this h⟩
  suffices Real.cos (rayAngle a x) < √(1 - place a x ^ 2 / 16) from
    ⟨this.le, iff_of_false this.ne h⟩
  obtain ⟨l, u⟩ := rayAngle_mem ha ha' hx
  rcases lt_abs.1 (not_le.1 h) with h | h
  · have h1 : Real.arcsin (1 / 4) < rayAngle a x := by
      have : rayAngle a (1 / 2 + a) = Real.arcsin (1 / 4) := by
        rw [rayAngle, place_of_ge ha (by linarith)]; ring
      exact this ▸ hm (by linarith)
    rw [place_of_ge ha h.le, ← hcos]
    exact Real.strictAntiOn_cos ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [hθ.1], u⟩ h1
  · have h1 : rayAngle a x < -Real.arcsin (1 / 4) := by
      have : rayAngle a (1 / 2 - a) = -Real.arcsin (1 / 4) := by
        rw [rayAngle, place_of_le ha (by linarith), neg_div, Real.arcsin_neg]; ring
      exact this ▸ hm (by linarith)
    rw [place_of_le ha (by linarith), show (-1 : ℝ) ^ 2 = 1 ^ 2 by norm_num, ← hcos, ← Real.cos_neg]
    exact Real.strictAntiOn_cos ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [hθ.1], by linarith⟩ (by linarith)

/-- Where the ray for `x` enters the disc about `1`; a ray beside it touches nothing. -/
def holeLo (a x : ℝ) : ℝ := √(1 - place a x ^ 2 / 16) - √(1 - place a x ^ 2) / 4

/-- Where the ray for `x` leaves the disc about `1`. -/
def holeHi (a x : ℝ) : ℝ := √(1 - place a x ^ 2 / 16) + √(1 - place a x ^ 2) / 4

theorem place_sq_mem (a x : ℝ) : place a x ^ 2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := place_mem a x
  exact ⟨sq_nonneg _, by nlinarith⟩

theorem hole_bounds (a x : ℝ) : 1 / 4 < holeLo a x ∧ holeLo a x ≤ holeHi a x ∧ holeHi a x < 3 ∧
    holeLo a x * holeHi a x = 15 / 16 := by
  obtain ⟨h1, h2⟩ := place_sq_mem a x
  have c0 := Real.sqrt_nonneg (1 - place a x ^ 2 / 16)
  have d0 := Real.sqrt_nonneg (1 - place a x ^ 2)
  have c2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - place a x ^ 2 / 16)
  have d2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - place a x ^ 2)
  have d1 : √(1 - place a x ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have c1 : √(1 - place a x ^ 2 / 16) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have c3 : 3 / 4 < √(1 - place a x ^ 2 / 16) := Real.lt_sqrt_of_sq_lt (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [holeLo, holeHi] <;> nlinarith

theorem holeLo_eq_holeHi_iff : holeLo a x = holeHi a x ↔ place a x ^ 2 = 1 := by
  have h : holeHi a x - holeLo a x = √(1 - place a x ^ 2) / 2 := by simp only [holeLo, holeHi]; ring
  obtain ⟨-, h2⟩ := place_sq_mem a x
  rw [eq_comm, ← sub_eq_zero, h, div_eq_zero_iff, or_iff_left two_ne_zero,
    Real.sqrt_eq_zero (by linarith), sub_eq_zero, eq_comm]

theorem norm_sub_one_sq (t θ : ℝ) :
    ‖(t : ℂ) * Complex.exp (θ * Complex.I) - 1‖ ^ 2 = t ^ 2 - 2 * t * Real.cos θ + 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem hole_mul (a x t : ℝ) : (t - holeLo a x) * (t - holeHi a x) =
    t ^ 2 - 2 * t * √(1 - place a x ^ 2 / 16) + 15 / 16 := by
  have h : holeLo a x + holeHi a x = 2 * √(1 - place a x ^ 2 / 16) := by
    simp only [holeLo, holeHi]; ring
  linear_combination (hole_bounds a x).2.2.2 - t * h

/-- The points of the ray off the open disc about `1`. -/
theorem quarter_le_iff (ha : 0 < a) (ha' : a < 1 / 2) (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    1 / 4 ≤ ‖(t : ℂ) * Complex.exp (rayAngle a x * Complex.I) - 1‖ ↔
      t ≤ holeLo a x ∨ holeHi a x ≤ t := by
  obtain ⟨hc, he⟩ := cos_rayAngle ha ha' hx
  have hm := hole_mul a x t
  have hle := (hole_bounds a x).2.1
  rw [← abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num), ← abs_norm, ← sq_le_sq, norm_sub_one_sq]
  constructor
  · intro h
    by_cases hxa : |x - 1 / 2| ≤ a
    · rw [he.2 hxa] at h
      by_contra! hcon
      nlinarith [hcon.1, hcon.2]
    · have : holeLo a x = holeHi a x := by
        rw [holeLo_eq_holeHi_iff]
        rcases lt_abs.1 (not_le.1 hxa) with h | h
        · rw [place_of_ge ha h.le, one_pow]
        · rw [place_of_le ha (by linarith), neg_one_sq]
      rw [this]
      exact le_total _ _
  · intro h
    have : 0 ≤ (t - holeLo a x) * (t - holeHi a x) := by
      rcases h with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- The points of the ray on the circle about `1`. -/
theorem quarter_eq_iff (ha : 0 < a) (ha' : a < 1 / 2) (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
    (h : t ≤ holeLo a x ∨ holeHi a x ≤ t) :
    ‖(t : ℂ) * Complex.exp (rayAngle a x * Complex.I) - 1‖ = 1 / 4 ↔
      (t = holeLo a x ∨ t = holeHi a x) ∧ |x - 1 / 2| ≤ a := by
  obtain ⟨hc, he⟩ := cos_rayAngle ha ha' hx
  have hm := hole_mul a x t
  have hle := (hole_bounds a x).2.1
  have hpos : 0 ≤ (t - holeLo a x) * (t - holeHi a x) := by
    rcases h with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sub_one_sq, ← he]
  constructor
  · intro h
    have h1 : Real.cos (rayAngle a x) = √(1 - place a x ^ 2 / 16) := by
      refine le_antisymm hc ?_
      by_contra! hlt
      nlinarith
    rw [h1] at h
    have h2 : (t - holeLo a x) * (t - holeHi a x) = 0 := by rw [hm]; linarith
    exact ⟨(mul_eq_zero.1 h2).imp sub_eq_zero.1 sub_eq_zero.1, h1⟩
  · rintro ⟨h2, h1⟩
    have h2 : (t - holeLo a x) * (t - holeHi a x) = 0 :=
      mul_eq_zero.2 (h2.imp sub_eq_zero.2 sub_eq_zero.2)
    rw [h1]
    linarith

/-! ### The pair of pants -/

theorem continuous_place (a : ℝ) : Continuous (place a) := by
  unfold place
  fun_prop

theorem continuous_gapPoint {X : Type*} [TopologicalSpace X] {p q : ℝ} {lo hi : X → ℝ}
    (hlo : Continuous lo) (hhi : Continuous hi) :
    Continuous fun t : Bool × X × Icc (0 : ℝ) 1 =>
      gapPoint p (lo t.2.1) (hi t.2.1) q t.2.2 t.1 := by
  refine continuous_prod_of_discrete_left.2 fun ε => ?_
  cases ε <;> simp only [gapPoint] <;> fun_prop

variable {S : Type*} [TopologicalSpace S] [T2Space S] {f : EuclideanSpace ℝ (Fin 2) → S}
  {D : Set (EuclideanSpace ℝ (Fin 2))} {b : ℝ → ℝ}

/-- **The pair of pants outside a lens.**  A map of the strip with period one, injective up to the
period outside the lenses, gives a disc with two holes whose boundary circles are the images of the
two edges of the strip and of the rim of the lens. -/
theorem exists_lensPants (hf : ContinuousOn f D) (hper : ∀ x y : ℝ, f !₂[x + 1, y] = f !₂[x, y])
    (hinj : ∀ p ∈ D, ∀ q ∈ D, f p = f q → p 1 = q 1 ∧ ∃ n : ℤ, q 0 = p 0 + n)
    (ha : 0 < a) (ha' : a < 1 / 2) (hb : Continuous b) (hodd : ∀ v, b (-v) = -b v)
    (hb1 : ∀ v ∈ Ioc (0 : ℝ) 1, b v ∈ Ioo (0 : ℝ) (3 / 2))
    (hD : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, b √(1 - place a x ^ 2) ≤ |y - 3 / 2| → !₂[x, y] ∈ D) :
    ∃ P : C(Manifold3.discWithHoles 2, S), IsEmbedding P ∧ range P ⊆ f '' D ∧
      P '' {z | ‖(z : ℂ)‖ = 3} = (range fun x : ℝ => f !₂[x, 3]) ∧
      P '' {z | ‖(z : ℂ)‖ = 1 / 4} = (range fun x : ℝ => f !₂[x, 0]) ∧
      P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} =
        range fun s : ℝ => f !₂[1 / 2 - a * Real.cos s, 3 / 2 + b (Real.sin s)] := by
  have hb0 : b 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  set u : ℝ → ℝ := fun x => b √(1 - place a x ^ 2) with hu
  have huc : Continuous u := hb.comp
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_place a).pow 2)))
  have hu1 : ∀ x, (u x = 0 ↔ place a x ^ 2 = 1) ∧ 0 ≤ u x ∧ u x < 3 / 2 := fun x => by
    obtain ⟨h0, h1⟩ := place_sq_mem a x
    rcases h1.eq_or_lt with h1 | h1
    · simp only [hu, h1, sub_self, Real.sqrt_zero, hb0]
      norm_num
    · obtain ⟨h2, h3⟩ := hb1 √(1 - place a x ^ 2)
        ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_le_one.2 (by linarith)⟩
      exact ⟨iff_of_false h2.ne' h1.ne, h2.le, h3⟩
  let T := Bool × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1
  let R : T → ℝ := fun t => gapPoint (1 / 4) (holeLo a t.2.1) (holeHi a t.2.1) 3 t.2.2 t.1
  let H : T → ℝ := fun t => gapPoint 0 (3 / 2 - u t.2.1) (3 / 2 + u t.2.1) 3 t.2.2 t.1
  have hplace : Continuous fun x : Icc (0 : ℝ) 1 => place a x :=
    (continuous_place a).comp continuous_subtype_val
  have hlo : Continuous fun x : Icc (0 : ℝ) 1 => holeLo a x := by unfold holeLo; fun_prop
  have hhi : Continuous fun x : Icc (0 : ℝ) 1 => holeHi a x := by unfold holeHi; fun_prop
  have huT : Continuous fun x : Icc (0 : ℝ) 1 => u x := huc.comp continuous_subtype_val
  have hRc : Continuous R := continuous_gapPoint hlo hhi
  have hHc : Continuous H := continuous_gapPoint (continuous_const.sub huT)
    (continuous_const.add huT)
  have hR : ∀ t, R t ∈ Icc (1 / 4) (holeLo a t.2.1) ∪ Icc (holeHi a t.2.1) 3 := fun t =>
    gapPoint_mem (hole_bounds a t.2.1).1 (hole_bounds a t.2.1).2.2.1 t.2.2.2
  have hH : ∀ t, H t ∈ Icc 0 (3 / 2 - u t.2.1) ∪ Icc (3 / 2 + u t.2.1) 3 := fun t =>
    gapPoint_mem (by linarith [(hu1 t.2.1).2.2]) (by linarith [(hu1 t.2.1).2.2]) t.2.2.2
  have hR3 : ∀ t, 1 / 4 ≤ R t ∧ R t ≤ 3 := fun t => by
    obtain ⟨h1, h2, h3, -⟩ := hole_bounds a t.2.1
    rcases hR t with ⟨h, h'⟩ | ⟨h, h'⟩ <;> constructor <;> linarith
  have hnorm : ∀ t : T,
      ‖(R t : ℂ) * Complex.exp (rayAngle a t.2.1 * Complex.I)‖ = R t := fun t => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [(hR3 t).1])]
  have hpol : ∀ t : T, (R t : ℂ) * Complex.exp (rayAngle a t.2.1 * Complex.I) ∈
      Manifold3.discWithHoles 2 := fun t => by
    refine ⟨by rw [hnorm]; norm_num; linarith [(hR3 t).2], fun k hk => ?_⟩
    interval_cases k
    · rw [Nat.cast_zero, sub_zero, hnorm]
      exact (hR3 t).1
    · rw [Nat.cast_one]
      exact (quarter_le_iff ha ha' t.2.1.2 (by linarith [(hR3 t).1])).2
        ((hR t).imp (fun h => h.2) fun h => h.1)
  have hray : Continuous (rayAngle a) := by
    have := continuous_place a
    have := Real.continuous_arcsin
    unfold rayAngle
    fun_prop
  let g : C(T, Manifold3.discWithHoles 2) := ⟨fun t => ⟨_, hpol t⟩, by
    refine Continuous.subtype_mk ?_ _
    have := hray.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd) :
      Continuous fun t : T => (t.2.1 : ℝ))
    exact (Complex.continuous_ofReal.comp hRc).mul (((Complex.continuous_ofReal.comp this).mul
      continuous_const).cexp)⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨z, hz3, hz⟩
    have hz0 : 1 / 4 ≤ ‖z‖ := by simpa using hz 0 (by norm_num)
    have hz1 : 1 / 4 ≤ ‖z - 1‖ := by simpa using hz 1 (by norm_num)
    have hz3 : ‖z‖ ≤ 3 := by norm_num at hz3; linarith
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc zero_le_one hray.continuousOn
      (show z.arg ∈ Icc (rayAngle a 0) (rayAngle a 1) by
        rw [rayAngle_zero ha ha', rayAngle_one ha ha']
        exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩)
    have hz' : (‖z‖ : ℂ) * Complex.exp (rayAngle a x * Complex.I) = z := by
      rw [he, Complex.norm_mul_exp_arg_mul_I]
    obtain ⟨m, hm, ε, hε⟩ := exists_gapPoint (p := 1 / 4) (q := 3) (hole_bounds a x).1
      (hole_bounds a x).2.2.1 (((quarter_le_iff ha ha' hx (by linarith)).1 (hz'.symm ▸ hz1)).imp
        (fun h => ⟨hz0, h⟩) fun h => ⟨h, hz3⟩)
    refine ⟨(ε, ⟨x, hx⟩, ⟨m, hm⟩), Subtype.ext ?_⟩
    show ((gapPoint (1 / 4) (holeLo a x) (holeHi a x) 3 m ε : ℝ) : ℂ) * _ = z
    rw [hε, hz']
  have hmem : ∀ t : T, !₂[(t.2.1 : ℝ), H t] ∈ D := fun t => by
    refine hD _ t.2.1.2 _ (le_abs.2 ?_)
    rcases hH t with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hpt : Continuous fun t : T => !₂[(t.2.1 : ℝ), H t] := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    · exact hHc
  let F : C(T, S) := ⟨fun t => f !₂[(t.2.1 : ℝ), H t], hf.comp_continuous hpt hmem⟩
  have hperZ : ∀ (x y : ℝ) (n : ℤ), f !₂[x + n, y] = f !₂[x, y] := fun x y n => by
    have h : Function.Periodic (fun x => f !₂[x, y]) 1 := fun x => hper x y
    simpa using h.int_mul n x
  have hends : ∀ t t' : T, (∃ n : ℤ, (t'.2.1 : ℝ) = t.2.1 + n) → (R t = R t' ↔ H t = H t') :=
    fun t t' h => by
      have hsq := place_sq_eq ha ha' t.2.1.2 t'.2.1.2 h
      have hl : holeLo a t'.2.1 = holeLo a t.2.1 := by simp only [holeLo, hsq]
      have hh : holeHi a t'.2.1 = holeHi a t.2.1 := by simp only [holeHi, hsq]
      have hu' : u t'.2.1 = u t.2.1 := by simp only [hu, hsq]
      obtain ⟨h1, h2, h3, -⟩ := hole_bounds a t.2.1
      obtain ⟨h4, h5, h6⟩ := hu1 t.2.1
      simp only [R, H]
      rw [hl, hh, hu', gapPoint_eq_iff h1 h2 h3 t.2.2.2 t'.2.2.2, gapPoint_eq_iff (by linarith)
        (by linarith) (by linarith) t.2.2.2 t'.2.2.2, holeLo_eq_holeHi_iff, ← h4]
      have : u t.2.1 = 0 ↔ 3 / 2 - u t.2.1 = 3 / 2 + u t.2.1 := by
        constructor <;> intro h <;> linarith
      rw [this]
  have hfib : ∀ t t', g t = g t' ↔ F t = F t' := fun t t' => by
    constructor
    · intro h
      have h : (R t : ℂ) * Complex.exp (rayAngle a t.2.1 * Complex.I) =
        R t' * Complex.exp (rayAngle a t'.2.1 * Complex.I) := congrArg Subtype.val h
      have hn := congrArg norm h
      rw [hnorm, hnorm] at hn
      rw [hn] at h
      obtain ⟨n, he⟩ := (exp_rayAngle_eq_iff ha ha' t.2.1.2 t'.2.1.2).1 (mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (by linarith [(hR3 t').1])) h)
      show f !₂[(t.2.1 : ℝ), H t] = f !₂[(t'.2.1 : ℝ), H t']
      rw [(hends t t' ⟨n, he⟩).1 hn, he, hperZ]
    · intro h
      obtain ⟨h1, n, hn⟩ := hinj _ (hmem t) _ (hmem t') h
      have hn : (t'.2.1 : ℝ) = t.2.1 + n := hn
      refine Subtype.ext ?_
      show (R t : ℂ) * _ = R t' * _
      rw [(hends t t' ⟨n, hn⟩).2 h1, (exp_rayAngle_eq_iff ha ha' t.2.1.2 t'.2.1.2).2 ⟨n, hn⟩]
  have hq : IsQuotientMap g := g.continuous.isClosedMap.isQuotientMap g.continuous hsurj
  have hft : Function.FactorsThrough F g := fun t t' h => (hfib t t').1 h
  let P := hq.lift F hft
  have hP : ∀ t, P (g t) = F t := fun t => DFunLike.congr_fun (hq.lift_comp F hft) t
  have hPi : Function.Injective P := hsurj.forall₂.2 fun t t' h => by
    rw [hP, hP] at h
    exact (hfib t t').2 h
  have : CompactSpace (Manifold3.discWithHoles 2) := ⟨by
    rw [← hsurj.range_eq]; exact isCompact_range g.continuous⟩
  have himg : ∀ (A : Set (Manifold3.discWithHoles 2)) (B : Set S),
      (∀ t, g t ∈ A → F t ∈ B) → (∀ y ∈ B, ∃ t, g t ∈ A ∧ F t = y) → P '' A = B := by
    refine fun A B h h' => Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj z
      exact hP t ▸ h t hz
    · obtain ⟨t, ht, rfl⟩ := h' y hy
      exact ⟨g t, ht, hP t⟩
  -- a point with a given distance from `0` or `1`
  have hfract : ∀ x y : ℝ, f !₂[Int.fract x, y] = f !₂[x, y] := fun x y => by
    rw [← hperZ (Int.fract x) y ⌊x⌋, Int.fract_add_floor]
  have hfr : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hedge : ∀ (t : T) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (ε : Bool),
      R t = R (ε, t.2.1, ⟨m, hm⟩) → H t = H (ε, t.2.1, ⟨m, hm⟩) := fun t m hm ε h =>
    (hends t (ε, t.2.1, ⟨m, hm⟩) ⟨0, by simp⟩).1 h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨P, (P.continuous.isClosedEmbedding hPi).isEmbedding, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := hsurj z
    exact hP t ▸ ⟨_, hmem t, rfl⟩
  · refine himg _ _ (fun t ht => ?_) ?_
    · have ht : R t = 3 := (hnorm t).symm.trans ht
      have := hedge t h0 true (ht.trans (by simp [R, gapPoint]))
      refine ⟨t.2.1, ?_⟩
      show f !₂[(t.2.1 : ℝ), 3] = f !₂[(t.2.1 : ℝ), H t]
      rw [this]
      simp [H, gapPoint]
    · rintro _ ⟨x, rfl⟩
      refine ⟨(true, ⟨_, hfr x⟩, ⟨0, h0⟩), (hnorm _).trans (by simp [R, gapPoint]), ?_⟩
      refine Eq.trans ?_ (hfract x 3)
      show f !₂[Int.fract x, H _] = _
      simp [H, gapPoint]
  · refine himg _ _ (fun t ht => ?_) ?_
    · have ht : R t = 1 / 4 := (hnorm t).symm.trans ht
      have := hedge t h0 false (ht.trans (by simp [R, gapPoint]))
      refine ⟨t.2.1, ?_⟩
      show f !₂[(t.2.1 : ℝ), 0] = f !₂[(t.2.1 : ℝ), H t]
      rw [this]
      simp [H, gapPoint]
    · rintro _ ⟨x, rfl⟩
      refine ⟨(false, ⟨_, hfr x⟩, ⟨0, h0⟩), (hnorm _).trans (by simp [R, gapPoint]), ?_⟩
      refine Eq.trans ?_ (hfract x 0)
      show f !₂[Int.fract x, H _] = _
      simp [H, gapPoint]
  · refine himg _ _ (fun t ht => ?_) ?_
    · obtain ⟨h, hx⟩ := (quarter_eq_iff ha ha' t.2.1.2 (by linarith [(hR3 t).1])
        ((hR t).imp (fun h => h.2) fun h => h.1)).1 ht
      have hpl := place_of_abs_le ha hx
      have hb' := place_mem a t.2.1
      have hcos : Real.cos (Real.arccos (-place a t.2.1)) = -place a t.2.1 :=
        Real.cos_arccos (by linarith [hb'.2]) (by linarith [hb'.1])
      have hsin : b (Real.sin (Real.arccos (-place a t.2.1))) = u t.2.1 := by
        rw [Real.sin_arccos, neg_sq]
      rcases h with h | h
      · have := hedge t h1 false (h.trans (by simp [R, gapPoint]))
        refine ⟨-Real.arccos (-place a t.2.1), congrArg f ?_⟩
        rw [Real.cos_neg, Real.sin_neg, hodd, hcos, hsin, this]
        ext i
        fin_cases i
        · show 1 / 2 - a * -place a t.2.1 = t.2.1
          linarith
        · simp [H, gapPoint, sub_eq_add_neg]
      · have := hedge t h1 true (h.trans (by simp [R, gapPoint]))
        refine ⟨Real.arccos (-place a t.2.1), congrArg f ?_⟩
        rw [hcos, hsin, this]
        ext i
        fin_cases i
        · show 1 / 2 - a * -place a t.2.1 = t.2.1
          linarith
        · simp [H, gapPoint]
    · rintro _ ⟨s, rfl⟩
      have hc := Real.cos_le_one s
      have hc' := Real.neg_one_le_cos s
      have hx : 1 / 2 - a * Real.cos s ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      have hxa : |1 / 2 - a * Real.cos s - 1 / 2| ≤ a := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have hpl : place a (1 / 2 - a * Real.cos s) = -Real.cos s :=
        mul_left_cancel₀ ha.ne' (by rw [place_of_abs_le ha hxa]; ring)
      have hus : u (1 / 2 - a * Real.cos s) = b |Real.sin s| := by
        simp only [hu, hpl]
        rw [neg_sq, ← Real.abs_sin_eq_sqrt_one_sub_cos_sq]
      have hrim : ∀ ε : Bool, ‖(g (ε, ⟨_, hx⟩, ⟨1, h1⟩) : ℂ) - 1‖ = 1 / 4 := fun ε =>
        (quarter_eq_iff ha ha' hx (by linarith [(hR3 (ε, ⟨_, hx⟩, ⟨1, h1⟩)).1])
          ((hR (ε, ⟨_, hx⟩, ⟨1, h1⟩)).imp (fun h => h.2) fun h => h.1)).2
          ⟨by cases ε <;> simp [R, gapPoint], hxa⟩
      rcases le_total 0 (Real.sin s) with h | h
      · refine ⟨_, hrim true, ?_⟩
        show f !₂[1 / 2 - a * Real.cos s, 1 * (3 / 2 + u _) + (1 - 1) * 3] = _
        rw [hus, abs_of_nonneg h]
        simp
      · refine ⟨_, hrim false, ?_⟩
        show f !₂[1 / 2 - a * Real.cos s, 1 * (3 / 2 - u _) + (1 - 1) * 0] = _
        rw [hus, abs_of_nonpos h, hodd]
        simp

/-- The loop of a slide keeps so close to the bridge that outside its lens lies the domain. -/
theorem mem_of_rim_le {r y : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8) (hx : x ∈ Icc (0 : ℝ) 1)
    (h : 2 * Real.smoothTransition (2 * √(1 - place (1 / 2 - r / 4) x ^ 2) / r + 1 / 2) - 1 ≤
      |y - 3 / 2|) :
    y < 1 ∨ 2 < y ∨ ∃ n : ℤ, |x - n| < r := by
  set v := √(1 - place (1 / 2 - r / 4) x ^ 2)
  have ha : 0 < 1 / 2 - r / 4 := by linarith
  rcases le_or_gt (r / 4) v with hv | hv
  · rw [Real.smoothTransition.one_of_one_le] at h
    · rcases le_abs.1 h with h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
    · rw [div_add_div _ _ hr.ne' two_ne_zero, one_le_div (by positivity)]
      linarith
  · obtain ⟨h1, h2⟩ := place_mem (1 / 2 - r / 4) x
    have hp : 1 - r ^ 2 / 16 < place (1 / 2 - r / 4) x ^ 2 := by
      have := (Real.sqrt_lt' (by linarith)).1 hv
      nlinarith
    have key : 1 / 2 - r < |x - 1 / 2| := by
      by_contra! hc
      have hpl := place_of_abs_le ha (by linarith : |x - 1 / 2| ≤ 1 / 2 - r / 4)
      have h3 : (1 / 2 - r / 4) ^ 2 * place (1 / 2 - r / 4) x ^ 2 ≤ (1 / 2 - r) ^ 2 := by
        rw [← mul_pow, hpl]
        exact sq_le_sq' (by linarith [(abs_le.1 hc).1]) (abs_le.1 hc).2
      have h4 := mul_lt_mul_of_pos_left hp (pow_pos ha 2)
      nlinarith [mul_pos hr hr]
    rcases lt_abs.1 key with h | h
    · exact Or.inr (Or.inr ⟨1, abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith [hx.2]⟩⟩)
    · exact Or.inr (Or.inr ⟨0, abs_lt.2 ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩⟩)

/-- **The pair of pants of a slide.**  The two lines and the loop of a slide bound a disc with two
holes in the image of the domain. -/
theorem exists_slidePants {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8)
    (hf : ContinuousOn f {q | q 1 < 1 ∨ 2 < q 1 ∨ ∃ n : ℤ, |q 0 - n| < r})
    (hper : ∀ x y : ℝ, f !₂[x + 1, y] = f !₂[x, y])
    (hinj : ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | q 1 < 1 ∨ 2 < q 1 ∨ ∃ n : ℤ, |q 0 - n| < r},
      ∀ q ∈ {q : EuclideanSpace ℝ (Fin 2) | q 1 < 1 ∨ 2 < q 1 ∨ ∃ n : ℤ, |q 0 - n| < r},
        f p = f q → p 1 = q 1 ∧ ∃ n : ℤ, q 0 = p 0 + n) :
    ∃ P : C(Manifold3.discWithHoles 2, S), IsEmbedding P ∧
      range P ⊆ f '' {q | q 1 < 1 ∨ 2 < q 1 ∨ ∃ n : ℤ, |q 0 - n| < r} ∧
      P '' {z | ‖(z : ℂ)‖ = 3} = (range fun x : ℝ => f !₂[x, 3]) ∧
      P '' {z | ‖(z : ℂ)‖ = 1 / 4} = (range fun x : ℝ => f !₂[x, 0]) ∧
      P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range fun s : ℝ =>
        f !₂[1 / 2 - (1 / 2 - r / 4) * Real.cos s,
          1 / 2 + 2 * Real.smoothTransition (2 * Real.sin s / r + 1 / 2)] := by
  have := exists_lensPants (a := 1 / 2 - r / 4)
    (b := fun v => 2 * Real.smoothTransition (2 * v / r + 1 / 2) - 1) hf hper hinj (by linarith)
    (by linarith) ?_ (fun v => ?_) (fun v hv => ?_) fun x hx y h => mem_of_rim_le hr hr' hx h
  · convert this using 10
    ring_nf
  · have := Real.smoothTransition.continuous
    fun_prop
  · have := Real.smoothTransition_one_sub (2 * v / r + 1 / 2)
    rw [show 1 - (2 * v / r + 1 / 2) = 2 * -v / r + 1 / 2 by ring] at this
    rw [this]
    ring
  · have h1 := Real.half_lt_smoothTransition (x := 2 * v / r + 1 / 2)
      (by linarith [div_pos (mul_pos two_pos hv.1) hr])
    have h2 := Real.smoothTransition.le_one (2 * v / r + 1 / 2)
    constructor <;> linarith

end Export
