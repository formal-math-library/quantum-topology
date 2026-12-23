/-
Moving the apex of a fan of triangles, smoothly where the radii are positive.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Moving the apex of a fan

Over a polygon `v 0, …, v m` that runs to the right with small slope there is an apex `T`, steeply
above all corners.  The hat of the fan is linear on every triangle, one at the apex and zero on
the polygon; seen from the apex it is a piecewise affine function of the slope with constant
slope `0` outside the fan.  Its kinks are rounded by two radii.  The move adds the positive part
of the hat times a displacement of the apex: for radii zero it is the piecewise linear map of the
fan, and as long as the radii vary slowly it increases along every line of the displacement.

## Main definitions

* `FieldTheoryResults.Orbifold.Fan.IsFan`: the conditions on apex and polygon.
* `FieldTheoryResults.Orbifold.Fan.hat`, `move`: the rounded hat and the move.

## Main results

* `FieldTheoryResults.Orbifold.Fan.move_triangle`, `hat_below`: the piecewise linear map.
* `FieldTheoryResults.Orbifold.Fan.le_move_line`: the move increases along its lines.
* `FieldTheoryResults.Orbifold.Fan.contDiffAt_move`: where it is smooth.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.Fan

/-! ### The rounded positive part -/

/-- The positive part with the corner rounded by the radius `σ`. -/
def softPos (σ x : ℝ) : ℝ :=
  (x + √(x ^ 2 + σ ^ 2)) / 2

@[fun_prop]
theorem continuous_softPos : Continuous fun q : ℝ × ℝ => softPos q.1 q.2 := by
  unfold softPos
  fun_prop

/-- With radius zero it is the positive part. -/
theorem softPos_zero (x : ℝ) : softPos 0 x = max 0 x := by
  rw [softPos, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_right h]
    ring
  · rw [abs_of_nonpos h, max_eq_left h]
    ring

theorem abs_sqrt_sub_le (x y σ τ : ℝ) :
    |√(x ^ 2 + σ ^ 2) - √(y ^ 2 + τ ^ 2)| ≤ |x - y| + |σ - τ| := by
  have e : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ = √(a ^ 2 + b ^ 2) := fun a b => by
    simp [Complex.norm_def, Complex.normSq_apply, sq]
  rw [← e, ← e]
  refine (abs_norm_sub_norm_le _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  simp

/-- The rounded positive part is Lipschitz in the radius. -/
theorem abs_softPos_radius_le (σ τ x : ℝ) : |softPos σ x - softPos τ x| ≤ |σ - τ| / 2 := by
  have h := abs_sqrt_sub_le x x σ τ
  rw [sub_self, abs_zero, zero_add] at h
  rw [softPos, softPos, show (x + √(x ^ 2 + σ ^ 2)) / 2 - (x + √(x ^ 2 + τ ^ 2)) / 2 =
    (√(x ^ 2 + σ ^ 2) - √(x ^ 2 + τ ^ 2)) / 2 by ring, abs_div, abs_two]
  linarith

/-- The rounded positive part grows, no faster than its argument. -/
theorem softPos_step (σ : ℝ) {x y : ℝ} (h : x ≤ y) :
    0 ≤ softPos σ y - softPos σ x ∧ softPos σ y - softPos σ x ≤ y - x := by
  have := abs_sqrt_sub_le y x σ σ
  rw [sub_self, abs_zero, add_zero, abs_of_nonneg (sub_nonneg.2 h), abs_le] at this
  unfold softPos
  constructor <;> linarith

/-- A lower bound for the change of the rounded positive part. -/
theorem min_le_softPos_sub (σ : ℝ) {x y B : ℝ} (h : B ≤ y - x) :
    min 0 B ≤ softPos σ y - softPos σ x := by
  rcases le_total x y with hxy | hxy
  · exact (min_le_left _ _).trans (softPos_step σ hxy).1
  · exact (min_le_right _ _).trans (by linarith [(softPos_step σ hxy).2])

/-- The derivative of the rounded positive part. -/
theorem hasDerivAt_softPos {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    HasDerivAt (softPos σ) ((1 + x / √(x ^ 2 + σ ^ 2)) / 2) x := by
  have hne : x ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_id x).add ((((hasDerivAt_id x).pow 2).add_const (σ ^ 2)).sqrt
    (by simpa using hne))).div_const 2
  refine h.congr_deriv ?_
  simp only [id, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  ring

theorem weight_mem (σ x : ℝ) :
    (1 + x / √(x ^ 2 + σ ^ 2)) / 2 ∈ Icc (0 : ℝ) 1 := by
  have h : |x / √(x ^ 2 + σ ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg σ))
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

theorem weight_mono {σ : ℝ} (hσ : σ ≠ 0) {x y : ℝ} (h : x ≤ y) :
    (1 + x / √(x ^ 2 + σ ^ 2)) / 2 ≤ (1 + y / √(y ^ 2 + σ ^ 2)) / 2 := by
  have hx : 0 < √(x ^ 2 + σ ^ 2) := by positivity
  have hy : 0 < √(y ^ 2 + σ ^ 2) := by positivity
  suffices x * √(y ^ 2 + σ ^ 2) ≤ y * √(x ^ 2 + σ ^ 2) by
    have := (div_le_div_iff₀ hx hy).2 this
    linarith
  have hx2 := Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + σ ^ 2 by positivity)
  have hy2 := Real.sq_sqrt (show (0 : ℝ) ≤ y ^ 2 + σ ^ 2 by positivity)
  rcases le_total 0 x with hx0 | hx0
  · have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx0 h 2
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (hx0.trans h) hx.le) ?_
    rw [mul_pow, mul_pow, hx2, hy2]
    nlinarith [sq_nonneg σ]
  rcases le_total 0 y with hy0 | hy0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx0 hy.le).trans (mul_nonneg hy0 hx.le)
  · have hsq : y ^ 2 ≤ x ^ 2 := by nlinarith
    suffices -y * √(x ^ 2 + σ ^ 2) ≤ -x * √(y ^ 2 + σ ^ 2) by linarith
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (neg_nonneg.2 hx0) hy.le) ?_
    rw [mul_pow, mul_pow, hx2, hy2]
    nlinarith [sq_nonneg σ]

/-- **A decreasing family of weights averages the partial sums.** -/
theorem le_sub_sum_weight {B b : ℝ} {a : ℕ → ℝ} : ∀ {N : ℕ} {w : ℕ → ℝ} {M : ℝ},
    (∀ j < N, w j ∈ Icc 0 M) → (∀ j, j + 1 < N → w (j + 1) ≤ w j) → 0 ≤ M →
    (∀ k ≤ N, B ≤ b - ∑ j ∈ Finset.range k, a j) →
    B * M ≤ b * M - ∑ j ∈ Finset.range N, w j * a j := by
  intro N
  induction N with
  | zero =>
    intro w M _ _ hM hB
    simpa using mul_le_mul_of_nonneg_right (by simpa using hB 0 le_rfl) hM
  | succ N ih =>
    intro w M hw hanti hM hB
    obtain ⟨hw0, hwM⟩ := hw N N.lt_succ_self
    have hlast : ∀ j, j < N → w N ≤ w j := fun j hj => by
      have hchain : ∀ k, j + k ≤ N → w (j + k) ≤ w j := fun k => by
        induction k with
        | zero => simp
        | succ k ihk => exact fun hk => (hanti (j + k) (by omega)).trans (ihk (by omega))
      simpa [Nat.add_sub_cancel' hj.le] using hchain (N - j) (by omega)
    have h := ih (w := fun j => w j - w N) (M := M - w N)
      (fun j hj => ⟨sub_nonneg.2 (hlast j hj), by linarith [(hw j (by omega)).2]⟩)
      (fun j hj => by linarith [hanti j (by omega)]) (by linarith)
      (fun k hk => hB k (by omega))
    have hN := mul_le_mul_of_nonneg_right (hB (N + 1) le_rfl) hw0
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_succ] at h hN ⊢
    linarith

/-! ### The hat of a fan -/

variable (T : ℂ) (v : ℕ → ℂ) (m : ℕ)

/-- The slope at which the apex sees a corner. -/
def knot (j : ℕ) : ℝ :=
  ((v j).re - T.re) / (T.im - (v j).im)

/-- The inverse of the depth of a corner below the apex. -/
def level (j : ℕ) : ℝ :=
  1 / (T.im - (v j).im)

/-- The slope of the levels after a corner, zero after the last. -/
def slope (j : ℕ) : ℝ :=
  if j < m then (level T v (j + 1) - level T v j) / (knot T v (j + 1) - knot T v j) else 0

/-- The change of the slope at a corner. -/
def jump : ℕ → ℝ
  | 0 => slope T v m 0
  | j + 1 => slope T v m (j + 1) - slope T v m j

/-- The side of the ray through a corner. -/
def side (j : ℕ) (p : ℂ) : ℝ :=
  p.re - T.re - knot T v j * (T.im - p.im)

/-- The hat of the fan with kinks rounded by the radius `ρ`. -/
def hat (ρ : ℝ) (p : ℂ) : ℝ :=
  1 - level T v 0 * (T.im - p.im) -
    ∑ j ∈ Finset.range (m + 1), jump T v m j * softPos ρ (side T v j p)

/-- The rate of the hat along `d` between two neighbouring rays. -/
def pieceSlope (k : ℕ) (d : ℂ) : ℝ :=
  level T v 0 * d.im - ∑ j ∈ Finset.range k, jump T v m j * (d.re + knot T v j * d.im)

/-- **The move of the apex to `T'`**, with the two radii. -/
def move (T' : ℂ) (ρ σ : ℝ) (p : ℂ) : ℂ :=
  p + softPos σ (hat T v m ρ p) • (T' - T)

/-- The conditions: the polygon runs to the right with slope below one and lies steeply below
the apex. -/
structure IsFan : Prop where
  /-- Neighbouring corners. -/
  next : ∀ j < m, |(v (j + 1)).im - (v j).im| < (v (j + 1)).re - (v j).re
  /-- All corners lie steeply below the apex. -/
  below : ∀ j ≤ m, |(v j).re - T.re| < T.im - (v j).im

variable {T v m}

theorem IsFan.depth_pos (hF : IsFan T v m) {j : ℕ} (hj : j ≤ m) : 0 < T.im - (v j).im :=
  (abs_nonneg _).trans_lt (hF.below j hj)

theorem IsFan.level_pos (hF : IsFan T v m) {j : ℕ} (hj : j ≤ m) : 0 < level T v j :=
  div_pos one_pos (hF.depth_pos hj)

/-- Twice the area of a triangle of the fan. -/
theorem IsFan.knot_sub (hF : IsFan T v m) {j : ℕ} (hj : j < m) :
    knot T v (j + 1) - knot T v j =
      (((v (j + 1)).re - (v j).re) * (T.im - (v j).im) -
        ((v (j + 1)).im - (v j).im) * (T.re - (v j).re)) /
          ((T.im - (v j).im) * (T.im - (v (j + 1)).im)) := by
  have h0 := (hF.depth_pos hj.le).ne'
  have h1 := (hF.depth_pos (show j + 1 ≤ m by omega)).ne'
  unfold knot
  field_simp
  ring

theorem IsFan.area_pos (hF : IsFan T v m) {T' : ℂ} (hF' : IsFan T' v m) {j : ℕ} (hj : j < m) :
    0 < ((v (j + 1)).re - (v j).re) * (T'.im - (v j).im) -
      ((v (j + 1)).im - (v j).im) * (T'.re - (v j).re) := by
  have h1 := hF.next j hj
  have h2 := hF'.below j hj.le
  rw [abs_lt] at h1 h2
  nlinarith [mul_lt_mul'' (show |(v (j + 1)).im - (v j).im| < _ from abs_lt.2 h1)
    (show |(v j).re - T'.re| < _ from abs_lt.2 h2) (abs_nonneg _) (abs_nonneg _),
    le_abs_self (((v (j + 1)).im - (v j).im) * (T'.re - (v j).re)),
    abs_mul ((v (j + 1)).im - (v j).im) (T'.re - (v j).re),
    abs_sub_comm (v j).re T'.re]

theorem IsFan.knot_lt (hF : IsFan T v m) {j : ℕ} (hj : j < m) :
    knot T v j < knot T v (j + 1) := by
  have h := div_pos (hF.area_pos hF hj)
    (mul_pos (hF.depth_pos hj.le) (hF.depth_pos (show j + 1 ≤ m by omega)))
  rw [← hF.knot_sub hj] at h
  linarith

theorem IsFan.knot_le (hF : IsFan T v m) {i : ℕ} : ∀ {j : ℕ}, i ≤ j → j ≤ m →
    knot T v i ≤ knot T v j := by
  intro j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hF.knot_lt (by omega)).le

theorem IsFan.knot_lt' (hF : IsFan T v m) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    knot T v i < knot T v j :=
  (hF.knot_lt (by omega)).trans_le (hF.knot_le (by omega : i + 1 ≤ j) hj)

theorem IsFan.level_succ (hF : IsFan T v m) {j : ℕ} (hj : j < m) :
    level T v (j + 1) = level T v j + slope T v m j * (knot T v (j + 1) - knot T v j) := by
  rw [slope, if_pos hj, div_mul_cancel₀ _ (sub_pos.2 (hF.knot_lt hj)).ne']
  ring

/-- After the ray through the corner `i` the rate is that of the line to the next corner. -/
theorem IsFan.pieceSlope_succ (hF : IsFan T v m) (d : ℂ) : ∀ {i : ℕ}, i ≤ m →
    pieceSlope T v m (i + 1) d =
      level T v i * d.im - slope T v m i * (d.re + knot T v i * d.im) := by
  intro i hi
  induction i with
  | zero => simp [pieceSlope, jump]
  | succ i ih =>
    have h := ih (by omega)
    simp only [pieceSlope, Finset.sum_range_succ _ (i + 1)] at h ⊢
    rw [jump, hF.level_succ (by omega : i < m)]
    linear_combination h

/-- Between two rays the rate is that of the function linear on the triangle. -/
theorem IsFan.pieceSlope_middle (hF : IsFan T v m) (d : ℂ) {i : ℕ} (hi : i < m) :
    pieceSlope T v m (i + 1) d *
        (((v (i + 1)).re - (v i).re) * (T.im - (v i).im) -
          ((v (i + 1)).im - (v i).im) * (T.re - (v i).re)) =
      ((v (i + 1)).re - (v i).re) * d.im - ((v (i + 1)).im - (v i).im) * d.re := by
  have h0 := hF.depth_pos hi.le
  have h1 := hF.depth_pos (show i + 1 ≤ m by omega)
  set C := ((v (i + 1)).re - (v i).re) * (T.im - (v i).im) -
    ((v (i + 1)).im - (v i).im) * (T.re - (v i).re) with hC
  have hs : slope T v m i * C = (v (i + 1)).im - (v i).im := by
    have hlev : level T v (i + 1) - level T v i = ((v (i + 1)).im - (v i).im) /
        ((T.im - (v i).im) * (T.im - (v (i + 1)).im)) := by
      simp only [level]
      field_simp
      ring
    have hne : C ≠ 0 := (hF.area_pos hF hi).ne'
    rw [slope, if_pos hi, hF.knot_sub hi, hlev, ← hC]
    field_simp
  have e0 : level T v i * (T.im - (v i).im) = 1 := div_mul_cancel₀ _ h0.ne'
  have e1 : knot T v i = ((v i).re - T.re) * level T v i := by
    simp only [knot, level]
    ring
  rw [hF.pieceSlope_succ d hi.le]
  have hk : C - ((v (i + 1)).im - (v i).im) * ((v i).re - T.re) =
      ((v (i + 1)).re - (v i).re) * (T.im - (v i).im) := by
    rw [hC]
    ring
  linear_combination (-(d.re + knot T v i * d.im)) * hs +
    (((v (i + 1)).re - (v i).re) * d.im) * e0 + (level T v i * d.im) * hk -
      (((v (i + 1)).im - (v i).im) * d.im) * e1

theorem IsFan.pieceSlope_last (hF : IsFan T v m) (d : ℂ) :
    pieceSlope T v m (m + 1) d = level T v m * d.im := by
  rw [hF.pieceSlope_succ d le_rfl, slope, if_neg (lt_irrefl m)]
  ring

/-- The rates to another apex stay above minus one. -/
theorem IsFan.one_add_pieceSlope_pos (hF : IsFan T v m) {T' : ℂ} (hF' : IsFan T' v m) {k : ℕ}
    (hk : k ≤ m + 1) : 0 < 1 + pieceSlope T v m k (T' - T) := by
  have key : ∀ j ≤ m, 0 < 1 + level T v j * (T' - T).im := fun j hj => by
    have h := div_pos (hF'.depth_pos hj) (hF.depth_pos hj)
    refine h.trans_eq ?_
    have h0 := (hF.depth_pos hj).ne'
    simp only [level, Complex.sub_im]
    field_simp
    ring
  rcases k with - | k
  · simpa [pieceSlope] using key 0 (Nat.zero_le m)
  rcases (Nat.succ_le_succ_iff.1 hk).lt_or_eq with hk' | rfl
  · have h := hF.area_pos hF' hk'
    have hC := hF.area_pos hF hk'
    have e := hF.pieceSlope_middle (T' - T) hk'
    simp only [Complex.sub_re, Complex.sub_im] at e
    refine pos_of_mul_pos_left ?_ hC.le
    refine h.trans_eq ?_
    linear_combination -e
  · rw [hF.pieceSlope_last]
    exact key k le_rfl

/-- Along a steep way down the hat does not grow. -/
theorem IsFan.pieceSlope_down (hF : IsFan T v m) {d : ℂ} (hd : |d.re| ≤ -d.im) {k : ℕ}
    (hk : k ≤ m + 1) :
    pieceSlope T v m k d ≤ 0 ∧ (|d.re| < -d.im → pieceSlope T v m k d < 0) := by
  have hd0 : d.im ≤ 0 := by linarith [abs_nonneg d.re]
  rcases k with - | k
  · simp only [pieceSlope, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (hF.level_pos (Nat.zero_le m)).le hd0, fun h =>
      mul_neg_of_pos_of_neg (hF.level_pos (Nat.zero_le m)) (by linarith [abs_nonneg d.re])⟩
  rcases (Nat.succ_le_succ_iff.1 hk).lt_or_eq with hk' | rfl
  · have hC := hF.area_pos hF hk'
    have e := hF.pieceSlope_middle d hk'
    have hn := hF.next k hk'
    have hle : ((v (k + 1)).re - (v k).re) * d.im - ((v (k + 1)).im - (v k).im) * d.re ≤
        ((v (k + 1)).re - (v k).re - |(v (k + 1)).im - (v k).im|) * d.im := by
      nlinarith [le_abs_self (-((v (k + 1)).im - (v k).im) * d.re),
        abs_mul (-((v (k + 1)).im - (v k).im)) d.re, abs_neg ((v (k + 1)).im - (v k).im),
        mul_le_mul_of_nonneg_left hd (abs_nonneg ((v (k + 1)).im - (v k).im))]
    refine ⟨nonpos_of_mul_nonpos_left ?_ hC, fun h => neg_of_mul_neg_left ?_ hC.le⟩
    · rw [e]
      exact hle.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) hd0)
    · rw [e]
      exact hle.trans_lt (mul_neg_of_pos_of_neg (by linarith) (by linarith [abs_nonneg d.re]))
  · rw [hF.pieceSlope_last]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (hF.level_pos le_rfl).le hd0, fun h =>
      mul_neg_of_pos_of_neg (hF.level_pos le_rfl) (by linarith [abs_nonneg d.re])⟩

theorem continuous_side (j : ℕ) : Continuous (side T v j) := by
  unfold side
  fun_prop

@[fun_prop]
theorem continuous_hat : Continuous fun q : ℝ × ℂ => hat T v m q.1 q.2 := by
  unfold hat side
  fun_prop

/-- The hat is Lipschitz in the radius. -/
theorem abs_hat_radius_le (ρ ρ' : ℝ) (p : ℂ) :
    |hat T v m ρ p - hat T v m ρ' p| ≤
      (∑ j ∈ Finset.range (m + 1), |jump T v m j|) * (|ρ - ρ'| / 2) := by
  rw [hat, hat, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_sub_comm ρ ρ']
  exact mul_le_mul_of_nonneg_left (abs_softPos_radius_le _ _ _) (abs_nonneg _)

/-- **Below the apex the hat changes at least as its slowest piece.** -/
theorem IsFan.le_hat_line (hF : IsFan T v m) (ρ : ℝ) {d : ℂ} {B : ℝ}
    (hB : ∀ k ≤ m + 1, B ≤ pieceSlope T v m k d) {p : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hp : p.im ≤ T.im) (hq : (p + t • d).im ≤ T.im) :
    hat T v m ρ p + t * B ≤ hat T v m ρ (p + t • d) := by
  suffices h : ∀ ρ : ℝ, ρ ≠ 0 → hat T v m ρ p + t * B ≤ hat T v m ρ (p + t • d) by
    rcases ne_or_eq ρ 0 with hρ | rfl
    · exact h ρ hρ
    · refine le_of_tendsto_of_tendsto (b := (atTop : Filter ℕ))
        (f := fun n : ℕ => hat T v m (1 / (n + 1 : ℝ)) p + t * B)
        (g := fun n : ℕ => hat T v m (1 / (n + 1 : ℝ)) (p + t • d)) ?_ ?_
        (Eventually.of_forall fun n => h _ (by positivity))
      · exact Tendsto.add_const _ (((continuous_hat.comp
          (continuous_id.prodMk continuous_const)).tendsto (0 : ℝ)).comp
            tendsto_one_div_add_atTop_nhds_zero_nat)
      · exact ((continuous_hat.comp (continuous_id.prodMk continuous_const)).tendsto (0 : ℝ)).comp
            tendsto_one_div_add_atTop_nhds_zero_nat
  intro ρ hρ
  set f : ℝ → ℝ := fun τ => hat T v m ρ (p + τ • d) with hf
  set w : ℝ → ℕ → ℝ := fun τ j =>
    (1 + side T v j (p + τ • d) / √(side T v j (p + τ • d) ^ 2 + ρ ^ 2)) / 2
  have hside : ∀ j τ, side T v j (p + τ • d) =
      side T v j p + τ * (d.re + knot T v j * d.im) := fun j τ => by
    simp only [side, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  have hd : ∀ τ, HasDerivAt f (level T v 0 * d.im - ∑ j ∈ Finset.range (m + 1),
      w τ j * (jump T v m j * (d.re + knot T v j * d.im))) τ := fun τ => by
    have h0 : HasDerivAt (fun τ : ℝ => 1 - level T v 0 * (T.im - (p + τ • d).im))
        (level T v 0 * d.im) τ := by
      simpa using (((((hasDerivAt_id τ).mul_const d.im).const_add p.im).const_sub
        T.im).const_mul (level T v 0)).const_sub 1
    refine h0.sub (HasDerivAt.fun_sum fun j _ => ?_)
    have h1 : HasDerivAt (fun τ => side T v j (p + τ • d)) (d.re + knot T v j * d.im) τ := by
      simp only [hside]
      simpa using ((hasDerivAt_id τ).mul_const (d.re + knot T v j * d.im)).const_add
        (side T v j p)
    refine (HasDerivAt.const_mul (jump T v m j)
      (HasDerivAt.comp τ (hasDerivAt_softPos hρ (side T v j (p + τ • d))) h1)).congr_deriv ?_
    simp only [w]
    ring
  have hcont : ContinuousOn f (Icc 0 t) := fun τ _ => (hd τ).continuousAt.continuousWithinAt
  have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) t) hcont
    (fun τ _ => (hd τ).differentiableAt.differentiableWithinAt) (C := B) (fun τ hτ => ?_)
    0 (left_mem_Icc.2 ht) t (right_mem_Icc.2 ht) ht
  · simp only [hf, zero_smul, add_zero, sub_zero] at hmv
    linarith
  rw [(hd τ).deriv]
  obtain ⟨hτ0, hτ1⟩ := interior_subset hτ
  have hy : (p + τ • d).im ≤ T.im := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at hq ⊢
    rcases le_total 0 d.im with hdi | hdi
    · nlinarith
    · nlinarith
  have h := le_sub_sum_weight (b := level T v 0 * d.im)
    (a := fun j => jump T v m j * (d.re + knot T v j * d.im)) (N := m + 1) (w := w τ) (M := 1)
    (fun j _ => weight_mem _ _) (fun j hj => weight_mono hρ ?_) zero_le_one hB
  · simpa using h
  have := mul_le_mul_of_nonneg_right (hF.knot_lt (show j < m by omega)).le
    (show 0 ≤ T.im - (p + τ • d).im by linarith)
  simp only [side]
  linarith

/-- **The move increases along its lines** when the radii vary slowly. -/
theorem IsFan.le_move_line (hF : IsFan T v m) {d : ℂ} {c L : ℝ} (hc : c ≤ 1)
    (hB : ∀ k ≤ m + 1, c - 1 ≤ pieceSlope T v m k d) {p : ℂ} {t ρ ρ' σ σ' : ℝ} (ht : 0 ≤ t)
    (hp : p.im ≤ T.im) (hq : (p + t • d).im ≤ T.im) (hρ : |ρ - ρ'| ≤ L * t)
    (hσ : |σ - σ'| ≤ L * t) :
    (c - ((∑ j ∈ Finset.range (m + 1), |jump T v m j|) + 1) * L) * t ≤
      t + softPos σ' (hat T v m ρ' (p + t • d)) - softPos σ (hat T v m ρ p) := by
  set E := ∑ j ∈ Finset.range (m + 1), |jump T v m j|
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLt : 0 ≤ L * t := (abs_nonneg _).trans hρ
  have h1 := hF.le_hat_line ρ hB ht hp hq
  have h2 := (abs_le.1 (abs_hat_radius_le (T := T) (v := v) (m := m) ρ ρ' (p + t • d))).2
  have h3 : E * (|ρ - ρ'| / 2) ≤ E * (L * t) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (ρ - ρ')]) hE
  have h4 := min_le_softPos_sub σ (x := hat T v m ρ p) (y := hat T v m ρ' (p + t • d))
    (B := t * (c - 1) - E * (L * t)) (by linarith)
  have h5 := (abs_le.1 (abs_softPos_radius_le σ σ' (hat T v m ρ' (p + t • d)))).2
  have h6 : t * (c - 1) - E * (L * t) ≤ min 0 (t * (c - 1) - E * (L * t)) :=
    le_min (by nlinarith [mul_nonneg hE hLt]) le_rfl
  nlinarith

/-! ### The piecewise linear map -/

theorem IsFan.side_corner (hF : IsFan T v m) (j : ℕ) {k : ℕ} (hk : k ≤ m) :
    side T v j (v k) = (knot T v k - knot T v j) * (T.im - (v k).im) := by
  have := (hF.depth_pos hk).ne'
  simp only [side, knot]
  field_simp

/-- **On a triangle of the fan the hat is the weight of the apex**; off the rays on the open
triangle. -/
theorem IsFan.hat_triangle (hF : IsFan T v m) {i : ℕ} (hi : i < m) {a b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    hat T v m 0 (a • T + b • v i + c • v (i + 1)) = a ∧
      (0 < b → 0 < c → ∀ j ≤ m, side T v j (a • T + b • v i + c • v (i + 1)) ≠ 0) := by
  set p := a • T + b • v i + c • v (i + 1)
  have hi1 : i + 1 ≤ m := hi
  have hside : ∀ j, side T v j p = b * side T v j (v i) + c * side T v j (v (i + 1)) := fun j => by
    simp only [p, side, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    linear_combination (T.re + knot T v j * T.im) * hsum
  have hd0 := hF.depth_pos hi.le
  have hd1 := hF.depth_pos hi1
  have hpos : ∀ j ≤ i, 0 ≤ side T v j p ∧ (0 < c → 0 < side T v j p) := fun j hj => by
    rw [hside, hF.side_corner j hi.le, hF.side_corner j hi1]
    have h0 := mul_nonneg hb (mul_nonneg (sub_nonneg.2 (hF.knot_le hj hi.le)) hd0.le)
    have hlt := mul_pos (sub_pos.2 (hF.knot_lt' (show j < i + 1 by omega) hi1)) hd1
    exact ⟨by nlinarith, fun h => by nlinarith [mul_pos h hlt]⟩
  have hneg : ∀ j, i < j → j ≤ m → side T v j p ≤ 0 ∧ (0 < b → side T v j p < 0) :=
    fun j hj hjm => by
    rw [hside, hF.side_corner j hi.le, hF.side_corner j hi1]
    have h0 := mul_nonpos_of_nonneg_of_nonpos hc (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (hF.knot_le (show i + 1 ≤ j by omega) hjm)) hd1.le)
    have hlt := mul_neg_of_neg_of_pos (sub_neg.2 (hF.knot_lt' hj hjm)) hd0
    exact ⟨by nlinarith, fun h => by nlinarith [mul_neg_of_pos_of_neg h hlt]⟩
  refine ⟨?_, fun hb' hc' j hj => ?_⟩
  swap
  · rcases le_or_gt j i with h | h
    · exact ((hpos j h).2 hc').ne'
    · exact ((hneg j h hj).2 hb').ne
  have hsumj : ∑ j ∈ Finset.range (m + 1), jump T v m j * softPos 0 (side T v j p) =
      ∑ j ∈ Finset.range (i + 1), jump T v m j * side T v j p := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (show i + 1 ≤ m + 1 by omega))
      fun j hj hj' => ?_]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [softPos_zero, max_eq_right (hpos j (by simpa [Nat.lt_succ_iff] using hj)).1]
    · simp only [Finset.mem_range] at hj hj'
      rw [softPos_zero, max_eq_left (hneg j (by omega) (by omega)).1, mul_zero]
  -- the sum up to the ray `i` is the line through the two corners
  have hline := hF.pieceSlope_succ (p - T) (i := i) hi.le
  simp only [pieceSlope, Complex.sub_re, Complex.sub_im] at hline
  rw [hat, hsumj]
  have hsd : ∀ j, side T v j p = p.re - T.re + knot T v j * (p.im - T.im) := fun j => by
    simp only [side]
    ring
  simp only [hsd]
  have e0 : level T v i * (T.im - (v i).im) = 1 := div_mul_cancel₀ _ hd0.ne'
  have e1 : level T v (i + 1) * (T.im - (v (i + 1)).im) = 1 := div_mul_cancel₀ _ hd1.ne'
  have s0 := hF.side_corner i hi.le
  have s1 := hF.side_corner i hi1
  simp only [side] at s0 s1
  rw [hF.level_succ hi] at e1
  have him : p.im = a * T.im + b * (v i).im + c * (v (i + 1)).im := by simp [p]
  have hre : p.re = a * T.re + b * (v i).re + c * (v (i + 1)).re := by simp [p]
  rw [him, hre] at hline ⊢
  linear_combination hline - b * e0 - c * e1 - slope T v m i * b * s0 -
    slope T v m i * c * s1 + (level T v i * T.im - slope T v m i * (T.re + knot T v i * T.im) -
      1) * hsum

/-- **The piecewise linear map moves the apex.** -/
theorem IsFan.move_triangle (hF : IsFan T v m) (T' : ℂ) {i : ℕ} (hi : i < m) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    move T v m T' 0 0 (a • T + b • v i + c • v (i + 1)) =
      a • T' + b • v i + c • v (i + 1) := by
  rw [move, (hF.hat_triangle hi hb hc hsum).1, softPos_zero, max_eq_right ha, smul_sub]
  abel

/-- **Steeply below the polygon the hat is not positive.** -/
theorem IsFan.hat_below (hF : IsFan T v m) {i : ℕ} (hi : i < m) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hsum : b + c = 1) {p : ℂ}
    (hd : |p.re - (b • v i + c • v (i + 1)).re| ≤ (b • v i + c • v (i + 1)).im - p.im) :
    hat T v m 0 p ≤ 0 ∧
      (|p.re - (b • v i + c • v (i + 1)).re| < (b • v i + c • v (i + 1)).im - p.im →
        hat T v m 0 p < 0) := by
  set q := b • v i + c • v (i + 1) with hq
  have hq0 : hat T v m 0 q = 0 := by
    have := (hF.hat_triangle hi (a := 0) hb hc (by linarith)).1
    simpa [hq] using this
  have hqT : q.im ≤ T.im := by
    have h0 := mul_nonneg hb (hF.depth_pos hi.le).le
    have h1 := mul_nonneg hc (hF.depth_pos (show i + 1 ≤ m by omega)).le
    have hT : (b + c) * T.im = T.im := by rw [hsum, one_mul]
    simp [hq]
    linarith
  have hpT : p.im ≤ T.im := by linarith [abs_nonneg (p.re - q.re)]
  have hdown : ∀ k ≤ m + 1, pieceSlope T v m k (p - q) ≤ 0 ∧
      (|p.re - q.re| < q.im - p.im → pieceSlope T v m k (p - q) < 0) := fun k hk => by
    have h := hF.pieceSlope_down (d := p - q) (by simpa using hd) hk
    exact ⟨h.1, fun h' => h.2 (by simpa using h')⟩
  have hneg : ∀ k, pieceSlope T v m k (q - p) = -pieceSlope T v m k (p - q) := fun k => by
    rw [pieceSlope, pieceSlope, Complex.sub_im, Complex.sub_im, Complex.sub_re, Complex.sub_re,
      neg_sub', ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have key : ∀ B : ℝ, (∀ k ≤ m + 1, B ≤ pieceSlope T v m k (q - p)) → hat T v m 0 p ≤ -B :=
    fun B hB => by
    have h := hF.le_hat_line 0 hB zero_le_one hpT (by simpa using hqT)
    simp [hq0] at h
    linarith
  refine ⟨by simpa using key 0 fun k hk => by linarith [hneg k, (hdown k hk).1], fun h => ?_⟩
  obtain ⟨k₀, hk₀, hmin⟩ := (Finset.range (m + 2)).exists_min_image
    (fun k => pieceSlope T v m k (q - p)) ⟨0, by simp⟩
  have := key _ fun k hk => hmin k (Finset.mem_range.2 (by omega))
  linarith [hneg k₀, (hdown k₀ (by simpa [Nat.lt_succ_iff] using hk₀)).2 h]

/-! ### Smoothness -/

theorem contDiffAt_softPos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ f : E → ℝ}
    {x : E} (hσ : ContDiffAt ℝ ∞ σ x) (hf : ContDiffAt ℝ ∞ f x) (h : σ x ≠ 0 ∨ f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => softPos (σ y) (f y)) x := by
  have hne : f x ^ 2 + σ x ^ 2 ≠ 0 := by
    rcases h with h | h <;> positivity
  exact (hf.add (((hf.pow 2).add (hσ.pow 2)).sqrt hne)).div_const _

/-- **Where the move is smooth**: off the kinks, or where the radii are positive. -/
theorem contDiffAt_move {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ σ : E → ℝ}
    {w T' : E → ℂ} {x : E} (hρ : ContDiffAt ℝ ∞ ρ x) (hσ : ContDiffAt ℝ ∞ σ x)
    (hw : ContDiffAt ℝ ∞ w x) (hT' : ContDiffAt ℝ ∞ T' x)
    (hside : ρ x ≠ 0 ∨ ∀ j ≤ m, side T v j (w x) ≠ 0)
    (hhat : σ x ≠ 0 ∨ hat T v m (ρ x) (w x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => move T v m (T' y) (ρ y) (σ y) (w y)) x := by
  have hre := Complex.reCLM.contDiff.contDiffAt.comp x hw
  have him := Complex.imCLM.contDiff.contDiffAt.comp x hw
  have hhat' : ContDiffAt ℝ ∞ (fun y => hat T v m (ρ y) (w y)) x := by
    refine (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub him))).sub
      (ContDiffAt.sum fun j hj => contDiffAt_const.mul (contDiffAt_softPos hρ ?_ ?_))
    · exact (hre.sub contDiffAt_const).sub (contDiffAt_const.mul (contDiffAt_const.sub him))
    · exact hside.imp_right fun h => h j (by simpa [Nat.lt_succ_iff] using hj)
  exact hw.add ((contDiffAt_softPos hσ hhat' hhat).smul (hT'.sub contDiffAt_const))

end FieldTheoryResults.Orbifold.Fan

end
