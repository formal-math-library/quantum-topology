/-
Coordinates on squares and rectangles about the origin.
-/
import Canon.Lemmas.Surface.PolygonSurface.HalfDisc
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Squares as discs

A rectangle about the origin goes to the closed unit disc along the rays from the origin.  For the
square a quarter turn and the mirror symmetries are respected, so the sides, each run at the time
given by the angle from the origin, go to four quarters of the circle, run uniformly.

## Main results

* `FloerAnalysis.Cells.boxHomeomorph`: the radial homeomorphism.
* `FloerAnalysis.Cells.squareCoord_squareSide`: the sides of the square on the circle.
-/

noncomputable section

open Set Metric Filter Topology Surface
open scoped Real

namespace FloerAnalysis.Cells

/-- The closed rectangle about the origin of half width `a` and half height `b`. -/
def box (a b : ℝ) : Set ℂ := Icc (-a) a ×ℂ Icc (-b) b

variable {a b : ℝ}

/-- A point of a rectangle, by its coordinates. -/
theorem mem_box {z : ℂ} : z ∈ box a b ↔ |z.re| ≤ a ∧ |z.im| ≤ b := by
  simp [box, Complex.mem_reProdIm, abs_le]

/-- An interior point of a rectangle, by its coordinates. -/
theorem mem_interior_box {z : ℂ} : z ∈ interior (box a b) ↔ |z.re| < a ∧ |z.im| < b := by
  simp [box, Complex.interior_reProdIm, Complex.mem_reProdIm, abs_lt]

/-- A rectangle is symmetric about the origin. -/
theorem neg_mem_box {z : ℂ} (hz : z ∈ box a b) : -z ∈ box a b := by
  simpa [mem_box] using hz

/-- A rectangle is compact. -/
theorem isCompact_box : IsCompact (box a b) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- A rectangle is convex. -/
theorem convex_box : Convex ℝ (box a b) :=
  ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

/-- A rectangle of positive sides surrounds the origin. -/
theorem box_mem_nhds (ha : 0 < a) (hb : 0 < b) : box a b ∈ 𝓝 (0 : ℂ) :=
  mem_interior_iff_mem_nhds.1 (mem_interior_box.2 (by simp [ha, hb]))

/-- The homeomorphism of the plane along the rays from the origin that carries a rectangle onto
the closed unit disc. -/
def boxHomeomorph (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ℂ ≃ₜ ℂ :=
  gaugeRescaleHomeomorph (box a b) (closedBall 0 1) convex_box (box_mem_nhds ha hb)
    (NormedSpace.isVonNBounded_of_isBounded ℝ isCompact_box.isBounded) (convex_closedBall 0 1)
    (closedBall_mem_nhds 0 one_pos)
    (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)

section

variable {ha : 0 < a} {hb : 0 < b}

/-- The radial homeomorphism carries the rectangle onto the disc. -/
theorem image_boxHomeomorph : boxHomeomorph a b ha hb '' box a b = closedBall 0 1 := by
  conv_lhs => rw [← isCompact_box.isClosed.closure_eq]
  exact (image_gaugeRescaleHomeomorph_closure _ _ _ _ _ _).trans isClosed_closedBall.closure_eq

/-- The radial homeomorphism carries the open rectangle onto the open disc. -/
theorem image_boxHomeomorph_interior :
    boxHomeomorph a b ha hb '' interior (box a b) = ball 0 1 :=
  (image_gaugeRescaleHomeomorph_interior _ _ _ _ _ _).trans (interior_closedBall _ one_ne_zero)

/-- The radial homeomorphism carries the edge of the rectangle onto the circle. -/
theorem image_boxHomeomorph_frontier :
    boxHomeomorph a b ha hb '' frontier (box a b) = sphere 0 1 := by
  rw [frontier, isCompact_box.isClosed.closure_eq, image_sdiff (Homeomorph.injective _),
    image_boxHomeomorph, image_boxHomeomorph_interior, closedBall_sdiff_ball]

/-- The radial homeomorphism commutes with the half turn. -/
theorem boxHomeomorph_neg (z : ℂ) :
    boxHomeomorph a b ha hb (-z) = -boxHomeomorph a b ha hb z := by
  show gaugeRescale _ _ _ = -gaugeRescale _ _ _
  rw [gaugeRescale_def, gaugeRescale_def, gauge_neg (fun x hx => neg_mem_box hx),
    gauge_neg (fun x hx => by simpa using hx), smul_neg]

/-- An edge point of the rectangle goes to its direction. -/
theorem boxHomeomorph_of_mem_frontier {z : ℂ} (hz : z ∈ frontier (box a b)) :
    boxHomeomorph a b ha hb z = ‖z‖⁻¹ • z := by
  have h1 : ‖boxHomeomorph a b ha hb z‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (image_boxHomeomorph_frontier ▸ mem_image_of_mem _ hz)
  obtain ⟨r, hr, he⟩ : ∃ r : ℝ, 0 ≤ r ∧ boxHomeomorph a b ha hb z = r • z :=
    ⟨_, div_nonneg (gauge_nonneg _) (gauge_nonneg _), gaugeRescale_def _ _ z⟩
  rw [he, norm_smul, Real.norm_of_nonneg hr] at h1
  rw [he, eq_inv_of_mul_eq_one_left h1]

end

/-- The point of the height `y` on the side `k` of the square of half width one: the bottom side,
turned `k` times by a quarter counterclockwise. -/
def squareSide (k : ℕ) (y : ℝ) : ℂ := Complex.I ^ k * (y - Complex.I)

/-- The time at which a point of a side is passed, given by the angle from the origin. -/
def sideTime (y : ℝ) : ℝ := 1 / 2 + 2 / π * Real.arctan y

/-- Mirrored points of a side have mirrored times. -/
theorem sideTime_neg (y : ℝ) : sideTime (-y) = 1 - sideTime y := by
  rw [sideTime, sideTime, Real.arctan_neg]
  ring

/-- The side ends at the time one. -/
@[simp] theorem sideTime_one : sideTime 1 = 1 := by
  rw [sideTime, Real.arctan_one]
  field_simp
  norm_num

/-- The side starts at the time zero. -/
@[simp] theorem sideTime_neg_one : sideTime (-1) = 0 := by
  rw [sideTime_neg, sideTime_one, sub_self]

/-- The time grows along the side. -/
theorem strictMono_sideTime : StrictMono sideTime := fun x y h => by
  unfold sideTime
  have := mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (div_pos two_pos Real.pi_pos)
  linarith

/-- The times of a side fill the unit interval. -/
theorem sideTime_mem_Icc {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : sideTime y ∈ Icc (0 : ℝ) 1 :=
  ⟨sideTime_neg_one ▸ strictMono_sideTime.monotone hy.1,
    sideTime_one ▸ strictMono_sideTime.monotone hy.2⟩

/-- The times of the inner points of a side are inner times. -/
theorem sideTime_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : sideTime y ∈ Ioo (0 : ℝ) 1 :=
  ⟨sideTime_neg_one ▸ strictMono_sideTime hy.1, sideTime_one ▸ strictMono_sideTime hy.2⟩

/-- The coordinates of a point of a side. -/
theorem squareSide_eq (y : ℝ) : squareSide 0 y = ⟨y, -1⟩ ∧ squareSide 1 y = ⟨1, y⟩ ∧ squareSide 2 y = ⟨-y, 1⟩ ∧
    squareSide 3 y = ⟨-1, -y⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [squareSide, pow_succ]

/-- The edge of the square consists of its four sides. -/
theorem exists_squareSide_eq {z : ℂ} (hz : z ∈ frontier (box 1 1)) :
    ∃ k < 4, ∃ y ∈ Icc (-1 : ℝ) 1, squareSide k y = z := by
  obtain ⟨hzb, hzi⟩ : z ∈ box 1 1 ∧ z ∉ interior (box 1 1) := by
    simpa [frontier, isCompact_box.isClosed.closure_eq] using hz
  obtain ⟨h1, h2⟩ := mem_box.1 hzb
  rw [mem_interior_box, not_and_or, not_lt, not_lt] at hzi
  have hre := abs_le.1 h1
  have him := abs_le.1 h2
  rcases hzi with h | h <;> rcases le_abs.1 h with h | h
  · exact ⟨1, by norm_num, z.im, him, by
      rw [(squareSide_eq z.im).2.1]; exact Complex.ext (by simp; linarith) rfl⟩
  · exact ⟨3, by norm_num, -z.im, ⟨by linarith, by linarith⟩, by
      rw [(squareSide_eq _).2.2.2]; exact Complex.ext (by simp; linarith) (by simp)⟩
  · exact ⟨2, by norm_num, -z.re, ⟨by linarith, by linarith⟩, by
      rw [(squareSide_eq _).2.2.1]; exact Complex.ext (by simp) (by simp; linarith)⟩
  · exact ⟨0, by norm_num, z.re, hre, by
      rw [(squareSide_eq _).1]; exact Complex.ext rfl (by simp; linarith)⟩

/-- The sides lie in the edge of the square. -/
theorem squareSide_mem_frontier (k : ℕ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    squareSide k y ∈ frontier (box 1 1) := by
  have hk : squareSide k y = squareSide (k % 4) y := by
    rw [squareSide, squareSide, ← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one,
      Nat.add_mul_mod_self_left, Nat.mod_mod]
  rw [hk, frontier, isCompact_box.isClosed.closure_eq, Set.mem_sdiff, mem_box, mem_interior_box]
  have hy' : |y| ≤ 1 := abs_le.2 hy
  obtain ⟨h0, h1, h2, h3⟩ := squareSide_eq y
  have := Nat.mod_lt k (show 4 > 0 by norm_num)
  interval_cases k % 4 <;> simp [h0, h1, h2, h3, hy']

/-- The coordinate of the square in the closed disc, with the start of the first side at one. -/
def squareCoord (z : ℂ) : ℂ := rim 4 (3 / 2) * boxHomeomorph 1 1 one_pos one_pos z

/-- A quarter of the round is the imaginary unit. -/
theorem rim_four_natCast (k : ℕ) : rim 4 k = Complex.I ^ k := by
  induction k with
  | zero => simp [rim]
  | succ k ih =>
    rw [Nat.cast_succ, rim_add, ih, pow_succ]
    congr 1
    rw [rim, Circle.coe_exp, show (((2 * π * 1 / (4 : ℕ) : ℝ)) : ℂ) = (π : ℂ) / 2 by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- A point of a side goes to the point of the circle at its time. -/
theorem squareCoord_squareSide (k : ℕ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    squareCoord (squareSide k y) = rim 4 (k + sideTime y) := by
  rw [squareCoord, boxHomeomorph_of_mem_frontier (squareSide_mem_frontier k hy),
    show (k : ℝ) + sideTime y = 3 / 2 + (k + (sideTime y - 3 / 2)) by ring, rim_add, rim_add,
    rim_four_natCast]
  congr 1
  have hn : ‖squareSide k y‖ = Real.sqrt (1 + y ^ 2) := by
    rw [squareSide, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_def,
      Complex.normSq_apply]
    simp
    ring_nf
  rw [hn, squareSide, ← mul_smul_comm]
  congr 1
  rw [rim, show 2 * π * (sideTime y - 3 / 2) / ((4 : ℕ) : ℝ) = Real.arctan y - π / 2 by
    rw [sideTime]; push_cast; field_simp; ring, Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two, Real.sin_arctan, Complex.smul_re,
      smul_eq_mul, div_eq_inv_mul]
    simp
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two, Real.cos_arctan]
    simp [Complex.real_smul]

/-- The coordinate is continuous. -/
theorem continuous_squareCoord : Continuous squareCoord :=
  continuous_const.mul (Homeomorph.continuous _)

/-- The coordinate commutes with the half turn. -/
theorem squareCoord_neg (z : ℂ) : squareCoord (-z) = -squareCoord z := by
  rw [squareCoord, squareCoord, boxHomeomorph_neg, mul_neg]

/-- The coordinate is injective. -/
theorem injective_squareCoord : Function.Injective squareCoord := fun z w h =>
  (boxHomeomorph 1 1 one_pos one_pos).injective
    (mul_left_cancel₀ (fun e => by simpa [e] using norm_rim 4 (3 / 2)) h)

/-- The coordinate has the size of the radial homeomorphism. -/
theorem norm_squareCoord (z : ℂ) :
    ‖squareCoord z‖ = ‖boxHomeomorph 1 1 one_pos one_pos z‖ := by
  rw [squareCoord, norm_mul, norm_rim, one_mul]

/-- The coordinate carries the square onto the disc. -/
theorem squareCoord_mem_closedBall {z : ℂ} (hz : z ∈ box 1 1) :
    squareCoord z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_squareCoord, ← mem_closedBall_zero_iff,
    ← image_boxHomeomorph (ha := one_pos) (hb := one_pos)]
  exact mem_image_of_mem _ hz

/-- The coordinate carries the open square into the open disc. -/
theorem squareCoord_mem_ball {z : ℂ} (hz : z ∈ interior (box 1 1)) :
    squareCoord z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_squareCoord, ← mem_ball_zero_iff,
    ← image_boxHomeomorph_interior (ha := one_pos) (hb := one_pos)]
  exact mem_image_of_mem _ hz

/-- Every point of the disc is a coordinate of the square. -/
theorem exists_squareCoord_eq {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    ∃ z ∈ box 1 1, squareCoord z = w := by
  have h1 : rim 4 (-(3 / 2)) * w ∈ closedBall (0 : ℂ) 1 := by
    simpa [mem_closedBall_zero_iff] using hw
  rw [← image_boxHomeomorph (ha := one_pos) (hb := one_pos)] at h1
  obtain ⟨z, hz, he⟩ := h1
  exact ⟨z, hz, by rw [squareCoord, he, ← mul_assoc, ← rim_add, add_neg_cancel, rim_zero, one_mul]⟩

end FloerAnalysis.Cells
