/-
Polar coordinates of a half plane by the tangent of the half angle.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polar coordinates by the tangent of the half angle, and twists

A point `z` of the plane off the closed negative first axis is given by its norm and by
`z 1 / (z 0 + ‖z‖)`, the tangent of half its angle, which is in `[-1, 1]` exactly on the closed
half plane `0 ≤ z 0`. A twist moves this number affinely, by an amount depending on the norm.

## Main definitions

* `HalfPolar.domain`, `HalfPolar.slope`, `HalfPolar.point`: the coordinates and their inverse;
* `HalfPolar.twist`, `HalfPolar.untwist`: the twist and its inverse.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HalfPolar

/-- The plane off the closed negative first axis. -/
def domain : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 + ‖z‖}

/-- The tangent of half the angle. -/
def slope (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 1 / (z 0 + ‖z‖)

/-- The point of norm `r` at which the tangent of half the angle is `m`. -/
def point (r m : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (1 - m ^ 2) / (1 + m ^ 2), r * (2 * m) / (1 + m ^ 2)]

theorem isOpen_domain : IsOpen domain := isOpen_lt continuous_const (by fun_prop)

theorem ne_zero {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ domain) : z ≠ 0 := by
  rintro rfl
  simp [domain] at hz

theorem norm_sq (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The closed half plane without the origin is in the domain. -/
theorem mem_domain {z : EuclideanSpace ℝ (Fin 2)} (h : 0 ≤ z 0) (hz : z ≠ 0) : z ∈ domain :=
  add_pos_of_nonneg_of_pos h (norm_pos_iff.2 hz)

theorem abs_slope_le {z : EuclideanSpace ℝ (Fin 2)} (h : 0 ≤ z 0) : |slope z| ≤ 1 := by
  rw [slope, abs_div, abs_of_nonneg (add_nonneg h (norm_nonneg z))]
  refine div_le_one_of_le₀ ?_ (add_nonneg h (norm_nonneg z))
  have := norm_sq z
  nlinarith [norm_nonneg z, abs_nonneg (z 1), sq_abs (z 1)]

theorem abs_slope_lt {z : EuclideanSpace ℝ (Fin 2)} (h : 0 < z 0) : |slope z| < 1 := by
  rw [slope, abs_div, abs_of_nonneg (add_nonneg h.le (norm_nonneg z)),
    div_lt_one (add_pos_of_pos_of_nonneg h (norm_nonneg z))]
  have := norm_sq z
  nlinarith [norm_nonneg z, abs_nonneg (z 1), sq_abs (z 1)]

theorem point_norm_slope {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ domain) :
    point ‖z‖ (slope z) = z := by
  have hD : 0 < z 0 + ‖z‖ := hz
  have hN : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero hz)
  have hsq := norm_sq z
  have h1 : 1 + slope z ^ 2 = 2 * ‖z‖ / (z 0 + ‖z‖) := by
    rw [slope]
    field_simp
    linear_combination -hsq
  have h2 : 1 - slope z ^ 2 = 2 * z 0 / (z 0 + ‖z‖) := by
    rw [slope]
    field_simp
    linear_combination hsq
  ext i
  fin_cases i
  · simp only [point, h1, h2]
    simp
    field_simp
  · simp only [point, h1]
    simp [slope]
    field_simp

theorem norm_point {r : ℝ} (hr : 0 ≤ r) (m : ℝ) : ‖point r m‖ = r := by
  have h : ‖point r m‖ ^ 2 = r ^ 2 := by
    rw [norm_sq]
    simp [point]
    field_simp
    ring
  exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 h

theorem point_mem_domain {r : ℝ} (hr : 0 < r) (m : ℝ) : point r m ∈ domain := by
  have h : point r m 0 + r = 2 * r / (1 + m ^ 2) := by
    simp [point]
    field_simp
    ring
  show 0 < point r m 0 + ‖point r m‖
  rw [norm_point hr.le, h]
  positivity

theorem slope_point {r : ℝ} (hr : 0 < r) (m : ℝ) : slope (point r m) = m := by
  have h : point r m 0 + r = 2 * r / (1 + m ^ 2) := by
    simp [point]
    field_simp
    ring
  rw [slope, norm_point hr.le, h]
  simp [point]
  field_simp

theorem point_apply_zero_nonneg {r m : ℝ} (hr : 0 ≤ r) (hm : |m| ≤ 1) : 0 ≤ point r m 0 := by
  have : m ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one m).2 hm
  simp [point]
  exact div_nonneg (mul_nonneg hr (by linarith)) (by positivity)

theorem point_apply_zero_pos {r m : ℝ} (hr : 0 < r) (hm : |m| < 1) : 0 < point r m 0 := by
  have : m ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one m).2 hm
  simp [point]
  exact div_pos (mul_pos hr (by linarith)) (by positivity)

theorem smul_point (c r m : ℝ) : c • point r m = point (c * r) m := by
  ext i
  fin_cases i <;> simp [point] <;> ring

theorem smul_mem_domain {c : ℝ} (hc : 0 < c) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ domain) :
    c • z ∈ domain := by
  show 0 < (c • z) 0 + ‖c • z‖
  rw [norm_smul, Real.norm_of_nonneg hc.le, PiLp.smul_apply, smul_eq_mul, ← mul_add]
  exact mul_pos hc hz

theorem slope_smul {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 2)) :
    slope (c • z) = slope z := by
  simp only [slope, norm_smul, Real.norm_of_nonneg hc.le, PiLp.smul_apply, smul_eq_mul, ← mul_add]
  exact mul_div_mul_left _ _ hc.ne'

/-- For two points of the half plane the frame is positive exactly when the second has the larger
slope. -/
theorem det_pos_iff {u w : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ domain) (hu0 : 0 < u 0)
    (hw : w ∈ domain) (hw0 : 0 < w 0) : 0 < u 0 * w 1 - w 0 * u 1 ↔ slope u < slope w := by
  set a := slope u with ha
  set b := slope w with hb
  have hr : 0 < ‖u‖ := norm_pos_iff.2 (ne_zero hu)
  have hs : 0 < ‖w‖ := norm_pos_iff.2 (ne_zero hw)
  have hab : 0 < 1 + a * b := by
    have := abs_lt.1 (abs_slope_lt hu0)
    have := abs_lt.1 (abs_slope_lt hw0)
    nlinarith
  rw [← point_norm_slope hu, ← point_norm_slope hw, ← ha, ← hb]
  have e : point ‖u‖ a 0 * point ‖w‖ b 1 - point ‖w‖ b 0 * point ‖u‖ a 1 =
      2 * ‖u‖ * ‖w‖ * (1 + a * b) / ((1 + a ^ 2) * (1 + b ^ 2)) * (b - a) := by
    simp [point]
    field_simp
    ring
  rw [e, mul_pos_iff_of_pos_left (by positivity), sub_pos]

theorem contDiffOn_slope : ContDiffOn ℝ ∞ slope domain :=
  (contDiff_piLp_apply 2).contDiffOn.div
    ((contDiff_piLp_apply 2).contDiffOn.add fun _ hz =>
      (contDiffAt_norm ℝ (ne_zero hz)).contDiffWithinAt) fun _ hz => ne_of_gt hz

theorem contDiff_point : ContDiff ℝ ∞ fun p : ℝ × ℝ => point p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [point] using (show ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * (1 - p.2 ^ 2) / (1 + p.2 ^ 2) from
      ContDiff.div (by fun_prop) (by fun_prop) fun p => by positivity)
  · simpa [point] using (show ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * (2 * p.2) / (1 + p.2 ^ 2) from
      ContDiff.div (by fun_prop) (by fun_prop) fun p => by positivity)

/-- The twist by `a` towards `σ`: at the norm `r` the slope moves by the part `a r` of the way
to `σ`. -/
def twist (σ : ℝ) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  point ‖z‖ ((1 - a ‖z‖) * slope z + a ‖z‖ * σ)

/-- The inverse of the twist. -/
def untwist (σ : ℝ) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  point ‖z‖ ((slope z - a ‖z‖ * σ) / (1 - a ‖z‖))

variable {σ : ℝ} {a : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}

@[simp] theorem norm_twist : ‖twist σ a z‖ = ‖z‖ := norm_point (norm_nonneg z) _

theorem twist_mem_domain (hz : z ∈ domain) : twist σ a z ∈ domain :=
  point_mem_domain (norm_pos_iff.2 (ne_zero hz)) _

theorem slope_twist (hz : z ∈ domain) :
    slope (twist σ a z) = (1 - a ‖z‖) * slope z + a ‖z‖ * σ :=
  slope_point (norm_pos_iff.2 (ne_zero hz)) _

theorem twist_of_eq_zero (hz : z ∈ domain) (h : a ‖z‖ = 0) : twist σ a z = z := by
  simp [twist, h, point_norm_slope hz]

theorem untwist_twist (hz : z ∈ domain) (h : a ‖z‖ ≠ 1) : untwist σ a (twist σ a z) = z := by
  rw [untwist, norm_twist, slope_twist hz, add_sub_cancel_right,
    mul_div_cancel_left₀ _ (sub_ne_zero.2 h.symm), point_norm_slope hz]

/-- The twist by a constant commutes with positive multiples. -/
theorem twist_smul {c : ℝ} (hc : 0 < c) {e : ℝ} (h : a ‖c • z‖ = e) :
    twist σ a (c • z) = c • twist σ (fun _ => e) z := by
  rw [twist, twist, h, slope_smul hc, smul_point, norm_smul, Real.norm_of_nonneg hc.le]

/-- The twist depends smoothly on the point and on a parameter of the amount. -/
theorem contDiffOn_twist {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {A : P × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) :
    ContDiffOn ℝ ∞ (fun p : P × EuclideanSpace ℝ (Fin 2) => twist σ (fun r => A (p.1, r)) p.2)
      (univ ×ˢ domain) := by
  have hn : ContDiffOn ℝ ∞ (fun p : P × EuclideanSpace ℝ (Fin 2) => ‖p.2‖) (univ ×ˢ domain) :=
    fun p hp => ((contDiffAt_norm ℝ (ne_zero hp.2)).comp p contDiffAt_snd).contDiffWithinAt
  have ha : ContDiffOn ℝ ∞ (fun p : P × EuclideanSpace ℝ (Fin 2) => A (p.1, ‖p.2‖))
      (univ ×ˢ domain) := hA.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hn)
  have hs : ContDiffOn ℝ ∞ (fun p : P × EuclideanSpace ℝ (Fin 2) => slope p.2) (univ ×ˢ domain) :=
    contDiffOn_slope.comp contDiff_snd.contDiffOn fun p hp => hp.2
  exact contDiff_point.comp_contDiffOn
    (hn.prodMk (((contDiffOn_const.sub ha).mul hs).add (ha.mul contDiffOn_const)))

theorem contDiffOn_untwist (ha : ContDiff ℝ ∞ a) (h1 : ∀ r, a r ≠ 1) :
    ContDiffOn ℝ ∞ (untwist σ a) domain := by
  have hn : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖) domain :=
    fun z hz => (contDiffAt_norm ℝ (ne_zero hz)).contDiffWithinAt
  have hb := ha.comp_contDiffOn hn
  exact contDiff_point.comp_contDiffOn (hn.prodMk
    ((contDiffOn_slope.sub (hb.mul contDiffOn_const)).div (contDiffOn_const.sub hb)
      fun z _ => sub_ne_zero.2 (h1 _).symm))

theorem twist_apply_zero_nonneg (h0 : 0 ≤ z 0) (hσ : |σ| ≤ 1)
    (ha : a ‖z‖ ∈ Icc (0 : ℝ) 1) : 0 ≤ twist σ a z 0 := by
  refine point_apply_zero_nonneg (norm_nonneg z) ?_
  have h := abs_le.1 (abs_slope_le h0)
  have hs := abs_le.1 hσ
  rw [abs_le]
  constructor <;> nlinarith [ha.1, ha.2]

theorem twist_apply_zero_pos (hz : z ∈ domain) (h0 : 0 ≤ z 0) (hσ : |σ| < 1)
    (ha : a ‖z‖ ∈ Ioc (0 : ℝ) 1) : 0 < twist σ a z 0 := by
  refine point_apply_zero_pos (norm_pos_iff.2 (ne_zero hz)) ?_
  have h := abs_le.1 (abs_slope_le h0)
  have hs := abs_lt.1 hσ
  rw [abs_lt]
  constructor <;> nlinarith [ha.1, ha.2]

theorem twist_apply_zero_pos_of_pos (h0 : 0 < z 0) (hσ : |σ| < 1)
    (ha : a ‖z‖ ∈ Icc (0 : ℝ) 1) : 0 < twist σ a z 0 := by
  rcases ha.1.eq_or_lt with h | h
  · rwa [twist_of_eq_zero (mem_domain h0.le fun e => by simp [e] at h0) h.symm]
  · exact twist_apply_zero_pos (mem_domain h0.le fun e => by simp [e] at h0) h0.le hσ ⟨h, ha.2⟩

end HalfPolar
