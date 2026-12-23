/-
Discs embedded in the plane whose rim lies on a round circle.
-/
import Canon.Lemmas.CurveDiagram.DiscChart
import Canon.Lemmas.CurveDiagram.RimPoint
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Discs with a round rim

A closed disc embedded in the plane whose rim lies on a round circle holds every point inside this
circle, and on it. Otherwise the rim could be contracted in the plane without such a point. Along
the contraction the direction from the point to the moving point has a continuous logarithm, whose
imaginary part takes one value at two opposite points of the rim; these two points lie on one ray
from the point, and a ray from a point inside a round circle, or on it, meets the circle once away
from that point.

* `ComplementaryLemmas.RoundRim.radialPoint` : the point `t w` of the closed unit disc.
* `ComplementaryLemmas.RoundRim.mem_range_of_image_subset_sphere` : the points in a disc with a round rim.
-/

open Set Topology

namespace CurveDiagram

/-- A ray from a point `p` inside the circle of radius `r` about `0`, or on it, meets the
circle once away from `p`: two points `a`, `b` of the circle with `a ≠ p` and `b - p` a positive
multiple of `a - p` are equal. -/
theorem eq_of_sub_eq_smul_sub {p a b : ℂ} {r t : ℝ} (hp : ‖p‖ ≤ r) (hap : a ≠ p) (ha : ‖a‖ = r)
    (hb : ‖b‖ = r) (ht : 0 < t) (h : b - p = t • (a - p)) : a = b := by
  have hp2 : p.re ^ 2 + p.im ^ 2 ≤ r ^ 2 := by
    have h1 := Complex.sq_norm p
    rw [Complex.normSq_apply] at h1
    nlinarith [norm_nonneg p]
  have ha2 : a.re ^ 2 + a.im ^ 2 = r ^ 2 := by
    have h1 := Complex.sq_norm a
    rw [ha, Complex.normSq_apply] at h1
    nlinarith
  have hb2 : b.re ^ 2 + b.im ^ 2 = r ^ 2 := by
    have h1 := Complex.sq_norm b
    rw [hb, Complex.normSq_apply] at h1
    nlinarith
  have hre : b.re = p.re + t * (a.re - p.re) := by
    have h1 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h1
    linarith
  have him : b.im = p.im + t * (a.im - p.im) := by
    have h1 := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at h1
    linarith
  rw [hre, him] at hb2
  have key : (t - 1) * (r ^ 2 - (p.re ^ 2 + p.im ^ 2) +
      t * ((a.re - p.re) ^ 2 + (a.im - p.im) ^ 2)) = 0 := by
    linear_combination hb2 - t * ha2
  have hpos : 0 < r ^ 2 - (p.re ^ 2 + p.im ^ 2) +
      t * ((a.re - p.re) ^ 2 + (a.im - p.im) ^ 2) := by
    have h0 : 0 < (a.re - p.re) ^ 2 + (a.im - p.im) ^ 2 := by
      by_contra h0
      have h2 : (a.re - p.re) ^ 2 = 0 ∧ (a.im - p.im) ^ 2 = 0 :=
        (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
          (le_antisymm (not_lt.1 h0) (by positivity))
      exact hap (Complex.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2.1))
        (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2.2)))
    have h1 : 0 < t * ((a.re - p.re) ^ 2 + (a.im - p.im) ^ 2) := mul_pos ht h0
    linarith
  have ht1 : t = 1 := by
    rcases mul_eq_zero.1 key with h1 | h1
    · linarith
    · exact absurd h1 hpos.ne'
  refine Complex.ext ?_ ?_
  · rw [hre, ht1]
    ring
  · rw [him, ht1]
    ring

end CurveDiagram

namespace ComplementaryLemmas.RoundRim

open CurveDiagram

/-- The point `t w` of the closed unit disc of `ℂ`, for a time `t` of the unit interval and a point
`w` of the unit circle. At `t = 1` these are the points of the rim; at `t = 0` all of them are the
centre. -/
noncomputable def radialPoint (q : unitInterval × Circle) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨((q.1 : ℝ) : ℂ) * (q.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg q.1.2.1]
    exact q.1.2.2⟩

/-- The value of `radialPoint`, as a complex number. -/
theorem coe_radialPoint (q : unitInterval × Circle) :
    (radialPoint q : ℂ) = ((q.1 : ℝ) : ℂ) * (q.2 : ℂ) := rfl

/-- The points `t w` depend continuously on `t` and `w`. -/
theorem continuous_radialPoint : Continuous radialPoint := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- At time `0` the radial point is the centre, whatever the point of the circle. -/
theorem radialPoint_zero (w w' : Circle) : radialPoint (0, w) = radialPoint (0, w') :=
  Subtype.ext (by simp [coe_radialPoint])

/-- Opposite points of the rim are different points of the closed disc. -/
theorem radialPoint_exp_pi_mul_ne (w : Circle) :
    radialPoint (1, Circle.exp Real.pi * w) ≠ radialPoint (1, w) := fun h ↦ by
  have h1 := congrArg Subtype.val h
  rw [coe_radialPoint, coe_radialPoint, coe_exp_pi_mul] at h1
  simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul] at h1
  exact Circle.coe_ne_zero w (by linear_combination -h1 / 2)

/-- The radial points at time `1` are on the rim. -/
theorem norm_radialPoint_one (w : Circle) : ‖(radialPoint (1, w) : ℂ)‖ = 1 := by
  simp [coe_radialPoint, Circle.norm_coe]

/-- A disc embedded in the plane whose rim lies on the circle of radius `r` about `0` holds every
point inside this circle, and on it. -/
theorem mem_range_of_image_subset_sphere {e : Metric.closedBall (0 : ℂ) 1 → ℂ} (he : IsEmbedding e)
    {r : ℝ} (h : e '' {z | ‖(z : ℂ)‖ = 1} ⊆ Metric.sphere 0 r) {p : ℂ} (hp : ‖p‖ ≤ r) :
    p ∈ range e := by
  by_contra hpe
  have hrim : ∀ w : Circle, ‖e (radialPoint (1, w))‖ = r := fun w ↦
    mem_sphere_zero_iff_norm.1 (h (mem_image_of_mem e (norm_radialPoint_one w)))
  have hne0 : ∀ q, e (radialPoint q) - p ≠ 0 := fun q ↦ sub_ne_zero.2 fun h ↦ hpe ⟨_, h⟩
  let H : C(unitInterval × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun q ↦ ⟨e (radialPoint q) - p, hne0 q⟩,
      ((he.continuous.comp continuous_radialPoint).sub continuous_const).subtype_mk _⟩
  let f : C(Circle, ℂ) := .const _ (Complex.log (e (radialPoint (0, 1)) - p))
  have H0 : ∀ w, H (0, w) = ⟨Complex.exp (f w), Complex.exp_ne_zero _⟩ := fun w ↦
    Subtype.ext (by
      change e (radialPoint (0, w)) - p = Complex.exp (Complex.log (e (radialPoint (0, 1)) - p))
      rw [Complex.exp_log (hne0 _), radialPoint_zero w 1])
  let L : C(unitInterval × Circle, ℂ) := Complex.isCoveringMap_exp.liftHomotopy H f H0
  have hL : ∀ q, Complex.exp (L q) = e (radialPoint q) - p := fun q ↦
    congrArg Subtype.val (congr_fun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f H0) q)
  obtain ⟨w, hw⟩ := exists_exp_pi_mul_eq (fun w ↦ (L (1, w)).im)
    (Complex.continuous_im.comp (L.continuous.comp (continuous_const.prodMk continuous_id)))
  have hz : L (1, Circle.exp Real.pi * w) = L (1, w) +
      (((L (1, Circle.exp Real.pi * w)).re - (L (1, w)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using hw)
  have hab : e (radialPoint (1, Circle.exp Real.pi * w)) - p =
      Real.exp ((L (1, Circle.exp Real.pi * w)).re - (L (1, w)).re) •
        (e (radialPoint (1, w)) - p) := by
    rw [← hL, ← hL, hz, Complex.exp_add, Complex.real_smul, ← Complex.ofReal_exp, mul_comm]
    congr 2
    rw [← hz]
  exact radialPoint_exp_pi_mul_ne w (he.injective (eq_of_sub_eq_smul_sub hp
    (fun h ↦ hpe ⟨_, h⟩) (hrim _) (hrim _) (Real.exp_pos _) hab).symm)

/-- The rim of the round disc with centre `c` and radius `2 ‖r‖`. -/
theorem image_discChart (c : ℂ) {r : ℂ} (hr : r ≠ 0) :
    discChart c r '' {z | ‖(z : ℂ)‖ = 1} = Metric.sphere c (2 * ‖r‖) := by
  have hr' : 0 < 2 * ‖r‖ := by positivity
  ext x
  rw [mem_sphere_iff_norm]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [norm_discChart_sub, show ‖(z : ℂ)‖ = 1 from hz, mul_one]
  · intro hx
    obtain ⟨z, rfl⟩ : x ∈ range (discChart c r) := by
      rw [range_discChart c hr, mem_closedBall_iff_norm]
      exact hx.le
    rw [norm_discChart_sub] at hx
    exact ⟨z, (mul_eq_left₀ hr'.ne').1 hx, rfl⟩

end ComplementaryLemmas.RoundRim
