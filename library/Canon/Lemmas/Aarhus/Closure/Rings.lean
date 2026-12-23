/-
Nested rings around a box: the closure of vertical strands.
-/
import Canon.Lemmas.Aarhus.Closure.Vertical
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Nested rings

Vertical strands in the unit box, in the plane `y = 0`, are closed by concentric copies of one
smooth closed curve: in polar coordinates it has radius `1` away from the direction of the box and
runs along a vertical line near this direction.

* `Aarhus.Closure.ringSide`: the reciprocal of the radius.
* `Aarhus.Closure.nestedRing`: the copy through the strand over `p i`.
* `Aarhus.Closure.isClosurePicture_nestedRing`: the rings are a closure picture.
* `Aarhus.Closure.isVerticalAt_nestedRing`: they are vertical at the two faces of the box.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

/-- The reciprocal of the radius of the ring: `1` in the directions away from the box and `cos u`
in those near the box. -/
def ringSide (u : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * Real.cos u - 1) * (1 - Real.cos u)

theorem ringSide_pos (u : ℝ) : 0 < ringSide u := by
  rcases le_or_gt (4 * Real.cos u - 1) 0 with h | h
  · simp [ringSide, Real.smoothTransition.zero_of_nonpos h]
  · have h1 := mul_le_of_le_one_left (sub_nonneg.2 (Real.cos_le_one u))
      (Real.smoothTransition.le_one (4 * Real.cos u - 1))
    rw [ringSide]
    linarith

theorem ringSide_of_half_le {u : ℝ} (h : 1 / 2 ≤ Real.cos u) : ringSide u = Real.cos u := by
  rw [ringSide, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem contDiff_ringSide : ContDiff ℝ ∞ ringSide :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul Real.contDiff_cos).sub contDiff_const)).mul
      (contDiff_const.sub Real.contDiff_cos))

variable {n : ℕ} {p : Fin n → ℝ} {h : ℝ}

/-- The ring through the strand over `p i`: it runs down this strand at the angles near `0`. -/
def nestedRing (p : Fin n → ℝ) (h : ℝ) (i : Fin n) (u : ℝ) : ℝ × ℝ × ℝ :=
  (1 + h - (1 + h - p i) * (Real.cos u / ringSide u), 0,
    h / 2 - (1 + h - p i) * (Real.sin u / ringSide u))

theorem nestedRing_of_half_le (i : Fin n) {u : ℝ} (hu : 1 / 2 ≤ Real.cos u) :
    nestedRing p h i u = (p i, 0, h / 2 - (1 + h - p i) * Real.tan u) := by
  have h0 : Real.cos u ≠ 0 := by linarith
  rw [nestedRing, ringSide_of_half_le hu, div_self h0, ← Real.tan_eq_sin_div_cos]
  simp

/-- The rings are disjoint smooth closed curves. -/
theorem isLinkCurves_nestedRing (hinj : Injective p) (hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hh : 0 < h) : IsLinkCurves (nestedRing p h) := by
  have hR : ∀ i, 0 < 1 + h - p i := fun i => by linarith [(hmem i).2]
  have hs : ∀ u, ringSide u ≠ 0 := fun u => (ringSide_pos u).ne'
  have hc : ∀ i, ContDiff ℝ ∞ (nestedRing p h i) := fun i =>
    (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.div contDiff_ringSide hs))).prodMk
      (contDiff_const.prodMk
        (contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.div contDiff_ringSide hs))))
  refine ⟨hc, fun i u => ?_, fun i u hd => ?_, fun i j s t he => ?_⟩
  · simp only [nestedRing, ringSide, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hγ := ((hc i).differentiable (by simp) u).hasDerivAt
    rw [hd] at hγ
    obtain ⟨hx, -, hz⟩ := TangleB.hasDerivAt_coords hγ
    have hg := ((contDiff_ringSide.differentiable (by simp)) u).hasDerivAt
    have h1 := (((hx.const_sub (1 + h)).div_const (1 + h - p i)).mul hg).unique
      ((Real.hasDerivAt_cos u).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        simp [nestedRing, (hR i).ne', hs x]))
    have h2 := (((hz.const_sub (h / 2)).div_const (1 + h - p i)).mul hg).unique
      ((Real.hasDerivAt_sin u).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        simp [nestedRing, (hR i).ne', hs x]))
    have h3 := Real.sin_sq_add_cos_sq u
    simp only [nestedRing, Prod.fst_zero, Prod.snd_zero, neg_zero, zero_div, zero_mul, zero_add,
      sub_sub_cancel, mul_div_cancel_left₀ _ (hR i).ne'] at h1 h2
    have h4 : Real.sin u * -Real.sin u = Real.cos u * Real.cos u := by
      rw [← h1]
      nth_rewrite 3 [← h2]
      ring
    nlinarith
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    replace e2 := (Prod.ext_iff.1 e2).2
    have ha : 0 < (1 + h - p i) / ringSide s := div_pos (hR i) (ringSide_pos s)
    have hb : 0 < (1 + h - p j) / ringSide t := div_pos (hR j) (ringSide_pos t)
    have c1 : (1 + h - p i) / ringSide s * Real.cos s =
        (1 + h - p j) / ringSide t * Real.cos t := by
      simp only [nestedRing] at e1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
      linarith
    have c2 : (1 + h - p i) / ringSide s * Real.sin s =
        (1 + h - p j) / ringSide t * Real.sin t := by
      simp only [nestedRing] at e2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
      linarith
    have hab : (1 + h - p i) / ringSide s = (1 + h - p j) / ringSide t := by
      refine (sq_eq_sq₀ ha.le hb.le).1 ?_
      have s1 := Real.sin_sq_add_cos_sq s
      have s2 := Real.sin_sq_add_cos_sq t
      calc _ = ((1 + h - p i) / ringSide s * Real.sin s) ^ 2 +
            ((1 + h - p i) / ringSide s * Real.cos s) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, s1, mul_one]
        _ = _ := by rw [c1, c2, mul_pow, mul_pow, ← mul_add, s2, mul_one]
    rw [hab] at c1 c2
    have hcos := mul_left_cancel₀ hb.ne' c1
    have hsin := mul_left_cancel₀ hb.ne' c2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
    rw [show ringSide s = ringSide t by simp only [ringSide, hcos], div_left_inj' (hs t)] at hab
    exact ⟨hinj (by linarith), k, by rw [hk]; ring⟩

/-- The angle at which the ring over `p i` crosses the bottom face. -/
def ringAngle (p : Fin n → ℝ) (h : ℝ) (i : Fin n) : ℝ :=
  Real.arctan (h / (2 * (1 + h - p i)))

theorem ringAngle_pos (hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (i : Fin n) :
    0 < ringAngle p h i :=
  Real.arctan_pos.2 (div_pos hh (by linarith [(hmem i).2]))

theorem ringAngle_le (hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (i : Fin n) :
    ringAngle p h i ≤ π / 4 := by
  rw [ringAngle, ← Real.arctan_one]
  refine Real.arctan_strictMono.monotone ((div_le_one ?_).2 ?_) <;> linarith [(hmem i).2]

theorem half_lt_cos (hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (i : Fin n) {u : ℝ}
    (hu : |u| ≤ ringAngle p h i) : 1 / 2 < Real.cos u := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg u) ?_ ?_ <;>
    linarith [ringAngle_le hmem hh i, Real.pi_pos]

/-- The rings are a closure picture. -/
theorem isClosurePicture_nestedRing (hinj : Injective p) (hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hh : 0 < h) :
    IsClosurePicture p h (nestedRing p h) (fun i => -ringAngle p h i) (ringAngle p h) := by
  have hR : ∀ i, 0 < 1 + h - p i := fun i => by linarith [(hmem i).2]
  have hα := ringAngle_pos hmem hh
  have hα4 := ringAngle_le hmem hh
  have hπ := Real.pi_pos
  have htan : ∀ i, (1 + h - p i) * Real.tan (ringAngle p h i) = h / 2 := fun i => by
    rw [ringAngle, Real.tan_arctan]
    have := (hR i).ne'
    field_simp
  refine ⟨isLinkCurves_nestedRing hinj hmem hh, hh, hinj, hmem, fun i => by linarith [hα i],
    fun i => by linarith [hα4 i], fun i => ?_, fun i => ?_, fun i t ht => ?_, fun i t ht => ?_⟩
  · rw [nestedRing_of_half_le i (half_lt_cos hmem hh i (by rw [abs_neg, abs_of_pos (hα i)])).le,
      Real.tan_neg, mul_neg, htan]
    simp
  · rw [nestedRing_of_half_le i (half_lt_cos hmem hh i (by rw [abs_of_pos (hα i)])).le, htan]
    simp
  · rw [nestedRing_of_half_le i (half_lt_cos hmem hh i (abs_le.2 ⟨ht.1.le, ht.2.le⟩)).le]
    have h1 := mul_lt_mul_of_pos_left (Real.tan_lt_tan_of_lt_of_lt_pi_div_two
      (by linarith [ht.1, hα4 i]) (by linarith [hα4 i]) ht.2) (hR i)
    have h2 := mul_lt_mul_of_pos_left (Real.tan_lt_tan_of_lt_of_lt_pi_div_two
      (by linarith [hα4 i]) (by linarith [ht.2, hα4 i]) ht.1) (hR i)
    rw [htan] at h1
    rw [Real.tan_neg, mul_neg, htan] at h2
    exact ⟨(hmem i).1, (hmem i).2, by norm_num, by norm_num, by linarith, by linarith⟩
  · refine ⟨rfl, fun ⟨⟨_, hx⟩, hz0, hz1⟩ => ?_⟩
    have hg := ringSide_pos t
    simp only [nestedRing] at hx hz0 hz1
    -- the point lies in a direction near the box
    have h1 : h * ringSide t ≤ (1 + h - p i) * Real.cos t := by
      rw [← le_div_iff₀ hg, mul_div_assoc]
      linarith
    have h2 : |(1 + h - p i) * Real.sin t| ≤ h / 2 * ringSide t := by
      rw [← abs_of_pos hg, ← div_le_iff₀ (abs_pos.2 hg.ne'), ← abs_div, mul_div_assoc]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hcos : 0 < Real.cos t :=
      (mul_pos_iff_of_pos_left (hR i)).1 ((mul_pos hh hg).trans_le h1)
    have h3 : |Real.sin t| ≤ Real.cos t / 2 := by
      rw [abs_mul, abs_of_pos (hR i)] at h2
      refine le_of_mul_le_mul_left ?_ (hR i)
      linarith
    have h4 : 1 / 2 ≤ Real.cos t := by
      have := Real.sin_sq_add_cos_sq t
      have := sq_le_sq' (by linarith [abs_nonneg (Real.sin t)]) h3
      rw [sq_abs] at this
      nlinarith
    have hz : (1 + h - p i) * (Real.sin t / ringSide t) = (1 + h - p i) * Real.tan t := by
      rw [ringSide_of_half_le h4, Real.tan_eq_sin_div_cos]
    rw [hz] at hz0 hz1
    rcases lt_or_ge t (π / 2) with ht2 | ht2
    · have := mul_lt_mul_of_pos_left (Real.tan_lt_tan_of_lt_of_lt_pi_div_two
        (by linarith [hα i]) ht2 ht.1) (hR i)
      rw [htan] at this
      linarith
    · have ht3 : π + π / 2 < t := by
        by_contra hle
        exact hcos.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le ht2 (not_lt.1 hle))
      have := mul_lt_mul_of_pos_left (Real.tan_lt_tan_of_lt_of_lt_pi_div_two
        (x := t - 2 * π) (y := -ringAngle p h i) (by linarith) (by linarith [hα i])
        (by linarith [ht.2])) (hR i)
      rw [Real.tan_neg, mul_neg, htan, Real.tan_eq_sin_div_cos, Real.sin_sub_two_pi,
        Real.cos_sub_two_pi, ← Real.tan_eq_sin_div_cos] at this
      linarith

/-- The rings are vertical where they cross the faces of the box. -/
theorem isVerticalAt_nestedRing (hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (i : Fin n) {u : ℝ}
    (hu : |u| ≤ ringAngle p h i) : IsVerticalAt (nestedRing p h i) (p i) u := by
  have hcos := half_lt_cos hmem hh i hu
  have hev : ∀ᶠ t in 𝓝 u, nestedRing p h i t = (p i, 0, h / 2 - (1 + h - p i) * Real.tan t) :=
    (Real.continuous_cos.continuousAt.eventually_const_lt hcos).mono fun t ht =>
      nestedRing_of_half_le i ht.le
  refine ⟨?_, hev.mono fun t ht => by simp [ht]⟩
  have hR : 0 < 1 + h - p i := by linarith [(hmem i).2]
  have hc : Real.cos u ≠ 0 := by linarith
  have hd := ((Real.hasDerivAt_tan hc).const_mul (1 + h - p i)).const_sub (h / 2)
  rw [EventuallyEq.deriv_eq (hev.mono fun t ht => show height (nestedRing p h i) t = _ by
    rw [height, ht]), hd.deriv]
  exact neg_neg_of_pos (mul_pos hR (by positivity))

end Aarhus.Closure

end
