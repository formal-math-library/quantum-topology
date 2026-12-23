/-
Caps of the 3-sphere on the half planes through a unit of the second coordinate.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Radial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Standard caps and their pushed copies

For a unit complex number `e` the cap `{(z, τ e) ∈ S³ | 1/2 ≤ τ}` is a smooth disc bounded by the
circle `w = e / 2`.  Pushed to the radius `1/2` and joined radially to its circle, it is carried
onto the flat disc `w = e / 2` by the radial slide.

## Main definitions and results

* `Kirby.Straightening.cap`, `Kirby.Straightening.capInv`
* `Kirby.Straightening.image_cap_closedBall`
* `Kirby.Straightening.pushedCap`, `Kirby.Straightening.image_slide_pushedCap`
-/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace Kirby.Straightening

/-- The denominator of the parametrisation of a cap. -/
def capDen (u : ℂ) : ℝ := 1 + ‖u‖ ^ 2 / 3

/-- The parametrisation of the cap of `e` by stereographic coordinates. -/
def cap (e u : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  join ((2 / (√3 * capDen u)) • u) (((2 - capDen u) / capDen u) • e)

/-- A left inverse of the parametrisation of a cap. -/
def capInv (e : ℂ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (√3 / (1 + ((secondCoord x).re * e.re + (secondCoord x).im * e.im))) • firstCoord x

/-- The denominator is at least one. -/
theorem one_le_capDen (u : ℂ) : 1 ≤ capDen u := le_add_of_nonneg_right (by positivity)

variable {e : ℂ}

/-- A cap lies in the sphere. -/
theorem norm_cap (he : ‖e‖ = 1) (u : ℂ) : ‖cap e u‖ = 1 := by
  have hd : 0 < capDen u := zero_lt_one.trans_le (one_le_capDen u)
  have h : ‖cap e u‖ ^ 2 = 1 := by
    rw [cap, norm_sq_join, norm_smul, norm_smul, he, mul_one, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), div_mul_eq_mul_div,
      div_add_div _ _ (by positivity) (by positivity), div_eq_one_iff_eq (by positivity)]
    rw [capDen]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The parametrisation of a cap is smooth. -/
theorem contDiff_cap (e : ℂ) : ContDiff ℝ ∞ (cap e) := by
  have hd : ContDiff ℝ ∞ capDen :=
    contDiff_const.add ((contDiff_id.norm_sq ℝ).div_const 3)
  have h0 : ∀ u, capDen u ≠ 0 := fun u => (zero_lt_one.trans_le (one_le_capDen u)).ne'
  exact contDiff_join.comp (((contDiff_const.div (contDiff_const.mul hd) fun u =>
      mul_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne' (h0 u)).smul contDiff_id).prodMk
    (((contDiff_const.sub hd).div hd h0).smul contDiff_const))

/-- The inner product of a multiple of a unit with the unit. -/
theorem smul_unit_dot (he : ‖e‖ = 1) (t : ℝ) :
    (t • e).re * e.re + (t • e).im * e.im = t := by
  have h : e.re * e.re + e.im * e.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, he, one_pow]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination t * h

/-- The left inverse of a cap. -/
theorem capInv_cap (he : ‖e‖ = 1) (u : ℂ) : capInv e (cap e u) = u := by
  have hd : 0 < capDen u := zero_lt_one.trans_le (one_le_capDen u)
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [capInv, cap, firstCoord_join, secondCoord_join, smul_unit_dot he, smul_smul,
    show 1 + (2 - capDen u) / capDen u = 2 / capDen u by field_simp; ring,
    show √3 / (2 / capDen u) * (2 / (√3 * capDen u)) = 1 by field_simp, one_smul]

/-- The left inverse is differentiable at the points of the cap. -/
theorem differentiableAt_capInv (he : ‖e‖ = 1) (u : ℂ) :
    DifferentiableAt ℝ (capInv e) (cap e u) := by
  have hd : 0 < capDen u := zero_lt_one.trans_le (one_le_capDen u)
  have h1 := (contDiff_firstCoord.differentiable (by simp)) (cap e u)
  have h2 := (contDiff_secondCoord.differentiable (by simp)) (cap e u)
  have h3 : DifferentiableAt ℝ
      (fun x => 1 + ((secondCoord x).re * e.re + (secondCoord x).im * e.im)) (cap e u) :=
    (differentiableAt_const _).add
      (((Complex.reCLM.differentiableAt.comp _ h2).mul (differentiableAt_const _)).add
        ((Complex.imCLM.differentiableAt.comp _ h2).mul (differentiableAt_const _)))
  have h4 : DifferentiableAt ℝ
      (fun x => √3 / (1 + ((secondCoord x).re * e.re + (secondCoord x).im * e.im))) (cap e u) :=
    by
      simp only [div_eq_mul_inv]
      refine (differentiableAt_const _).mul (h3.inv ?_)
      simp only [cap, secondCoord_join]
      rw [smul_unit_dot he,
        show 1 + (2 - capDen u) / capDen u = 2 / capDen u by field_simp; ring]
      positivity
  exact h4.smul h1

/-- The cap on the closed disc: the points of the sphere over `τ e` with `1/2 ≤ τ`. -/
theorem image_cap_closedBall (he : ‖e‖ = 1) :
    cap e '' closedBall 0 1 = {x | ‖x‖ = 1 ∧ ∃ τ : ℝ, 1 / 2 ≤ τ ∧ secondCoord x = τ • e} := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    have hd : 0 < capDen u := zero_lt_one.trans_le (one_le_capDen u)
    refine ⟨norm_cap he u, (2 - capDen u) / capDen u, ?_, secondCoord_join _ _⟩
    rw [le_div_iff₀ hd, capDen]
    nlinarith [norm_nonneg u]
  · rintro ⟨hx, τ, hτ, hw⟩
    have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    have hq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hz : ‖firstCoord x‖ ^ 2 = 1 - τ ^ 2 := by
      have h := norm_sq_eq x
      rw [hx, hw, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at h
      linarith
    set u := (√3 / (1 + τ)) • firstCoord x with hu
    have hnu : ‖u‖ ^ 2 = 3 * (1 - τ) / (1 + τ) := by
      rw [hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hz, div_pow, hq]
      field_simp
      ring
    have hd : capDen u = 2 / (1 + τ) := by
      rw [capDen, hnu]
      field_simp
      ring
    refine ⟨u, mem_closedBall_zero_iff.2 ?_, ext_coords ?_ ?_⟩
    · have : 3 * (1 - τ) / (1 + τ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      nlinarith [norm_nonneg u]
    · rw [cap, firstCoord_join, hd, hu, smul_smul,
        show 2 / (√3 * (2 / (1 + τ))) * (√3 / (1 + τ)) = 1 by field_simp, one_smul]
    · rw [cap, secondCoord_join, hd, hw,
        show (2 - 2 / (1 + τ)) / (2 / (1 + τ)) = τ by field_simp; ring]

/-- The circle of a cap is the round circle over `e / 2`. -/
theorem image_cap_sphere (he : ‖e‖ = 1) :
    cap e '' sphere 0 1 = {x | ‖x‖ = 1 ∧ secondCoord x = (1 / 2 : ℝ) • e} := by
  have hτ : ∀ u : ℂ, ((2 - capDen u) / capDen u = 1 / 2 ↔ ‖u‖ = 1) := fun u => by
    have hd : 0 < capDen u := zero_lt_one.trans_le (one_le_capDen u)
    rw [div_eq_div_iff hd.ne' two_ne_zero, ← pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero,
      capDen]
    constructor <;> intro h <;> linarith
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨norm_cap he u, by
      rw [cap, secondCoord_join, (hτ u).2 (mem_sphere_zero_iff_norm.1 hu)]⟩
  · rintro ⟨hx, hw⟩
    obtain ⟨u, -, rfl⟩ := (image_cap_closedBall he).ge ⟨hx, 1 / 2, le_rfl, hw⟩
    refine ⟨u, mem_sphere_zero_iff_norm.2 ((hτ u).1 ?_), rfl⟩
    rw [cap, secondCoord_join] at hw
    exact smul_left_injective ℝ (show e ≠ 0 by rintro rfl; simp at he) hw

/-- The cap of `e` pushed to the radius `1/2`, with the radial annulus over its circle. -/
def pushedCap (e : ℂ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | (∃ q, ‖q‖ = 1 ∧ secondCoord q = (1 / 2 : ℝ) • e ∧
      ∃ s ∈ Icc (1 / 2 : ℝ) 1, x = s • q) ∨
    ∃ u ∈ closedBall (0 : ℂ) 1, x = (1 / 2 : ℝ) • cap e u}

/-- Coordinates of a multiple of a point. -/
theorem secondCoord_smul (s : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    secondCoord (s • p) = s • secondCoord p := by
  apply Complex.ext <;> simp [secondCoord]

/-- Coordinates of a multiple of a point. -/
theorem firstCoord_smul (s : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    firstCoord (s • p) = s • firstCoord p := by
  apply Complex.ext <;> simp [firstCoord]

/-- Inside the ball the pushed cap is a graph over the first coordinate. -/
theorem pushedCap_inter_ball (he : ‖e‖ = 1) :
    pushedCap e ∩ ball 0 1 = {p | ‖firstCoord p‖ < √3 / 2 ∧
      secondCoord p = pushModulus ‖firstCoord p‖ • e} := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hbig : ∀ {r : ℝ}, √3 / 4 ≤ r → pushModulus r = r / √3 := by
    intro r hr
    rcases hr.eq_or_lt with rfl | h
    · rw [pushModulus, if_pos le_rfl, Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity),
        div_pow, div_pow, hq]
      norm_num [div_pow, hq]
    · exact if_neg h.not_ge
  ext p
  constructor
  · rintro ⟨hp, hball⟩
    rw [mem_ball_zero_iff] at hball
    rcases hp with ⟨q, hq1, hqw, s, hs, rfl⟩ | ⟨u, hu, rfl⟩
    · have hs0 : 0 ≤ s := le_trans (by norm_num) hs.1
      rw [norm_smul, hq1, mul_one, Real.norm_of_nonneg hs0] at hball
      have hzq : ‖firstCoord q‖ = √3 / 2 := by
        have h := norm_sq_eq q
        rw [hq1, hqw, norm_smul, he] at h
        norm_num at h
        nlinarith [norm_nonneg (firstCoord q)]
      simp only [mem_ofPred_eq, firstCoord_smul, secondCoord_smul, norm_smul,
        Real.norm_of_nonneg hs0, hzq, hqw, smul_smul]
      refine ⟨by nlinarith, ?_⟩
      rw [hbig (by nlinarith [hs.1])]
      congr 1
      field_simp
    · obtain ⟨hx, τ, hτ, hw⟩ := (image_cap_closedBall he).le (mem_image_of_mem (cap e) hu)
      have hz : ‖firstCoord (cap e u)‖ ^ 2 = 1 - τ ^ 2 := by
        have h := norm_sq_eq (cap e u)
        rw [hx, hw, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at h
        linarith
      simp only [mem_ofPred_eq, firstCoord_smul, secondCoord_smul, norm_smul, hw, smul_smul,
        Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      have hle : 1 / 2 * ‖firstCoord (cap e u)‖ ≤ √3 / 4 := by
        nlinarith [norm_nonneg (firstCoord (cap e u))]
      refine ⟨by linarith, ?_⟩
      rw [pushModulus, if_pos hle, show 1 / 4 - (1 / 2 * ‖firstCoord (cap e u)‖) ^ 2 =
        (1 / 2 * τ) ^ 2 by rw [mul_pow, hz]; ring, Real.sqrt_sq (by linarith)]
  · rintro ⟨hr, hw⟩
    obtain ⟨hp1, -⟩ := slide_push he hr hw
    refine ⟨?_, mem_ball_zero_iff.2 hp1⟩
    rcases le_or_gt ‖firstCoord p‖ (√3 / 4) with h | h
    · right
      obtain ⟨hl, -, -⟩ := capFactor_aux (norm_nonneg _) h
      rw [pushModulus, if_pos h] at hw
      have hm : (2 : ℝ) • p ∈ cap e '' closedBall 0 1 := by
        rw [image_cap_closedBall he]
        refine ⟨?_, 2 * √(1 / 4 - ‖firstCoord p‖ ^ 2), ?_, ?_⟩
        · have h2 := norm_sq_eq p
          rw [hw, norm_smul, he, mul_one, Real.norm_of_nonneg hl.le,
            Real.sq_sqrt (Real.sqrt_pos.1 hl).le] at h2
          rw [norm_smul, Real.norm_of_nonneg two_pos.le]
          nlinarith [norm_nonneg p]
        · have : √(1 / 16) ≤ √(1 / 4 - ‖firstCoord p‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (firstCoord p)])
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
          linarith
        · rw [secondCoord_smul, hw, smul_smul]
      obtain ⟨u, hu, he'⟩ := hm
      exact ⟨u, hu, by rw [he', smul_smul]; norm_num⟩
    · left
      set s := 2 * ‖firstCoord p‖ / √3 with hs
      have hs0 : 0 < s := div_pos (by linarith) h3
      rw [hbig h.le] at hw
      refine ⟨s⁻¹ • p, ?_, ?_, s, ⟨?_, ?_⟩, (smul_inv_smul₀ hs0.ne' p).symm⟩
      · have h2 := norm_sq_eq p
        rw [hw, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity), div_pow, hq] at h2
        have : ‖p‖ = s := by
          have hs2 : s ^ 2 = 4 * ‖firstCoord p‖ ^ 2 / 3 := by rw [hs, div_pow, hq]; ring
          nlinarith [norm_nonneg p]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, this, inv_mul_cancel₀ hs0.ne']
      · rw [secondCoord_smul, hw, smul_smul]
        congr 1
        rw [hs]
        field_simp [(show ‖firstCoord p‖ ≠ 0 by linarith)]
      · rw [hs, le_div_iff₀ h3]
        linarith
      · rw [hs, div_le_one h3]
        linarith

/-- **The slide carries the pushed cap onto the flat disc.** -/
theorem image_slide_pushedCap (he : ‖e‖ = 1) :
    slide pushFactor '' (pushedCap e ∩ ball 0 1) =
      {p | ‖p‖ < 1 ∧ secondCoord p = (1 / 2 : ℝ) • e} := by
  rw [pushedCap_inter_ball he]
  ext p
  constructor
  · rintro ⟨x, ⟨hr, hw⟩, rfl⟩
    obtain ⟨hx, h⟩ := slide_push he hr hw
    exact ⟨norm_slide_lt_one pushFactor_pos hx, by rw [h, secondCoord_join]⟩
  · rintro ⟨hp, hw⟩
    have hr : ‖firstCoord p‖ < √3 / 2 := by
      have h := norm_sq_eq p
      rw [hw, norm_smul, he] at h
      norm_num at h
      nlinarith [norm_nonneg p, norm_nonneg (firstCoord p),
        Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    refine ⟨join (firstCoord p) (pushModulus ‖firstCoord p‖ • e), ⟨by simpa using hr, by simp⟩, ?_⟩
    rw [(slide_push he (by simpa using hr) (by simp)).2, firstCoord_join, ← hw, join_coords]

end Kirby.Straightening

end
