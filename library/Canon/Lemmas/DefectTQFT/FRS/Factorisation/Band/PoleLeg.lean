/-
The coupon of the field of a pole in a half-disc, and its leg along the bent band.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Model
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The coupon of a pole and its leg

In each half-disc an upright rectangle beside the diameter is crossed by the curve of depth `1`
along the segment `x = 2/5`, and the line of the bent band over the pole comes into its bottom
from the side of larger depth radii, after a fixed time.

## Main definitions

* `DefectTQFT.FRS.poleSquare b`: the rectangle, parametrised by the unit square.
* `DefectTQFT.FRS.CapBand.legPoint B t`: the line over the pole.

## Main results

* `DefectTQFT.FRS.exists_polar_poleSquare`, `DefectTQFT.FRS.line_mem_poleSquare_iff`: the curve
  of depth `1` in the rectangle.
* `DefectTQFT.FRS.CapBand.eq_legTime_of_mem`, `DefectTQFT.FRS.CapBand.legPoint_tail`,
  `DefectTQFT.FRS.CapBand.legPoint_descend`: the leg and the rectangle.
-/

open Set Filter
open RibbonGraphB (unitSquare)
open scoped ContDiff Topology Real

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

variable (b : Bool)

/-- The width of the rectangle. -/
def poleWidth : ℝ := if b then 11 / 50 else 6 / 25

/-- The height of its bottom over the diameter. -/
def poleBottom : ℝ := if b then 3 / 8 else 41 / 195

/-- The height of its top over the diameter. -/
def poleTop : ℝ := if b then 3 / 20 else 3 / 8

/-- The lower of the heights of its bases; the higher one is `3 / 8`. -/
def poleLow : ℝ := if b then 3 / 20 else 41 / 195

/-- The depth at which the leg arrives. -/
def legTime : ℝ := if b then 3 / 4 else 4 / 5

/-- The place of the segment `x = 2/5` on the bases. -/
def poleSlot : ℝ := if b then 5 / 11 else 5 / 12

/-- The place of the leg on the bottom. -/
def legPlace : ℝ := if b then 10 / 11 else (492 / 975 - 3 / 10) / (6 / 25)

/-- The corner of the rectangle at the start of its bottom. -/
def poleCorner : Plane := !₂[3 / 10, side b * poleBottom b]

/-- Its side along the bottom. -/
def poleBase : Plane := !₂[poleWidth b, 0]

/-- Its side from the bottom to the top. -/
def poleHeight : Plane := !₂[0, side b * (poleTop b - poleBottom b)]

/-- The rectangle of the field of a pole. -/
def poleSquare : ℝ × ℝ → Plane :=
  affineSquare (poleCorner b) (poleBase b) (poleHeight b)

theorem poleSquare_apply (q : ℝ × ℝ) :
    poleSquare b q = !₂[3 / 10 + q.1 * poleWidth b,
      side b * (poleBottom b + q.2 * (poleTop b - poleBottom b))] := by
  ext i
  fin_cases i <;> simp [poleSquare, affineSquare, poleCorner, poleBase, poleHeight]
  ring

theorem poleSquare_bounds {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    poleSquare b q 0 ∈ Icc (3 / 10 : ℝ) (3 / 10 + poleWidth b) ∧
      side b * poleSquare b q 1 ∈ Icc (poleLow b) (3 / 8) := by
  obtain ⟨⟨h10, h11⟩, h20, h21⟩ := hq
  rw [poleSquare_apply]
  cases b <;> simp [poleWidth, poleBottom, poleTop, poleLow, side] <;> norm_num <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem poleWidth_pos : 0 < poleWidth b := by
  cases b <;> norm_num [poleWidth]

theorem poleWidth_le : poleWidth b ≤ 6 / 25 := by
  cases b <;> norm_num [poleWidth]

theorem pole_heights : poleBottom b ∈ Icc (poleLow b) (3 / 8) ∧
    poleTop b ∈ Icc (poleLow b) (3 / 8) ∧ poleTop b ≠ poleBottom b ∧ 3 / 20 ≤ poleLow b ∧
      poleLow b < 3 / 8 := by
  cases b <;> norm_num [poleBottom, poleTop, poleLow]

/-- The rectangle is parametrised with the sign of the drawing. -/
theorem poleSquare_positive : 0 < -1 * area (poleBase b) (poleHeight b) := by
  cases b <;> norm_num [area, poleBase, poleHeight, poleWidth, poleBottom, poleTop, side]

/-- A place of the plane is in the rectangle by its two coordinates. -/
theorem mem_poleSquare_iff {z : Plane} : z ∈ poleSquare b '' unitSquare ↔
    z 0 ∈ Icc (3 / 10 : ℝ) (3 / 10 + poleWidth b) ∧
      side b * z 1 ∈ Icc (poleLow b) (3 / 8) := by
  refine ⟨fun ⟨q, hq, he⟩ => he ▸ poleSquare_bounds b hq, fun ⟨h0, h1⟩ => ?_⟩
  have hd : poleTop b - poleBottom b ≠ 0 := sub_ne_zero.2 (pole_heights b).2.2.1
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  refine ⟨((z 0 - 3 / 10) / poleWidth b,
    (side b * z 1 - poleBottom b) / (poleTop b - poleBottom b)), ⟨?_, ?_⟩, ?_⟩
  · exact ⟨div_nonneg (by linarith [h0.1]) (poleWidth_pos b).le,
      (div_le_one (poleWidth_pos b)).2 (by linarith [h0.2])⟩
  · cases b <;> simp [poleBottom, poleTop, poleLow] at h1 ⊢ <;> norm_num at h1 ⊢ <;>
      constructor <;> linarith
  · rw [poleSquare_apply, div_mul_cancel₀ _ (poleWidth_pos b).ne', div_mul_cancel₀ _ hd,
      add_sub_cancel, add_sub_cancel, ← mul_assoc, hs, one_mul]
    ext i
    fin_cases i <;> rfl

/-- The rectangle carries open sets to open sets. -/
theorem isOpen_image_poleSquare {O : Set (ℝ × ℝ)} (hO : IsOpen O) :
    IsOpen (poleSquare b '' O) := by
  set g : Plane → ℝ × ℝ := fun z => ((z 0 - 3 / 10) / poleWidth b,
    (side b * z 1 - poleBottom b) / (poleTop b - poleBottom b))
  have hd : poleTop b - poleBottom b ≠ 0 := sub_ne_zero.2 (pole_heights b).2.2.1
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  have hw := (poleWidth_pos b).ne'
  have hl : ∀ q, g (poleSquare b q) = q := fun q => by
    simp only [g, poleSquare_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc, hs,
      one_mul, add_sub_cancel_left, mul_div_cancel_right₀ _ hw, mul_div_cancel_right₀ _ hd]
  have hr : ∀ z, poleSquare b (g z) = z := fun z => by
    simp only [g, poleSquare_apply, div_mul_cancel₀ _ hw, div_mul_cancel₀ _ hd, add_sub_cancel,
      ← mul_assoc, hs, one_mul]
    ext i
    fin_cases i <;> rfl
  rw [image_eq_preimage_of_inverse hl hr]
  exact hO.preimage (by unfold g; fun_prop)

/-- The rectangle is in the open half-disc. -/
theorem poleSquare_inside {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    poleSquare b q 0 ^ 2 + poleSquare b q 1 ^ 2 < 1 ∧ 0 < side b * poleSquare b q 1 := by
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := poleSquare_bounds b hq
  obtain ⟨-, -, -, hlo, -⟩ := pole_heights b
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  have h2 : poleSquare b q 1 ^ 2 = (side b * poleSquare b q 1) ^ 2 := by
    rw [mul_pow, sq (side b), hs, one_mul]
  have := poleWidth_le b
  have := hlo.trans h1
  constructor <;> nlinarith

/-- **Polar coordinates in the rectangle**: at angles at which the curve of depth `1` is the
segment `x = 2/5`, which tells the two sides of it apart. -/
theorem exists_polar_poleSquare {r : ℝ → ℝ} (hr : IsLineRadius r) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    ∃ ρ ∈ Icc (3 / 10 : ℝ) (9 / 10), ∃ χ ∈ Ioo 0 (π / 2),
      capPolar b ρ χ = (poleSquare b q 0, poleSquare b q 1) ∧ 1 / 2 ≤ Real.cos χ ∧
      (ρ = r χ ↔ q.1 = poleSlot b) ∧ (r χ < ρ ↔ poleSlot b < q.1) := by
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := poleSquare_bounds b hq
  obtain ⟨-, -, -, hlo, -⟩ := pole_heights b
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  set x := poleSquare b q 0 with hx
  set u := side b * poleSquare b q 1 with hu
  have hu0 : 3 / 20 ≤ u := hlo.trans h1
  have hu1 : u ≤ 3 / 8 := h1'
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 27 / 50 := h0'.trans (by linarith [poleWidth_le b])
  set a := u / x with ha
  have ha0 : 0 < a := div_pos (by linarith) hx0
  have ha1 : a ≤ 5 / 4 := (div_le_iff₀ hx0).2 (by linarith)
  set χ := Real.arctan a with hχ
  have hcos : Real.cos χ = 1 / √(1 + a ^ 2) := Real.cos_arctan a
  have hsq : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq2 : √(1 + a ^ 2) ≤ 5 / 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hsq1 : 1 ≤ √(1 + a ^ 2) := by
    rw [Real.one_le_sqrt]
    nlinarith
  have hc : 3 / 5 ≤ Real.cos χ := by
    rw [hcos, le_div_iff₀ hsq]
    linarith
  have hc1 : Real.cos χ ≤ 1 := Real.cos_le_one _
  set ρ := x / Real.cos χ with hρ
  have hρx : ρ * Real.cos χ = x := div_mul_cancel₀ _ (by linarith)
  have hline : r χ * Real.cos χ = 2 / 5 := by
    have := hr.straight χ (by rw [abs_of_nonneg (by linarith)]; linarith)
    rwa [abs_of_nonneg (by linarith)] at this
  refine ⟨ρ, ⟨(le_div_iff₀ (by linarith)).2 (by nlinarith), (div_le_iff₀ (by linarith)).2
    (by nlinarith)⟩, χ, ⟨Real.arctan_pos.2 ha0, Real.arctan_lt_pi_div_two a⟩, ?_, by linarith,
    ?_, ?_⟩
  · refine Prod.ext hρx ?_
    show side b * (ρ * Real.sin χ) = _
    rw [show Real.sin χ = Real.tan χ * Real.cos χ from
      (Real.tan_mul_cos (by linarith)).symm, ← mul_assoc ρ, mul_comm ρ, mul_assoc, hρx, hχ,
      Real.tan_arctan, ha, div_mul_cancel₀ _ hx0.ne', hu, ← mul_assoc, hs, one_mul]
  all_goals
    have hxq : x = 3 / 10 + q.1 * poleWidth b := by rw [hx, poleSquare_apply]; simp
    have hw : poleSlot b * poleWidth b = 1 / 10 := by
      cases b <;> norm_num [poleSlot, poleWidth]
    have hw0 := poleWidth_pos b
    have hcp : 0 < Real.cos χ := by linarith
  · constructor <;> intro h
    · exact mul_right_cancel₀ hw0.ne' (by
        rw [hw]; rw [← hρx, h, hline] at hxq; linarith)
    · exact mul_right_cancel₀ hcp.ne' (by rw [hρx, hline, hxq, h, hw]; norm_num)
  · constructor <;> intro h
    · refine lt_of_mul_lt_mul_right ?_ hw0.le
      have := mul_lt_mul_of_pos_right h hcp
      rw [hline, hρx] at this
      rw [hw]
      linarith
    · refine lt_of_mul_lt_mul_right ?_ hcp.le
      rw [hline, hρx, hxq]
      nlinarith

/-- The angle at which the segment `x = 2/5` is at the height `u` over the diameter. -/
def slotAngle (u : ℝ) : ℝ := Real.arctan (5 / 2 * u)

/-- The curve of depth `1` at such angles. -/
theorem line_eq {r : ℝ → ℝ} (hr : IsLineRadius r) {χ : ℝ} (h : 1 / 2 ≤ Real.cos χ) :
    capPolar b (r χ) χ = (2 / 5, side b * (2 / 5 * Real.tan χ)) := by
  have hline : r χ * Real.cos χ = 2 / 5 := by
    have := hr.straight χ (by rw [abs_of_nonneg (by linarith)]; linarith)
    rwa [abs_of_nonneg (by linarith)] at this
  refine Prod.ext hline ?_
  show side b * (r χ * Real.sin χ) = _
  rw [← Real.tan_mul_cos (show Real.cos χ ≠ 0 by linarith)]
  linear_combination side b * Real.tan χ * hline

/-- Angles between the two bases: the segment `x = 2/5` is straight there. -/
theorem half_le_cos_of_slotAngle {χ : ℝ}
    (h : χ ∈ Icc (slotAngle (3 / 20)) (slotAngle (3 / 8))) : 1 / 2 ≤ Real.cos χ := by
  have h0 : 0 ≤ χ := le_trans (Real.arctan_nonneg.2 (by norm_num)) h.1
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi h0
    (by rw [slotAngle]; linarith [Real.arctan_lt_pi_div_two (5 / 2 * (3 / 8 : ℝ)), Real.pi_pos]) h.2
  refine le_trans ?_ h1
  rw [slotAngle, Real.cos_arctan, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have : √(1 + (5 / 2 * (3 / 8 : ℝ)) ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

theorem slotAngle_mem {u : ℝ} (hu : u ∈ Icc (3 / 20 : ℝ) (3 / 8)) :
    slotAngle u ∈ Icc (slotAngle (3 / 20)) (slotAngle (3 / 8)) :=
  ⟨Real.arctan_strictMono.monotone (by linarith [hu.1]),
    Real.arctan_strictMono.monotone (by linarith [hu.2])⟩

/-- The curve of depth `1` at the angle of a base. -/
theorem line_base {r : ℝ → ℝ} (hr : IsLineRadius r) (top : Bool) :
    capPolar b (r (slotAngle (if top then poleTop b else poleBottom b)))
        (slotAngle (if top then poleTop b else poleBottom b)) =
      (poleSquare b (poleSlot b, RibbonGraphB.level top) 0,
        poleSquare b (poleSlot b, RibbonGraphB.level top) 1) := by
  obtain ⟨hb, ht, -⟩ := pole_heights b
  have hu : (if top then poleTop b else poleBottom b) ∈ Icc (3 / 20 : ℝ) (3 / 8) := by
    have hlo := (pole_heights b).2.2.2.1
    split_ifs
    exacts [⟨hlo.trans ht.1, ht.2⟩, ⟨hlo.trans hb.1, hb.2⟩]
  rw [line_eq b hr (half_le_cos_of_slotAngle (slotAngle_mem hu)), slotAngle, Real.tan_arctan,
    poleSquare_apply]
  cases b <;> cases top <;>
    simp [RibbonGraphB.level, poleSlot, poleWidth, poleBottom, poleTop, side] <;> norm_num

/-- **The curve of depth `1` in the rectangle**: exactly the angles between those of its bases. -/
theorem line_mem_poleSquare_iff {r : ℝ → ℝ} (hr : IsLineRadius r) {χ : ℝ} (hχ : χ ∈ Icc 0 π) :
    (!₂[(capPolar b (r χ) χ).1, (capPolar b (r χ) χ).2] : Plane) ∈ poleSquare b '' unitSquare ↔
      χ ∈ Icc (slotAngle (poleLow b)) (slotAngle (3 / 8)) := by
  obtain ⟨-, -, -, hlo0, hlohi⟩ := pole_heights b
  have hmono : Monotone slotAngle := fun u v h =>
    Real.arctan_strictMono.monotone (by linarith)
  rw [mem_poleSquare_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set lo := poleLow b with hlo
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  constructor
  · rintro ⟨hx, hz⟩
    rw [side_mul_capPolar_snd] at hz
    have hx' : 3 / 10 ≤ r χ * Real.cos χ := hx.1
    have hr0 : 0 < r χ := lt_of_lt_of_le (by norm_num) (hr.mem χ).1
    have hc : 0 < Real.cos χ := pos_of_mul_pos_right (by linarith) hr0.le
    have hcs : 1 / 2 ≤ Real.cos χ := by
      have hsum : (r χ * Real.cos χ) ^ 2 + (r χ * Real.sin χ) ^ 2 = r χ ^ 2 := by
        linear_combination r χ ^ 2 * Real.sin_sq_add_cos_sq χ
      have hs0 : 0 ≤ r χ * Real.sin χ := by linarith [hz.1]
      by_contra h
      nlinarith [hz.2, mul_lt_mul_of_pos_left (not_le.1 h) hr0]
    have e : r χ * Real.sin χ = 2 / 5 * Real.tan χ := by
      have h := congrArg (fun p : ℝ × ℝ => side b * p.2) (line_eq b hr hcs)
      simp only [side_mul_capPolar_snd, ← mul_assoc (side b) (side b), hs, one_mul] at h
      exact h
    rw [e] at hz
    have hχ2 : χ < π / 2 := by
      by_contra h
      exact absurd hc (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h)
        (by linarith [hχ.2, Real.pi_pos])))
    have hat : Real.arctan (Real.tan χ) = χ :=
      Real.arctan_tan (by linarith [hχ.1, Real.pi_pos]) hχ2
    exact ⟨hat ▸ Real.arctan_strictMono.monotone (by linarith [hz.1]),
      hat ▸ Real.arctan_strictMono.monotone (by linarith [hz.2])⟩
  · intro h
    have hcs := half_le_cos_of_slotAngle (χ := χ)
      ⟨(hmono hlo0).trans h.1, h.2⟩
    rw [line_eq b hr hcs]
    refine ⟨⟨by norm_num, ?_⟩, ?_⟩
    · cases b <;> norm_num [poleWidth]
    · rw [← mul_assoc, hs, one_mul]
      have hχ2 : χ < π / 2 := h.2.trans_lt (Real.arctan_lt_pi_div_two _)
      have hχ0 : -(π / 2) < χ := lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan _) h.1
      have hat := Real.arctan_tan hχ0 hχ2
      rw [← hat] at h
      exact ⟨by linarith [Real.arctan_strictMono.le_iff_le.1 h.1],
        by linarith [Real.arctan_strictMono.le_iff_le.1 h.2]⟩

namespace CapBand

variable {b} {r : ℝ → ℝ} {δ κ : ℝ} (B : CapBand b r δ κ)

/-- The point of the band at the depth `t` over the pole. -/
def legPoint (t : ℝ) : ℝ × ℝ :=
  capPolar b (B.radius t (B.angle t (π / 2))) (B.angle t (π / 2))

theorem contDiff_legPoint : ContDiff ℝ ∞ B.legPoint := by
  have hψ : ContDiff ℝ ∞ fun t => B.angle t (π / 2) :=
    B.angle_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hR : ContDiff ℝ ∞ fun t => B.radius t (B.angle t (π / 2)) :=
    B.radius_smooth.comp (contDiff_id.prodMk hψ)
  unfold legPoint capPolar
  fun_prop

theorem legPoint_injOn : InjOn B.legPoint (Icc 0 1) := fun t ht t' ht' h => by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, B.angle s (π / 2) ∈ Ioc (-(π / 2)) (3 * π / 2) := fun s hs =>
    ⟨by linarith [(B.leg_mem s hs).1, Real.pi_pos],
      by linarith [(B.leg_mem s hs).2, Real.pi_pos]⟩
  have h' := congrArg (capCoords b) h
  rw [legPoint, legPoint, capCoords_capPolar b (B.radius_pos _ _) (hmem t ht),
    capCoords_capPolar b (B.radius_pos _ _) (hmem t' ht')] at h'
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  rw [h2] at h1
  have h5 : Icc (0 : ℝ) 1 ⊆ Icc 0 5 := Icc_subset_Icc_right (by norm_num)
  exact (B.radius_anti _).injOn (h5 ht) (h5 ht') h1

/-- The leg is regular: where the angle stands still the radius decreases. -/
theorem legPoint_regular (hr : IsLineRadius r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin B.legPoint (Icc 0 1) t ≠ 0 := by
  have hψd : Differentiable ℝ fun s => B.angle s (π / 2) :=
    (B.angle_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  set ψ' := deriv (fun s => B.angle s (π / 2)) t
  have hψ : HasDerivAt (fun s => B.angle s (π / 2)) ψ' t := (hψd t).hasDerivAt
  have hrd : HasDerivAt r (deriv r (B.angle t (π / 2))) (B.angle t (π / 2)) :=
    ((hr.smooth.differentiable (by simp)) _).hasDerivAt
  set R := fun s => 1 - s * (1 - r (B.angle s (π / 2))) with hRdef
  have hR : HasDerivAt R
      (-(1 * (1 - r (B.angle t (π / 2))) + t * -(deriv r (B.angle t (π / 2)) * ψ'))) t :=
    ((hasDerivAt_id t).mul ((hrd.comp t hψ).const_sub 1)).const_sub 1
  set P := fun s => (R s * Real.cos (B.angle s (π / 2)),
    side b * (R s * Real.sin (B.angle s (π / 2))))
  have hP : HasDerivAt P _ t := (hR.mul hψ.cos).prodMk ((hR.mul hψ.sin).const_mul (side b))
  have heq : EqOn B.legPoint P (Icc 0 1) := fun s hs => by
    simp only [legPoint, capPolar, P, R, B.radius_band s hs]
  intro h0
  rw [derivWithin_congr heq (heq ht),
    hP.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at h0
  obtain ⟨e1, e2⟩ := Prod.mk.inj h0
  have e2' := (mul_eq_zero.1 e2).resolve_left (by cases b <;> simp [side])
  set a := B.angle t (π / 2)
  set R' := -(1 * (1 - r a) + t * -(deriv r a * ψ')) with hR'
  have hRt : 0 < R t := by
    simp only [hRdef]
    nlinarith [ht.1, ht.2, (hr.mem a).1, (hr.mem a).2]
  have hψ0 : ψ' = 0 := by
    have : R t * ψ' = 0 := by
      linear_combination Real.cos a * e2' - Real.sin a * e1 -
        R t * ψ' * Real.sin_sq_add_cos_sq a
    exact (mul_eq_zero.1 this).resolve_left hRt.ne'
  have hR0 : R' = 0 := by
    linear_combination Real.cos a * e1 + Real.sin a * e2' - R' * Real.sin_sq_add_cos_sq a
  rw [hR', hψ0] at hR0
  linarith [(hr.mem a).2]

theorem legPoint_eq {t a : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (ha1 : a ≤ 5 / 4)
    (hψ : Real.tan (B.angle t (π / 2)) = a) (hr : IsLineRadius r) :
    ∃ cs ∈ Ioc (0 : ℝ) 1, cs ^ 2 * (1 + a ^ 2) = 1 ∧
      B.legPoint t = ((1 - t) * cs + 2 / 5 * t, side b * (a * ((1 - t) * cs + 2 / 5 * t))) := by
  set ψ := B.angle t (π / 2) with hψdef
  obtain ⟨h0, h1⟩ := B.leg_mem t ht
  have hne : ψ ≠ π / 2 := fun e => by rw [e, Real.tan_pi_div_two] at hψ; linarith
  have he : ψ = Real.arctan a := by
    rw [← hψ, Real.arctan_tan (by linarith [Real.pi_pos]) (lt_of_le_of_ne h1 hne)]
  have hc : Real.cos ψ = 1 / √(1 + a ^ 2) := by rw [he, Real.cos_arctan]
  have hpos : 0 < Real.cos ψ := by rw [he]; exact Real.cos_arctan_pos a
  have hsq : Real.cos ψ ^ 2 * (1 + a ^ 2) = 1 := by
    rw [hc, div_pow, one_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hline : r ψ * Real.cos ψ = 2 / 5 := by
    have ha2 : a ^ 2 ≤ 25 / 16 := by nlinarith
    have h := hr.straight ψ (by
      rw [abs_of_pos hpos]
      nlinarith [mul_le_mul_of_nonneg_left ha2 (sq_nonneg (Real.cos ψ))])
    rwa [abs_of_pos hpos] at h
  refine ⟨Real.cos ψ, ⟨hpos, Real.cos_le_one _⟩, hsq, ?_⟩
  rw [legPoint, B.radius_band t ht, ← hψdef, capPolar, show Real.sin ψ = a * Real.cos ψ by
    rw [← hψ, Real.tan_mul_cos hpos.ne']]
  refine Prod.ext ?_ ?_
  · show (1 - t * (1 - r ψ)) * Real.cos ψ = _
    linear_combination t * hline
  · show side b * ((1 - t * (1 - r ψ)) * (a * Real.cos ψ)) = _
    linear_combination side b * a * t * hline

/-- The upper leg at depths from `1/2`. -/
theorem legPoint_upper {B : CapBand true r δ κ} (hr : IsLineRadius r) {t : ℝ}
    (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    B.legPoint t = (4 / 5 * (1 - t / 2), 3 / 5 * (1 - t / 2)) := by
  obtain ⟨cs, hcs, hcs2, he⟩ := B.legPoint_eq ⟨by linarith [ht.1], ht.2⟩
    (show (0 : ℝ) < 3 / 4 by norm_num) (by norm_num)
    (by rw [(B.leg_upper rfl).1 t ht, Real.tan_arctan]) hr
  have : cs = 4 / 5 := by nlinarith [hcs.1]
  rw [he, this]
  refine Prod.ext ?_ ?_ <;> simp [side] <;> ring

/-- The lower leg at depths from `2/3`. -/
theorem legPoint_lower {B : CapBand false r δ κ} (hr : IsLineRadius r) {t : ℝ}
    (ht : t ∈ Icc (2 / 3 : ℝ) 1) : ∃ cs ∈ Ioc (0 : ℝ) 1,
      cs ^ 2 * (1 + (3 / 4 - 5 / 3 * (1 - t)) ^ 2) = 1 ∧
      B.legPoint t = ((1 - t) * cs + 2 / 5 * t,
        -((3 / 4 - 5 / 3 * (1 - t)) * ((1 - t) * cs + 2 / 5 * t))) := by
  obtain ⟨cs, hcs, hcs2, he⟩ := B.legPoint_eq ⟨by linarith [ht.1], ht.2⟩
    (show 0 < 3 / 4 - 5 / 3 * (1 - t) by linarith [ht.1]) (by linarith [ht.2])
    ((B.leg_lower rfl).1 t ht) hr
  refine ⟨cs, hcs, hcs2, he.trans (Prod.ext rfl ?_)⟩
  simp [side]

/-- A lower bound for a cosine of a slope above `5/12`. -/
private theorem cos_bound_ge {cs a : ℝ} (hcs : 0 < cs) (h : cs ^ 2 * (1 + a ^ 2) = 1)
    (ha : a ∈ Icc (5 / 12 : ℝ) (3 / 4)) : 12 / 13 - (a - 5 / 12) / 2 ≤ cs := by
  have hL : 0 < 12 / 13 - (a - 5 / 12) / 2 := by linarith [ha.2]
  have key : (12 / 13 - (a - 5 / 12) / 2) ^ 2 * (1 + a ^ 2) ≤ 1 := by
    nlinarith [ha.1, ha.2, mul_nonneg (sub_nonneg.2 ha.1) (sub_nonneg.2 ha.2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha.1) (sub_nonneg.2 ha.1)) (sub_nonneg.2 ha.2)]
  nlinarith [mul_pos hcs hcs]

/-- An upper bound for a cosine of a slope below `5/12`. -/
private theorem cos_bound_le {cs a : ℝ} (hcs : 0 < cs) (h : cs ^ 2 * (1 + a ^ 2) = 1)
    (ha : a ∈ Icc (7 / 36 : ℝ) (5 / 12)) : cs ≤ 12 / 13 + (5 / 12 - a) / 2 := by
  have hL : 0 < 12 / 13 + (5 / 12 - a) / 2 := by linarith [ha.2]
  have key : 1 ≤ (12 / 13 + (5 / 12 - a) / 2) ^ 2 * (1 + a ^ 2) := by
    nlinarith [ha.1, ha.2, mul_nonneg (sub_nonneg.2 ha.1) (sub_nonneg.2 ha.2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 ha.2)) (sub_nonneg.2 ha.1)]
  nlinarith [mul_pos hcs hcs]

/-- The leg arrives at its place on the bottom. -/
theorem legPoint_end (hr : IsLineRadius r) :
    B.legPoint (legTime b) = (poleSquare b (legPlace b, 0) 0, poleSquare b (legPlace b, 0) 1) := by
  rw [poleSquare_apply]
  cases b
  · obtain ⟨cs, hcs, hcs2, he⟩ := B.legPoint_lower hr (t := 4 / 5) ⟨by norm_num, by norm_num⟩
    have hc : cs = 12 / 13 := by nlinarith [hcs.1]
    simp only [legTime, legPlace, poleBottom, poleWidth, side, Bool.false_eq_true, if_false]
    rw [he, hc]
    refine Prod.ext ?_ ?_ <;> norm_num
  · simp only [legTime, legPlace, poleBottom, poleWidth, side, if_true]
    rw [B.legPoint_upper hr ⟨by norm_num, by norm_num⟩]
    refine Prod.ext ?_ ?_ <;> norm_num

/-- Beyond that depth the line over the pole is in the rectangle up to the depth `1`. -/
theorem legPoint_tail (hr : IsLineRadius r) {t : ℝ} (ht : t ∈ Icc (legTime b) 1) :
    (!₂[(B.legPoint t).1, (B.legPoint t).2] : Plane) ∈ poleSquare b '' unitSquare := by
  rw [mem_poleSquare_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  cases b
  · simp only [legTime, Bool.false_eq_true, if_false] at ht
    obtain ⟨cs, hcs, hcs2, he⟩ := B.legPoint_lower hr (t := t) ⟨by linarith [ht.1], ht.2⟩
    rw [he]
    set a := 3 / 4 - 5 / 3 * (1 - t) with ha
    have ha' : a ∈ Icc (5 / 12 : ℝ) (3 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlow := cos_bound_ge hcs.1 hcs2 ha'
    have hup : cs ≤ 12 / 13 := by
      have ha2 : 25 / 144 ≤ a ^ 2 := by nlinarith [ha'.1]
      nlinarith [hcs.1, mul_le_mul_of_nonneg_left ha2 (sq_nonneg cs)]
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hm := mul_le_mul_of_nonneg_left hlow h1t
    have hM := mul_le_mul_of_nonneg_left hup h1t
    simp [poleWidth, poleLow, side]
    norm_num
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
    · have he' : 0 ≤ a - 5 / 12 := by linarith [ha'.1]
      have he2 : a - 5 / 12 ≤ 1 / 3 := by linarith [ha'.2]
      have : t = 4 / 5 + 3 / 5 * (a - 5 / 12) := by rw [ha]; ring
      rw [this] at hm ⊢
      nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ a by linarith [ha'.1]),
        mul_nonneg he' (sub_nonneg.2 he2), mul_nonneg (mul_nonneg he' he') he']
    · nlinarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ a by linarith [ha'.1])]
  · simp only [legTime, if_true] at ht
    rw [B.legPoint_upper hr ⟨by linarith [ht.1], ht.2⟩]
    simp [poleWidth, poleLow, side]
    norm_num
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ht.1, ht.2]

/-- Shortly before its depth the lower leg is below the height of the bottom. -/
private theorem lower_descend {B : CapBand false r δ κ} (hr : IsLineRadius r) {t : ℝ}
    (ht : t ∈ Icc (2 / 3 : ℝ) (4 / 5)) :
    -(41 / 195) + 1 / 4 * (4 / 5 - t) ≤ (B.legPoint t).2 := by
  obtain ⟨cs, hcs, hcs2, he⟩ := B.legPoint_lower hr (t := t) ⟨ht.1, by linarith [ht.2]⟩
  rw [he]
  set a := 3 / 4 - 5 / 3 * (1 - t) with ha
  have ha' : a ∈ Icc (7 / 36 : ℝ) (5 / 12) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hup := cos_bound_le hcs.1 hcs2 ha'
  have hM := mul_le_mul_of_nonneg_left hup (show (0 : ℝ) ≤ 1 - t by linarith [ht.2])
  have hd : 0 ≤ 5 / 12 - a := by linarith [ha'.2]
  have hd2 : 5 / 12 - a ≤ 2 / 9 := by linarith [ha'.1]
  have : t = 4 / 5 - 3 / 5 * (5 / 12 - a) := by rw [ha]; ring
  show -(41 / 195) + 1 / 4 * (4 / 5 - t) ≤ -(a * ((1 - t) * cs + 2 / 5 * t))
  rw [this] at hM ⊢
  nlinarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ a by linarith [ha'.1]),
    mul_nonneg hd hd, mul_nonneg (mul_nonneg hd hd) hd]

/-- Shortly before its depth the leg descends onto the bottom at a positive rate. -/
theorem legPoint_descend (hr : IsLineRadius r) {t : ℝ} (ht : t ∈ Icc (2 / 3 : ℝ) (legTime b)) :
    1 / 4 * (legTime b - t) ≤ (B.legPoint t).2 - (B.legPoint (legTime b)).2 := by
  rw [B.legPoint_end hr, poleSquare_apply]
  cases b
  · simp only [legTime, Bool.false_eq_true, if_false] at ht ⊢
    have := lower_descend (B := B) hr ht
    simp [poleBottom, side]
    linarith
  · simp only [legTime, if_true] at ht ⊢
    rw [B.legPoint_upper hr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp [poleBottom, side]
    linarith [ht.2]

/-- **The leg meets the rectangle only where it arrives.** -/
theorem eq_legTime_of_mem (hr : IsLineRadius r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (legTime b))
    (h : (!₂[(B.legPoint t).1, (B.legPoint t).2] : Plane) ∈ poleSquare b '' unitSquare) :
    t = legTime b := by
  rw [mem_poleSquare_iff] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  obtain ⟨hx, hz⟩ := h
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by cases b <;> norm_num [legTime])⟩
  set ψ := B.angle t (π / 2) with hψdef
  obtain ⟨hψ0, hψ1⟩ := B.leg_mem t ht1
  rw [legPoint, ← hψdef, B.radius_band t ht1] at hx hz
  rw [side_mul_capPolar_snd] at hz
  set ρ := 1 - t * (1 - r ψ) with hρdef
  change ρ * Real.cos ψ ∈ _ at hx
  have hρ0 : 0 < ρ := by nlinarith [(hr.mem ψ).1, (hr.mem ψ).2, ht1.1, ht1.2]
  have hsum : (ρ * Real.cos ψ) ^ 2 + (ρ * Real.sin ψ) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq ψ
  have hcpos : 0 < Real.cos ψ := pos_of_mul_pos_right (by linarith [hx.1]) hρ0.le
  have hψlt : ψ < π / 2 := lt_of_le_of_ne hψ1 fun e => by
    rw [e, Real.cos_pi_div_two] at hcpos; exact lt_irrefl _ hcpos
  have htan : ρ * Real.sin ψ = Real.tan ψ * (ρ * Real.cos ψ) := by
    rw [← Real.tan_mul_cos hcpos.ne']; ring
  cases b
  · simp [poleWidth, poleLow] at hx hz
    norm_num at hx hz
    simp only [legTime, Bool.false_eq_true, if_false] at ht ⊢
    rcases lt_or_ge t (11 / 20) with h1 | h1
    · have : (67 / 100 : ℝ) ≤ ρ := by nlinarith [(hr.mem ψ).1, ht1.1]
      nlinarith
    rcases le_or_gt t (2 / 3) with h2 | h2
    · have := (B.leg_lower rfl).2 t ⟨h1, h2⟩
      rw [← hψdef] at this
      nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ ρ * Real.cos ψ by linarith [hx.1])]
    refine ht.2.antisymm (not_lt.1 fun h3 => ?_)
    have := lower_descend (B := B) hr ⟨h2.le, h3.le⟩
    rw [legPoint, ← hψdef, B.radius_band t ht1, ← hρdef] at this
    simp [capPolar, side] at this
    nlinarith
  · simp [poleWidth, poleLow] at hx hz
    norm_num at hx hz
    simp only [legTime, if_true] at ht ⊢
    have hψa := (B.leg_upper rfl).2 t ht1
    rw [← hψdef] at hψa
    have hta : 3 / 4 ≤ Real.tan ψ := by
      have := Real.arctan_tan (by linarith [Real.pi_pos]) hψlt
      rw [← this] at hψa
      exact Real.arctan_strictMono.le_iff_le.1 hψa
    have hzx := mul_le_mul_of_nonneg_right hta (show 0 ≤ ρ * Real.cos ψ by linarith [hx.1])
    rw [← htan] at hzx
    have hρ : ρ ≤ 5 / 8 := by nlinarith
    have hcs : 1 / 2 ≤ Real.cos ψ := by
      by_contra hlt
      nlinarith [hx.1, mul_lt_mul_of_pos_left (not_le.1 hlt) hρ0]
    have hline : r ψ * Real.cos ψ = 2 / 5 := by
      have h := hr.straight ψ (by rw [abs_of_pos hcpos]; linarith)
      rwa [abs_of_pos hcpos] at h
    have hc45 : Real.cos ψ ≤ 4 / 5 := by
      have hsin : 3 / 4 * Real.cos ψ ≤ Real.sin ψ := by
        rw [← Real.tan_mul_cos hcpos.ne']
        exact mul_le_mul_of_nonneg_right hta hcpos.le
      nlinarith [Real.sin_sq_add_cos_sq ψ]
    have hrψ : 1 / 2 ≤ r ψ := by nlinarith [(hr.mem ψ).1]
    refine ht.2.antisymm ?_
    nlinarith [ht1.1]

end CapBand

end DefectTQFT.FRS

end
