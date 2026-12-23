import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.CapPlane

/-!
# Two pairs of pants in the plane

A disc with two holes of radius `1 / 6` about `-1 / 3` and `1 / 3` and a copy of it of scale `1 / 6`
that fills the second hole make up a disc with three holes. Here is a homeomorphism of the plane
that takes it to the plane model of the sphere with four holes. It keeps the real axis, fixes a
neighbourhood of the outer circle and is a similarity near each hole.

## Main definitions

* `ComplementaryLemmas.pantsPlane`: the homeomorphism.

## Main results

* `ComplementaryLemmas.pantsPlane_mem_iff`: it takes the disc with three holes to the plane model.
* `ComplementaryLemmas.im_pantsPlane_eq_zero_iff`: it keeps the real axis.
-/

open Set Topology Complex ModularFunctor StandardSurfaceConstruction CapPlane
open scoped Real

noncomputable section

namespace ComplementaryLemmas

/-- The shift by `o` near `c`, damped out between the distances `a` and `b` from `c`. -/
def shiftAt (c o : ℂ) {a b : ℝ} (hab : a < b) (ho : ‖o‖ < b - a) : ℂ ≃ₜ ℂ :=
  (Homeomorph.addRight (-c)).trans ((shiftH o hab ho).trans (Homeomorph.addRight c))

/-- The value of the damped shift. -/
theorem shiftAt_apply (c o : ℂ) {a b : ℝ} (hab : a < b) (ho : ‖o‖ < b - a) (z : ℂ) :
    shiftAt c o hab ho z = z + (cut a b ‖z - c‖ : ℂ) * o := by
  change z + -c + (cut a b ‖z + -c‖ : ℂ) * o + c = _
  rw [← sub_eq_add_neg]
  ring

/-- A homeomorphism of the plane that carries the disc of radius `ρ` about `c` to the disc of radius
`σ` about `d` by a similarity and fixes the points at distance at least `τ` from `c`. -/
def carryDisc (c d : ℝ) {ρ σ τ : ℝ} (h₁ : 0 < ρ) (h₂ : ρ < τ) (h₃ : 0 < σ) (h₄ : |d - c| < τ - σ) :
    ℂ ≃ₜ ℂ :=
  (radH (c : ℂ) h₁ h₂ h₃ (by linarith [abs_nonneg (d - c)])).trans
    (shiftAt (c : ℂ) ((d - c : ℝ) : ℂ) (a := σ) (b := τ) (by linarith [abs_nonneg (d - c)])
      (by rwa [Complex.norm_real, Real.norm_eq_abs]))

section carryDisc

variable (c d : ℝ) {ρ σ τ : ℝ} (h₁ : 0 < ρ) (h₂ : ρ < τ) (h₃ : 0 < σ) (h₄ : |d - c| < τ - σ)

/-- The value of the homeomorphism that carries one disc to another. -/
theorem carryDisc_apply (z : ℂ) : carryDisc c d h₁ h₂ h₃ h₄ z =
    c + (prof ρ σ τ ‖z - c‖ : ℂ) * (z - c) +
      (cut σ τ (prof ρ σ τ ‖z - c‖ * ‖z - c‖) : ℂ) * ((d - c : ℝ) : ℂ) := by
  have h5 : σ < τ := by linarith [abs_nonneg (d - c)]
  change shiftAt _ _ _ _ (radH _ _ _ _ _ z) = _
  rw [shiftAt_apply, radH_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (prof_pos h₁ h₂ h₃ h5 _).le]

/-- The similarity near `c`. -/
theorem carryDisc_near {z : ℂ} (hz : ‖z - c‖ ≤ ρ) :
    carryDisc c d h₁ h₂ h₃ h₄ z = d + ((σ / ρ : ℝ) : ℂ) * (z - c) := by
  have h5 : σ < τ := by linarith [abs_nonneg (d - c)]
  have h6 : σ / ρ * ‖z - c‖ ≤ σ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h₁]
    nlinarith
  rw [carryDisc_apply, prof_lo h₂ hz, cut_lo h5 h6]
  push_cast
  ring

/-- The points far from `c` are fixed. -/
theorem carryDisc_far {z : ℂ} (hz : τ ≤ ‖z - c‖) : carryDisc c d h₁ h₂ h₃ h₄ z = z := by
  have h5 : σ < τ := by linarith [abs_nonneg (d - c)]
  rw [carryDisc_apply, prof_hi h₁ h₂ hz, one_mul, cut_hi h5 hz]
  push_cast
  ring

/-- The real axis is kept. -/
theorem im_carryDisc_eq_zero_iff (z : ℂ) : (carryDisc c d h₁ h₂ h₃ h₄ z).im = 0 ↔ z.im = 0 := by
  have h5 : σ < τ := by linarith [abs_nonneg (d - c)]
  have h6 := prof_pos h₁ h₂ h₃ h5 ‖z - c‖
  have h7 : (carryDisc c d h₁ h₂ h₃ h₄ z).im = prof ρ σ τ ‖z - c‖ * z.im := by
    rw [carryDisc_apply, ← Complex.ofReal_mul, Complex.add_im, Complex.add_im, Complex.ofReal_im,
      Complex.ofReal_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im]
    ring
  rw [h7, mul_eq_zero, or_iff_right h6.ne']

end carryDisc

/-- A homeomorphism that is a similarity near `c` takes the complement of a small disc about `c` to
that of its image. -/
theorem le_norm_sub_iff_of_similarity (F : ℂ ≃ₜ ℂ) {c d : ℂ} {L ρ r : ℝ} (hL : 0 < L) (hr : r ≤ ρ)
    (hF : ∀ z, ‖z - c‖ ≤ ρ → F z = d + (L : ℂ) * (z - c)) (z : ℂ) :
    L * r ≤ ‖F z - d‖ ↔ r ≤ ‖z - c‖ := by
  by_cases h : ‖z - c‖ ≤ ρ
  · rw [hF z h, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le,
      mul_le_mul_iff_right₀ hL]
  · refine ⟨fun _ => by linarith, fun _ => ?_⟩
    by_contra h'
    set w := c + ((L⁻¹ : ℝ) : ℂ) * (F z - d) with hw
    have hwc : ‖w - c‖ < r := by
      rw [hw, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL]
      exact not_le.1 h'
    have h1 : F w = F z := by
      rw [hF w (by linarith), hw, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hL.ne', Complex.ofReal_one, one_mul, add_sub_cancel]
    rw [F.injective h1] at hwc
    linarith

/-- The homeomorphism of the plane that takes the two pairs of pants to the model with four
circles. -/
def pantsPlane : ℂ ≃ₜ ℂ :=
  (carryDisc (-1 / 3) (-1 / 2) (ρ := 1 / 4) (σ := 3 / 16) (τ := 2 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by rw [abs_of_neg] <;> norm_num)).trans
  (carryDisc (1 / 3) (1 / 4) (ρ := 7 / 72) (σ := 7 / 16) (τ := 11 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by rw [abs_of_neg] <;> norm_num))

/-- The real axis is kept. -/
theorem im_pantsPlane_eq_zero_iff (z : ℂ) : (pantsPlane z).im = 0 ↔ z.im = 0 := by
  rw [pantsPlane, Homeomorph.trans_apply, im_carryDisc_eq_zero_iff, im_carryDisc_eq_zero_iff]

/-- The distance between two points of the plane is at least that of their distances to a third. -/
theorem sub_le_norm_sub (z : ℂ) (c d : ℝ) : |d - c| - ‖z - d‖ ≤ ‖z - c‖ := by
  have h := norm_sub_le (z - c) (z - d)
  rw [show z - c - (z - d) = ((d - c : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs] at h
  linarith

/-- A neighbourhood of the outer circle is fixed. -/
theorem pantsPlane_outer {z : ℂ} (hz : 11 / 12 ≤ ‖z‖) : pantsPlane z = z := by
  have h1 : 2 / 5 ≤ ‖z - ((-1 / 3 : ℝ) : ℂ)‖ := by
    have := norm_sub_norm_le z ((-1 / 3 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by norm_num)] at this
    linarith
  have h2 : 11 / 20 ≤ ‖z - ((1 / 3 : ℝ) : ℂ)‖ := by
    have := norm_sub_norm_le z ((1 / 3 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at this
    linarith
  rw [pantsPlane, Homeomorph.trans_apply, carryDisc_far _ _ _ _ _ _ h1,
    carryDisc_far _ _ _ _ _ _ h2]

/-- Near the hole about `-1 / 3`. -/
theorem pantsPlane_left {z : ℂ} (hz : ‖z - ((-1 / 3 : ℝ) : ℂ)‖ ≤ 1 / 4) :
    pantsPlane z = ((-1 / 2 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * (z - ((-1 / 3 : ℝ) : ℂ)) := by
  have h1 := carryDisc_near (-1 / 3) (-1 / 2) (ρ := 1 / 4) (σ := 3 / 16) (τ := 2 / 5) (by norm_num)
    (by norm_num) (by norm_num) (by rw [abs_of_neg] <;> norm_num) hz
  rw [pantsPlane, Homeomorph.trans_apply, h1, carryDisc_far]
  · norm_num
  · have h2 := sub_le_norm_sub (((-1 / 2 : ℝ) : ℂ) +
      ((3 / 16 / (1 / 4) : ℝ) : ℂ) * (z - ((-1 / 3 : ℝ) : ℂ))) (1 / 3) (-1 / 2)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by norm_num), abs_of_pos (by norm_num)] at h2
    linarith

/-- Near the second hole, into which the smaller pair of pants is put. -/
theorem pantsPlane_right {z : ℂ} (hz : ‖z - ((1 / 3 : ℝ) : ℂ)‖ ≤ 7 / 72) :
    pantsPlane z = ((1 / 4 : ℝ) : ℂ) + ((9 / 2 : ℝ) : ℂ) * (z - ((1 / 3 : ℝ) : ℂ)) := by
  have h1 : 2 / 5 ≤ ‖z - ((-1 / 3 : ℝ) : ℂ)‖ := by
    have := sub_le_norm_sub z (-1 / 3) (1 / 3)
    rw [abs_of_pos (by norm_num)] at this
    linarith
  rw [pantsPlane, Homeomorph.trans_apply, carryDisc_far _ _ _ _ _ _ h1,
    carryDisc_near _ _ _ _ _ _ hz]
  norm_num

/-- The plane model with three circles. -/
theorem mem_modelSurface_three_iff (z : ℂ) : z ∈ modelSurface 3 ↔
    ‖z‖ ≤ 1 ∧ 1 / 6 ≤ ‖z - ((-1 / 3 : ℝ) : ℂ)‖ ∧ 1 / 6 ≤ ‖z - ((1 / 3 : ℝ) : ℂ)‖ := by
  have h1 : modelCentre 3 1 = ((-1 / 3 : ℝ) : ℂ) := by norm_num [modelCentre]
  have h2 : modelCentre 3 2 = ((1 / 3 : ℝ) : ℂ) := by norm_num [modelCentre]
  have hr : modelRadius 3 = 1 / 6 := by norm_num [modelRadius]
  rw [← h1, ← h2, ← hr]
  simp [modelSurface, Fin.forall_fin_succ]

/-- The plane model with four circles. -/
theorem mem_modelSurface_four_iff (z : ℂ) : z ∈ modelSurface 4 ↔
    ‖z‖ ≤ 1 ∧ 1 / 8 ≤ ‖z - ((-1 / 2 : ℝ) : ℂ)‖ ∧ 1 / 8 ≤ ‖z - ((0 : ℝ) : ℂ)‖ ∧
      1 / 8 ≤ ‖z - ((1 / 2 : ℝ) : ℂ)‖ := by
  have h1 : modelCentre 4 1 = ((-1 / 2 : ℝ) : ℂ) := by norm_num [modelCentre]
  have h2 : modelCentre 4 2 = ((0 : ℝ) : ℂ) := by norm_num [modelCentre]
  have h3 : modelCentre 4 3 = ((1 / 2 : ℝ) : ℂ) := by norm_num [modelCentre]
  have hr : modelRadius 4 = 1 / 8 := by norm_num [modelRadius]
  rw [← h1, ← h2, ← h3, ← hr]
  simp [modelSurface, Fin.forall_fin_succ]

/-- The unit disc goes to itself. -/
theorem norm_pantsPlane_le_one_iff (z : ℂ) : ‖pantsPlane z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  by_cases h : 11 / 12 ≤ ‖z‖
  · rw [pantsPlane_outer h]
  · have h1 : ‖pantsPlane z‖ < 11 / 12 := by
      by_contra h'
      have h2 := pantsPlane.injective (pantsPlane_outer (not_lt.1 h'))
      rw [h2] at h'
      exact h (not_lt.1 h')
    constructor <;> intro _ <;> linarith

/-- The points that go to the model with four circles. -/
theorem pantsPlane_mem_iff (z : ℂ) : pantsPlane z ∈ modelSurface 4 ↔
    ‖z‖ ≤ 1 ∧ 1 / 6 ≤ ‖z - ((-1 / 3 : ℝ) : ℂ)‖ ∧ 1 / 36 ≤ ‖z - ((5 / 18 : ℝ) : ℂ)‖ ∧
      1 / 36 ≤ ‖z - ((7 / 18 : ℝ) : ℂ)‖ := by
  have h1 := le_norm_sub_iff_of_similarity pantsPlane (c := ((-1 / 3 : ℝ) : ℂ))
    (d := ((-1 / 2 : ℝ) : ℂ)) (L := 3 / 4) (ρ := 1 / 4) (r := 1 / 6) (by norm_num) (by norm_num)
    (fun z hz => pantsPlane_left hz) z
  have near : ∀ (c : ℝ), |c - 1 / 3| ≤ 1 / 18 → ∀ z : ℂ, ‖z - (c : ℂ)‖ ≤ 1 / 24 →
      ‖z - ((1 / 3 : ℝ) : ℂ)‖ ≤ 7 / 72 := fun c hc z hz => by
    have := norm_add_le (z - (c : ℂ)) ((c - 1 / 3 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, show z - (c : ℂ) + ((c - 1 / 3 : ℝ) : ℂ) =
      z - ((1 / 3 : ℝ) : ℂ) by push_cast; ring] at this
    linarith
  have h2 := le_norm_sub_iff_of_similarity pantsPlane (c := ((5 / 18 : ℝ) : ℂ))
    (d := ((0 : ℝ) : ℂ)) (L := 9 / 2) (ρ := 1 / 24) (r := 1 / 36) (by norm_num) (by norm_num)
    (fun z hz => by
      rw [pantsPlane_right (near _ (by rw [abs_of_neg] <;> norm_num) z hz)]
      push_cast
      ring) z
  have h3 := le_norm_sub_iff_of_similarity pantsPlane (c := ((7 / 18 : ℝ) : ℂ))
    (d := ((1 / 2 : ℝ) : ℂ)) (L := 9 / 2) (ρ := 1 / 24) (r := 1 / 36) (by norm_num) (by norm_num)
    (fun z hz => by
      rw [pantsPlane_right (near _ (by rw [abs_of_pos] <;> norm_num) z hz)]
      push_cast
      ring) z
  rw [show (3 / 4 * (1 / 6) : ℝ) = 1 / 8 by norm_num] at h1
  rw [show (9 / 2 * (1 / 36) : ℝ) = 1 / 8 by norm_num] at h2 h3
  rw [mem_modelSurface_four_iff, norm_pantsPlane_le_one_iff, h1, h2, h3]

/-- The larger pair of pants goes into the model with four circles. -/
theorem pantsPlane_mem_of_mem {z : ℂ} (hz : z ∈ modelSurface 3) :
    pantsPlane z ∈ modelSurface 4 := by
  obtain ⟨h1, h2, h3⟩ := (mem_modelSurface_three_iff z).1 hz
  have h4 := norm_sub_le_norm_sub_add_norm_sub z ((5 / 18 : ℝ) : ℂ) ((1 / 3 : ℝ) : ℂ)
  have h5 := norm_sub_le_norm_sub_add_norm_sub z ((7 / 18 : ℝ) : ℂ) ((1 / 3 : ℝ) : ℂ)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by norm_num)] at h4
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h5
  exact (pantsPlane_mem_iff z).2 ⟨h1, h2, by linarith, by linarith⟩

/-- The place of the smaller pair of pants. -/
def inPants (w : ℂ) : ℂ := ((1 / 3 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) * w

/-- Distances in the smaller pair of pants are divided by six. -/
theorem norm_inPants_sub (w : ℂ) (c : ℝ) :
    ‖inPants w - ((1 / 3 + c / 6 : ℝ) : ℂ)‖ = 1 / 6 * ‖w - (c : ℂ)‖ := by
  rw [inPants, show ((1 / 3 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) * w - ((1 / 3 + c / 6 : ℝ) : ℂ) =
    ((1 / 6 : ℝ) : ℂ) * (w - c) by push_cast; ring, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

/-- The smaller pair of pants goes into the model with four circles. -/
theorem pantsPlane_inPants_mem {w : ℂ} (hw : w ∈ modelSurface 3) :
    pantsPlane (inPants w) ∈ modelSurface 4 := by
  obtain ⟨h1, h2, h3⟩ := (mem_modelSurface_three_iff w).1 hw
  have e0 := norm_inPants_sub w 0
  have e1 := norm_inPants_sub w (-1 / 3)
  have e2 := norm_inPants_sub w (1 / 3)
  rw [Complex.ofReal_zero, sub_zero, show (1 / 3 + 0 / 6 : ℝ) = 1 / 3 by norm_num] at e0
  rw [show (1 / 3 + -1 / 3 / 6 : ℝ) = 5 / 18 by norm_num] at e1
  rw [show (1 / 3 + 1 / 3 / 6 : ℝ) = 7 / 18 by norm_num] at e2
  have e3 := norm_sub_norm_le (inPants w) ((1 / 3 : ℝ) : ℂ)
  have e4 := sub_le_norm_sub (inPants w) (-1 / 3) (1 / 3)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at e3
  rw [abs_of_pos (by norm_num)] at e4
  exact (pantsPlane_mem_iff _).2 ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The points that go to the model with four circles and do not lie in the second hole. -/
theorem mem_of_pantsPlane_mem {z : ℂ} (hz : pantsPlane z ∈ modelSurface 4)
    (h : 1 / 6 ≤ ‖z - ((1 / 3 : ℝ) : ℂ)‖) : z ∈ modelSurface 3 := by
  obtain ⟨h1, h2, -, -⟩ := (pantsPlane_mem_iff z).1 hz
  exact (mem_modelSurface_three_iff z).2 ⟨h1, h2, h⟩

/-- The points that go to the model with four circles and lie in the second hole. -/
theorem exists_inPants_of_pantsPlane_mem {z : ℂ} (hz : pantsPlane z ∈ modelSurface 4)
    (h : ‖z - ((1 / 3 : ℝ) : ℂ)‖ ≤ 1 / 6) : ∃ w ∈ modelSurface 3, inPants w = z := by
  obtain ⟨-, -, h3, h4⟩ := (pantsPlane_mem_iff z).1 hz
  have hw : inPants (6 * (z - ((1 / 3 : ℝ) : ℂ))) = z := by
    rw [inPants]
    push_cast
    ring
  refine ⟨_, (mem_modelSurface_three_iff _).2 ?_, hw⟩
  have e0 := norm_inPants_sub (6 * (z - ((1 / 3 : ℝ) : ℂ))) 0
  have e1 := norm_inPants_sub (6 * (z - ((1 / 3 : ℝ) : ℂ))) (-1 / 3)
  have e2 := norm_inPants_sub (6 * (z - ((1 / 3 : ℝ) : ℂ))) (1 / 3)
  rw [hw, Complex.ofReal_zero, sub_zero, show (1 / 3 + 0 / 6 : ℝ) = 1 / 3 by norm_num] at e0
  rw [hw, show (1 / 3 + -1 / 3 / 6 : ℝ) = 5 / 18 by norm_num] at e1
  rw [hw, show (1 / 3 + 1 / 3 / 6 : ℝ) = 7 / 18 by norm_num] at e2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The points that go to the model with four circles lie in one of the pairs of pants. -/
theorem mem_or_exists_inPants {z : ℂ} (hz : pantsPlane z ∈ modelSurface 4) :
    z ∈ modelSurface 3 ∨ ∃ w ∈ modelSurface 3, inPants w = z :=
  (le_total _ _).imp (mem_of_pantsPlane_mem hz) (exists_inPants_of_pantsPlane_mem hz)

end ComplementaryLemmas
