/-
The directions of the strands at the crossings of a drawn record.
-/
import Canon.Lemmas.BarNatan.TanglePicture.OrientedIso

/-!
# The crossings of the diagram that an oriented record draws

In a suitable coordinate at a crossing the over strand is the real axis, the under strand is the
imaginary axis, and both run in the positive direction.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_directed_axes`
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan

variable {s : List Bool}

/-- The darts of a crossing on the axes of the coordinate `axes`. -/
theorem axes_exp_markAngle (b : Bool) (q : Fin 4) :
    (if b then 1 + Complex.I else 1 - Complex.I) * Circle.exp (markAngle 4 q) =
      √2 * Complex.I ^ ((q : ℕ) + b.toNat) := by
  have h1 : (Circle.exp (markAngle 4 (0 : Fin 4)) : ℂ) = (√2 / 2 : ℝ) * (1 + Complex.I) := by
    rw [markAngle_four, Circle.coe_exp]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul]
      simp
    · rw [Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul]
      simp
  have h2 : (Circle.exp (markAngle 4 q) : ℂ) =
      Complex.I ^ (q : ℕ) * Circle.exp (markAngle 4 (0 : Fin 4)) := by
    rw [← exp_markAngle_mul_quarter 0 q, zero_add, Circle.coe_mul, coe_quarter, ← mul_assoc,
      ← mul_pow]
    simp
  rw [h2, h1, pow_add]
  push_cast
  cases b
  · simp only [Bool.false_eq_true, if_false, Bool.toNat_false, pow_zero, mul_one]
    linear_combination (√2 / 2 * Complex.I ^ (q : ℕ)) * -Complex.I_sq
  · simp only [if_true, Bool.toNat_true, pow_one]
    linear_combination (√2 / 2 * Complex.I ^ (q : ℕ)) * Complex.I_sq

/-- If opposite darts of a crossing have opposite directions, then the outgoing darts are those on
the positive sides of the two axes, up to a choice of the signs of the axes. -/
theorem start_iff_pos {S : Fin 4 → Bool} (hS : ∀ q, S (q + 2) = !S q) (b : Bool) (q : Fin 4)
    {r : ℝ} (hr : 0 < r) : S q ↔
      0 < (if S (if b then 3 else 0) then 1 else -1) * (r * Complex.I ^ ((q : ℕ) + b.toNat)).re +
        (if S (if b then 0 else 1) then 1 else -1) *
          (r * Complex.I ^ ((q : ℕ) + b.toNat)).im := by
  have h2 : S 2 = !S 0 := hS 0
  have h3 : S 3 = !S 1 := hS 1
  have hr' := hr.le
  fin_cases q <;> cases b <;> cases h0 : S 0 <;> cases h1 : S 1 <;>
    simp [pow_succ, h0, h1, h2, h3, hr, hr']

/-- **The crossing law for the diagram that an oriented record draws**: the strands at a crossing
run along the axes of a coordinate in the positive direction. -/
theorem OrientedTangleDiagram.exists_directed_axes {T : OrientedTangleDiagram s}
    (P : T.toTangleDiagram.Drawing) (c : T.Crossing) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, P.centre c ∈ e.source ∧ e (P.centre c) = 0 ∧ ∀ z ∈ e.source,
      (z ∈ P.curve ↔ (e z).im = 0 ∨ (e z).re = 0) ∧
        (z ∈ ⋃ c, P.strand c (T.oddOver c) ↔ (e z).im = 0) ∧
          (z ∈ P.spread (P.mark '' {x | T.start x}) ↔ z ∈ P.curve ∧ 0 < (e z).re + (e z).im) := by
  obtain ⟨δ, h⟩ := P.exists_hasCollar
  set b := T.oddOver c with hb
  set σ : ℝ := if T.start (.inr ⟨c, if b then 3 else 0⟩) then 1 else -1 with hσ
  set τ : ℝ := if T.start (.inr ⟨c, if b then 0 else 1⟩) then 1 else -1 with hτ
  have hσ0 : σ ≠ 0 := by rw [hσ]; split_ifs <;> norm_num
  have hτ0 : τ ≠ 0 := by rw [hτ]; split_ifs <;> norm_num
  let f : ℂ ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.trans
    (((Homeomorph.mulLeft₀ σ hσ0).prodCongr (Homeomorph.mulLeft₀ τ hτ0)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph)
  have hf : ∀ w, f w = ⟨σ * w.re, τ * w.im⟩ := fun w => rfl
  have h0 : P.coord c 0 = P.centre c := by rw [HoledDisc.coord, mul_zero, add_zero]
  refine ⟨((P.axes c b).trans f).toOpenPartialHomeomorph.restrOpen (P.coord c '' ball 0 1)
    (TangleDiagram.Drawing.isOpen_image_coord c 1), ⟨trivial, 0, mem_ball_self one_pos, h0⟩, ?_, ?_⟩
  · change f (P.axes c _ (P.centre c)) = 0
    rw [← h0, TangleDiagram.Drawing.axes_coord, mul_zero, hf]
    simp [Complex.ext_iff]
  rintro _ ⟨-, w, hw, rfl⟩
  have hw1 := (mem_ball_zero_iff.1 hw).le
  have hw2 : ‖w‖ ≤ 1 + δ := by linarith [h.pos]
  change (_ ↔ (f (P.axes c b (P.coord c w))).im = 0 ∨ (f (P.axes c b (P.coord c w))).re = 0) ∧
    (_ ↔ (f (P.axes c b (P.coord c w))).im = 0) ∧ (_ ↔ _ ∧ 0 <
      (f (P.axes c b (P.coord c w))).re + (f (P.axes c b (P.coord c w))).im)
  simp only [hf, mul_eq_zero, hσ0, hτ0, false_or]
  refine ⟨TangleDiagram.Drawing.coord_mem_curve_iff_axes h b hw2, ?_, ?_⟩
  · simp only [mem_iUnion, TangleDiagram.Drawing.coord_mem_strand_iff h hw2, exists_eq_left',
      TangleDiagram.Drawing.axes_coord_im, hw1, true_and]
    rfl
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [TangleDiagram.Drawing.axes_coord, h0]
    exact iff_of_false (fun h' => h'.2.1 c rfl) (by simp)
  rw [HoledDisc.coord_mem_spread_iff c hw0 hw1, TangleDiagram.Drawing.coord_mem_curve_iff h hw2,
    ← div_norm_mem_circlePoints_four hw0]
  have hn := norm_pos_iff.2 hw0
  have hu : ‖w / ‖w‖‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hn.ne']
  have key : ∀ q : Fin 4, (Circle.exp (markAngle 4 q) : ℂ) = w / ‖w‖ →
      (P.coord c (w / ‖w‖) ∈ P.mark '' {x | T.start x} ↔ 0 < σ * (P.axes c b (P.coord c w)).re +
        τ * (P.axes c b (P.coord c w)).im) := by
    intro q hq
    have h1 : w = ‖w‖ * Circle.exp (markAngle 4 q) := by
      rw [hq, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')]
    have h2 : P.axes c b (P.coord c w) = (‖w‖ * √2 : ℝ) * Complex.I ^ ((q : ℕ) + b.toNat) := by
      rw [TangleDiagram.Drawing.axes_coord, h1, mul_left_comm, axes_exp_markAngle, ← h1]
      push_cast
      ring
    rw [← hq, ← P.point_eq_coord, ← TangleDiagram.Drawing.mark_eq_point,
      P.mark_injective.mem_set_image, h2]
    exact start_iff_pos (S := fun q => T.start (.inr ⟨c, q⟩)) (T.start_opp c) b q
      (mul_pos hn (by positivity))
  constructor
  · intro h'
    obtain ⟨x, -, hx⟩ := id h'
    obtain ⟨A, hA, hxA⟩ := P.exists_arc x
    have h2 := (h.coord_mem_iff c _ hu.ge (by linarith [h.pos])).1 ⟨A, hA, hx ▸ hxA⟩
    rw [hu, Complex.ofReal_one, div_one] at h2
    obtain ⟨q, hq⟩ := id h2
    exact ⟨h2, (key q hq).1 h'⟩
  · rintro ⟨⟨q, hq⟩, h'⟩
    exact (key q hq).2 h'

end BarNatan
