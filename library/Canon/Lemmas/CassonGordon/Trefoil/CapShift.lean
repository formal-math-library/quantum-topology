/-
The segment towards the translation by cusp on the caps.
-/
import Canon.Lemmas.CassonGordon.Trefoil.EndShift
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The segment on the caps

Around the point `(j/3, 0)` of the first pair of coordinates the segment of the vector of the
`j`th end rotates the disc and translates the other two coordinates.

## Main definitions

* `Knot.CassonGordon.Hex.discCoord`: the coordinate about `(j/3, 0)`.
* `Knot.CassonGordon.Hex.capShift`: the rotations and translations.

## Main results

* `Knot.CassonGordon.Hex.capShift_zero`, `Knot.CassonGordon.Hex.capShift_one`,
  `Knot.CassonGordon.Hex.capShift_capPoint`, `Knot.CassonGordon.Hex.continuousAt_capShift`,
  `Knot.CassonGordon.Hex.norm_discCoord_capShift`.
-/

open Set Complex Manifold
open scoped Real
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The representative in `[-1/2, 1/2)`. -/
def nearRep (x : AddCircle (1 : ℝ)) : ℝ := AddCircle.equivIco (1 : ℝ) (-(1 / 2)) x

theorem coe_nearRep (x : AddCircle (1 : ℝ)) : (nearRep x : AddCircle (1 : ℝ)) = x :=
  AddCircle.coe_equivIco

theorem nearRep_coe {r : ℝ} (h : |r| < 1 / 2) : nearRep r = r :=
  AddCircle.equivIco_coe_of_mem ⟨(abs_lt.1 h).1.le, by linarith [(abs_lt.1 h).2]⟩

theorem continuousAt_nearRep {x : AddCircle (1 : ℝ)} (h : |nearRep x| < 1 / 2) :
    ContinuousAt nearRep x := by
  refine continuousAt_subtype_val.comp
    (AddCircle.continuousAt_equivIco (1 : ℝ) (-(1 / 2)) fun he => ?_)
  rw [he] at h
  rw [nearRep, AddCircle.equivIco_coe_of_mem ⟨le_rfl, by linarith⟩] at h
  norm_num at h

/-- The coordinate about `(j/3, 0)` of the first pair. -/
def discCoord (j : ZMod 3) (p : FlatTorus 4) : ℂ :=
  ⟨nearRep (p 0 - ((j.val : ℝ) / 3 : ℝ)), nearRep (p 1)⟩

theorem continuousAt_discCoord {j : ZMod 3} {p : FlatTorus 4} (h : ‖discCoord j p‖ < 1 / 2) :
    ContinuousAt (discCoord j) p := by
  have h0 : ContinuousAt (fun q : FlatTorus 4 => nearRep (q 0 - ((j.val : ℝ) / 3 : ℝ))) p :=
    (continuousAt_nearRep ((abs_re_le_norm (discCoord j p)).trans_lt h)).comp
      (f := fun q : FlatTorus 4 => q 0 - ((j.val : ℝ) / 3 : ℝ))
      (((continuous_apply 0).sub continuous_const).continuousAt)
  have h1 : ContinuousAt (fun q : FlatTorus 4 => nearRep (q 1)) p :=
    (continuousAt_nearRep ((abs_im_le_norm (discCoord j p)).trans_lt h)).comp
      (f := fun q : FlatTorus 4 => q 1) (continuous_apply 1).continuousAt
  exact equivRealProdCLM.symm.continuous.continuousAt.comp (h0.prodMk h1)

/-- The rotation of the disc about `(j/3, 0)` and the translation of the other coordinates. -/
def capShift (j : ZMod 3) (x : ℝ × FlatTorus 4) : FlatTorus 4 :=
  let w := exp ((2 * π * (x.1 * paramVector j 1) : ℝ) * I) * discCoord j x.2
  ![((((j.val : ℝ) / 3 + w.re : ℝ)) : AddCircle (1 : ℝ)), ((w.im : ℝ) : AddCircle (1 : ℝ)),
    x.2 2 + ((x.1 * paramVector j 2 : ℝ) : AddCircle (1 : ℝ)), x.2 3]

/-- The shift rotates the coordinate about the centre. -/
theorem discCoord_capShift {j : ZMod 3} {p : FlatTorus 4} (h : ‖discCoord j p‖ < 1 / 2) (t : ℝ) :
    discCoord j (capShift j (t, p)) =
      exp ((2 * π * (t * paramVector j 1) : ℝ) * I) * discCoord j p := by
  set w := exp ((2 * π * (t * paramVector j 1) : ℝ) * I) * discCoord j p with hw
  have hn : ‖w‖ < 1 / 2 := by rwa [hw, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have h0 : capShift j (t, p) 0 - ((j.val : ℝ) / 3 : ℝ) = ((w.re : ℝ) : AddCircle (1 : ℝ)) := by
    show ((((j.val : ℝ) / 3 + w.re : ℝ)) : AddCircle (1 : ℝ)) - ((j.val : ℝ) / 3 : ℝ) = _
    rw [AddCircle.coe_add, add_sub_cancel_left]
  refine Complex.ext ?_ ?_
  · show nearRep (capShift j (t, p) 0 - ((j.val : ℝ) / 3 : ℝ)) = w.re
    rw [h0, nearRep_coe ((abs_re_le_norm w).trans_lt hn)]
  · exact nearRep_coe ((abs_im_le_norm w).trans_lt hn)

theorem norm_discCoord_capShift {j : ZMod 3} {p : FlatTorus 4} (h : ‖discCoord j p‖ < 1 / 2)
    (t : ℝ) : ‖discCoord j (capShift j (t, p))‖ = ‖discCoord j p‖ := by
  rw [discCoord_capShift h, norm_mul, norm_exp_ofReal_mul_I, one_mul]

theorem capShift_three (j : ZMod 3) (t : ℝ) (p : FlatTorus 4) : capShift j (t, p) 3 = p 3 := rfl

theorem capShift_of_exp_eq_one {j : ZMod 3} {t : ℝ}
    (h : exp ((2 * π * (t * paramVector j 1) : ℝ) * I) = 1) (p : FlatTorus 4) :
    capShift j (t, p) =
      ![p 0, p 1, p 2 + ((t * paramVector j 2 : ℝ) : AddCircle (1 : ℝ)), p 3] := by
  funext i
  simp only [capShift, h, one_mul]
  fin_cases i
  · show ((((j.val : ℝ) / 3 + nearRep (p 0 - ((j.val : ℝ) / 3 : ℝ)) : ℝ)) : AddCircle (1 : ℝ)) = p 0
    rw [AddCircle.coe_add, coe_nearRep, add_sub_cancel]
  · exact coe_nearRep (p 1)
  · rfl
  · rfl

theorem capShift_zero (j : ZMod 3) (p : FlatTorus 4) : capShift j (0, p) = p := by
  rw [capShift_of_exp_eq_one (by simp)]
  funext i
  fin_cases i <;> simp

theorem capShift_one (j : ZMod 3) (p : FlatTorus 4) : capShift j (1, p) = capAct (1, 0) p := by
  rw [capShift_of_exp_eq_one (by fin_cases j <;> simp [paramVector, Complex.exp_neg]), capAct,
    Manifold.FlatTorus.addDiffeo_apply]
  funext i
  change _ = (proj (capVector (1, 0)) i + p i : AddCircle (1 : ℝ))
  fin_cases i
  · simp [capVector, proj]
  · simp [capVector, proj]
  · have hj : ((paramVector j 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) := by
      fin_cases j
      · simp [paramVector]
      · rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        exact ⟨-1, by simp [paramVector]; norm_num⟩
      · simp [paramVector]
    simp [capVector, proj, hj, ZMod.val_one, add_comm]
  · simp [capVector, proj]

/-- The coordinate of a point of a cap about its centre. -/
theorem discCoord_capPoint (j : ZMod 3) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    discCoord j (capPoint j y) = polar (2 * π) (y 0, y 1) := by
  have hn : ‖polar (2 * π) (y 0, y 1)‖ < 1 / 2 := by
    rw [norm_polar _ hy.1.le]
    exact hy.2.trans (by norm_num)
  refine Complex.ext ?_ ?_
  · show nearRep (((capLift j y 0 : ℝ) : AddCircle (1 : ℝ)) - ((j.val : ℝ) / 3 : ℝ)) = _
    rw [← AddCircle.coe_sub,
      show capLift j y 0 - (j.val : ℝ) / 3 = (polar (2 * π) (y 0, y 1)).re by simp [capLift],
      nearRep_coe ((abs_re_le_norm _).trans_lt hn)]
  · exact nearRep_coe ((abs_im_le_norm _).trans_lt hn)

/-- **The segment on a cap.** -/
theorem capShift_capPoint (j : ZMod 3) (t : ℝ) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    capShift j (t, capPoint j y) = capPoint j (y + t • paramVector j) := by
  have hp : exp ((2 * π * (t * paramVector j 1) : ℝ) * I) * polar (2 * π) (y 0, y 1) =
      polar (2 * π) ((y + t • paramVector j) 0, (y + t • paramVector j) 1) := by
    simp only [polar, PiLp.add_apply, PiLp.smul_apply, paramVector_zero_coord, smul_eq_mul,
      mul_zero, add_zero, mul_left_comm (exp _) _, ← Complex.exp_add]
    push_cast
    ring_nf
  funext i
  simp only [capShift]
  rw [discCoord_capPoint j hy, hp]
  fin_cases i <;> simp [capPoint, capLift, proj, paramVector_three_coord]

/-- The shift is continuous around the centre. -/
theorem continuousAt_capShift {j : ZMod 3} {x : ℝ × FlatTorus 4}
    (h : ‖discCoord j x.2‖ < 1 / 2) : ContinuousAt (capShift j) x := by
  have hw : ContinuousAt (fun z : ℝ × FlatTorus 4 =>
      exp ((2 * π * (z.1 * paramVector j 1) : ℝ) * I) * discCoord j z.2) x :=
    (Continuous.continuousAt (by fun_prop)).mul
      ((continuousAt_discCoord h).comp continuous_snd.continuousAt)
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact continuous_quotient_mk'.continuousAt.comp
      (continuousAt_const.add (continuous_re.continuousAt.comp hw))
  · exact continuous_quotient_mk'.continuousAt.comp (continuous_im.continuousAt.comp hw)
  · exact ((continuous_apply 2).comp continuous_snd).continuousAt.add
      (continuous_quotient_mk'.continuousAt.comp (Continuous.continuousAt (by fun_prop)))
  · exact ((continuous_apply 3).comp continuous_snd).continuousAt

end Knot.CassonGordon.Hex

end
