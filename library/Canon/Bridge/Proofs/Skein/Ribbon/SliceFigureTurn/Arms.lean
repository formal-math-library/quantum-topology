import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Space

/-!
# The arms of a turned cup or cap

Above the arc of a turned cup, and below that of a turned cap, the turned middle consists of two
graphs over the height. Beyond the crossing they are the arms of the plain middle; in the crossing
they are given by the crossing and, on the twisted one, the normal is given by the twist.

## Main definitions

* `RibbonSkein.OtherBridge.turnBack`: the parameter on an arm of a height.

## Main results

* `RibbonSkein.OtherBridge.turnMoved_back_high`, `turnMoved_back_low`, `turnNormal_back`.
* `RibbonSkein.OtherBridge.image_turnBack`: the parameters of the arms.
-/

noncomputable section

open Set Function Complex RibbonGraphB
open scoped ContDiff

namespace RibbonSkein.OtherBridge

/-- The parameter at which the arm `i` has the height `h`. -/
def turnBack (top : Bool) (i : Fin 2) (h : ℝ) : ℝ := turnParam top i (-turnLevel top h)

/-- Whether the arm `i` continues the right end of the plain arc. -/
def turnRight (top : Bool) (i : Fin 2) : Prop := i = bif top then 1 else 0

instance (top : Bool) (i : Fin 2) : Decidable (turnRight top i) := by
  unfold turnRight
  infer_instance

/-- The sign of the change of the parameter along the arm `i`. -/
def turnBackSign (top : Bool) (i : Fin 2) : ℝ := outward (armUp (!top) i) * outward top

theorem turnBack_eq (top : Bool) (i : Fin 2) (h : ℝ) :
    turnBack top i h = if turnRight top i then 1 + turnLevel top h else -turnLevel top h := by
  fin_cases i <;> cases top <;> simp [turnBack, turnParam, armParam, turnRight]

theorem le_turnLevel {top : Bool} {d h : ℝ}
    (hd : outward top * turnHeight top d ≤ outward top * h) : d ≤ turnLevel top h := by
  by_contra hlt
  have := outward_mul_turnHeight_lt (top := top) (not_le.1 hlt)
  rw [turnHeight_turnLevel] at this
  linarith

theorem turnLevel_le {top : Bool} {d h : ℝ}
    (hd : outward top * h ≤ outward top * turnHeight top d) : turnLevel top h ≤ d := by
  by_contra hlt
  have := outward_mul_turnHeight_lt (top := top) (not_le.1 hlt)
  rw [turnHeight_turnLevel] at this
  linarith

theorem hasDerivAt_turnLevel (top : Bool) (h : ℝ) :
    HasDerivAt (turnLevel top) (deriv (turnHeight top) (turnLevel top h))⁻¹ h := by
  have hd := ((contDiff_turnLevel top).differentiable (by simp) h).hasDerivAt
  have hc := (((contDiff_turnHeight top).differentiable (by simp)) _).hasDerivAt.comp h hd
  rw [show turnHeight top ∘ turnLevel top = id from funext (turnHeight_turnLevel top)] at hc
  have := hc.unique (hasDerivAt_id h)
  rwa [eq_inv_of_mul_eq_one_right this] at hd

/-- The parameter on an arm changes with the sign of the arm. -/
theorem exists_hasDerivAt_turnBack (top : Bool) (i : Fin 2) (h : ℝ) :
    ∃ c > (0 : ℝ), HasDerivAt (turnBack top i) (c * turnBackSign top i) h := by
  have hH := outward_mul_deriv_turnHeight top (turnLevel top h)
  have hl := hasDerivAt_turnLevel top h
  set D := deriv (turnHeight top) (turnLevel top h) with hD
  refine ⟨(outward top * D)⁻¹, inv_pos.2 (by linarith), ?_⟩
  have e : (outward top * D)⁻¹ * turnBackSign top i = if turnRight top i then D⁻¹ else -D⁻¹ := by
    fin_cases i <;> cases top <;>
      simp [turnBackSign, turnRight, armUp, outward]
  rw [show turnBack top i = fun h => if turnRight top i then 1 + turnLevel top h else
    -turnLevel top h from funext (turnBack_eq top i), e]
  split_ifs
  exacts [hl.const_add 1, hl.neg]

/-- The level of the plain arc on an arm. -/
theorem plainArc_back (top : Bool) (i : Fin 2) {h : ℝ} (hd : 0 ≤ turnLevel top h) :
    plainArc (turnBack top i h) =
      ((((if turnRight top i then 1 / 4 else -(1 / 4)) : ℝ) : ℂ), turnLevel top h) := by
  rw [turnBack_eq]
  split_ifs
  · rw [plainArc_of_ge (by linarith)]
    simp
  · rw [plainArc_of_le (by linarith)]
    simp

/-- Beyond the crossing an arm is the arm of the plain middle. -/
theorem turnMoved_back_high (top : Bool) (L : ℕ) (i : Fin 2) {h : ℝ}
    (hd : 4 / 9 ≤ turnLevel top h) :
    turnMoved top L (turnBack top i h) = (1 / 2, armY L i h, h) := by
  have hp := plainArc_back top i (h := h) (by linarith)
  rw [turnMoved, turnCurve_of_high (by rw [hp]; exact hd)]
  refine Prod.ext (by simp [turnPlain]) (Prod.ext ?_ ?_)
  · have hr : turnRise top (-turnLevel top h) = h := by
      rw [turnRise, arcHeight_of_le (by linarith), neg_neg, turnHeight_turnLevel]
    simp [turnPlain, turnBack,
        turnY_param_of_le top L i (show -turnLevel top h ≤ 1 / 3 by linarith),
      hr]
  · simp only [turnPlain, turnBack, turnRise_param]
    simp [turnRise, arcHeight_of_le (show -turnLevel top h ≤ 1 / 3 by linarith)]

/-- In the crossing the arms are turned by the crossing. -/
theorem turnMoved_back_low (top : Bool) (L : ℕ) (i : Fin 2) {h : ℝ}
    (hd : turnLevel top h ∈ Icc (0 : ℝ) (5 / 3)) :
    turnMoved top L (turnBack top i h) =
      (1 / 2 + (if turnRight top i then (1 : ℝ) else -1) * (crossPoint (turnLevel top h)).im / 4,
        5 / 8 + outward top * (if turnRight top i then (1 : ℝ) else -1) *
          (crossPoint (turnLevel top h)).re / 16, h) := by
  have hp := plainArc_back top i (h := h) hd.1
  rw [turnMoved, turnPlain_eq_turnCube top L (by rw [hp]; exact hd.2), turnCurve, hp]
  split_ifs <;>
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [turnCube] <;> ring

/-- The normals of the arms. -/
theorem turnNormal_back (top : Bool) (i : Fin 2) {h : ℝ} (hd : 0 ≤ turnLevel top h) :
    turnNormal top (turnBack top i h) = if turnRight top i then
      ((twistPoint (turnLevel top h)).re,
        -(outward top * (twistPoint (turnLevel top h)).im / 4), 0) else (1, 0, 0) := by
  rw [turnBack_eq]
  split_ifs
  · rw [turnNormal, show 1 + turnLevel top h - 1 = turnLevel top h by ring]
  · have hq : twistPoint (-turnLevel top h - 1) = 1 := by
      rw [← exp_twistLog, twistLog_of_le (by linarith), exp_zero]
    simp [turnNormal, hq]

/-- Without twist the normal points along the first coordinate. -/
theorem turnNormal_back_of_le (top : Bool) (i : Fin 2) {h : ℝ}
    (hd : turnLevel top h ∈ Icc (0 : ℝ) (1 / 2)) :
    turnNormal top (turnBack top i h) = (1, 0, 0) := by
  have hq : twistPoint (turnLevel top h) = 1 := by
    rw [← exp_twistLog, twistLog_of_le hd.2, exp_zero]
  rw [turnNormal_back top i hd.1, hq]
  simp

/-- After the twist the normal points along the first coordinate. -/
theorem turnNormal_back_of_ge (top : Bool) (i : Fin 2) {h : ℝ}
    (hd : 7 / 9 ≤ turnLevel top h) : turnNormal top (turnBack top i h) = (1, 0, 0) := by
  have hq : twistPoint (turnLevel top h) = 1 := by
    rw [← exp_twistLog, twistLog_of_ge hd, neg_mul, exp_neg]
    push_cast
    rw [exp_two_pi_mul_I, inv_one]
  rw [turnNormal_back top i (by linarith), hq]
  simp

/-- The heights of the arms. -/
def turnArmRange (top : Bool) : Set ℝ := bif top then Icc (21 / 32) 1 else Icc 0 (43 / 64)

/-- **The parameters of the turned middle**: those of its arc and those of its arms. -/
theorem image_turnBack (top : Bool) :
    Icc (-11 : ℝ) 12 = Icc 0 1 ∪ ⋃ i, turnBack top i '' turnArmRange top := by
  have h0 : turnHeight top 0 = bif top then 21 / 32 else 43 / 64 := by
    cases top
    · rw [turnHeight_cap_of_le le_rfl]; simp
    · simp [turnHeight]
  have h11 := turnHeight_eleven top
  have himg : (fun h => -turnLevel top h) '' turnArmRange top = Icc (-11) 0 := by
    ext u
    constructor
    · rintro ⟨h, hh, rfl⟩
      have h1 : turnLevel top h ≤ 11 := turnLevel_le (by
        rw [h11]
        cases top <;> simp [turnArmRange, outward] at hh ⊢ <;> linarith [hh.1, hh.2])
      have h2 : 0 ≤ turnLevel top h := le_turnLevel (by
        rw [h0]
        cases top <;> simp [turnArmRange, outward] at hh ⊢ <;> linarith [hh.1, hh.2])
      exact ⟨by linarith, by linarith⟩
    · intro hu
      refine ⟨turnHeight top (-u), ?_, by simp⟩
      have h1 := outward_mul_turnHeight_le (top := top) (show 0 ≤ -u by linarith [hu.2])
      have h2 := outward_mul_turnHeight_le (top := top) (show -u ≤ 11 by linarith [hu.1])
      rw [h0] at h1
      rw [h11] at h2
      cases top <;> simp [turnArmRange, outward] at h1 h2 ⊢ <;> constructor <;> linarith
  have hb : ∀ i, turnBack top i '' turnArmRange top =
      armParam (bif top then i else i.rev) '' Icc (-11) 0 := fun i => by
    rw [← himg, image_image]
    rfl
  have hU : ⋃ i, turnBack top i '' turnArmRange top = Icc (-11) 0 ∪ Icc 1 12 := by
    have e0 : armParam 0 '' Icc (-11 : ℝ) 0 = Icc (-11) 0 := by
      rw [show armParam 0 = id from rfl, image_id]
    have e1 : armParam 1 '' Icc (-11 : ℝ) 0 = Icc 1 12 := by
      show (fun u : ℝ => 1 - u) '' Icc (-11 : ℝ) 0 = _
      rw [image_const_sub_Icc]
      norm_num
    ext x
    simp only [mem_iUnion, hb, Fin.exists_fin_two]
    cases top <;>
      simp only [cond_true, cond_false, Fin.rev_zero, mem_union,
        show (1 : Fin 2).rev = 0 from rfl, show Fin.last 1 = (1 : Fin 2) from rfl, e0, e1]
    exact Or.comm
  rw [hU, ← union_assoc, union_comm (Icc (0 : ℝ) 1) (Icc _ 0),
    Icc_union_Icc_eq_Icc
        (by norm_num) zero_le_one, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

end RibbonSkein.OtherBridge
