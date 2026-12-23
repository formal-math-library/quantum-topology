/-
The curves of the standard filling of a model surface and of its closing, in space.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDiagram
import Canon.Homfly.GraphBasis.Proofs.Existence.Region

/-!
# The curves of the pairing

Space has the abscissa, the ordinate and, third, the normal of the middle plane of the handlebody.
In the handlebody one coupon lies in the middle plane below the holes, with a leg to the upper
sheet for each mark and a loop round each hole.  In the outside a second coupon lies in the same
plane above the disc, with a leg from the sheet for each mark and, for each hole, a hook through
it, in front of the plane on the left and behind it on the right.  Seen from the third direction
the two coupons are the bottom and the top of the drawing of the pairing; at the coupons the
strands fan out to equally spaced places, and the heights of tops and bottoms are staggered.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.markPlace`, `rowPort`, `footPort`, `portPlace`: places.
* `SkeinStructure.GraphBasis.Pairing.lowerSquare`, `lowerLeg`, `lowerLegNormal`, `loop`: the
  figure in the handlebody.
* `SkeinStructure.GraphBasis.Pairing.upperSquare`, `upperLeg`, `upperLegNormal`, `hook`: the
  figure in the outside.  Loops and hooks have the normal `(0, 0, 1)`.
-/

open scoped ContDiff
open RibbonGraphB Real Set
open DGGPR.Spanning (legPlace)
open DGGPR.StateSpace.Handlebody (loopProfile loopProfile_of_le loopProfile_of_ge)

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

variable (G n : ℕ)

/-! ### Places -/

/-- The right end of the two coupons. -/
def couponRight : ℝ := if G = 0 then 3 / 4 else 3 * G + 8 / 5

/-- The abscissa of the place `i` of `m` on a base of either coupon. -/
def portPlace (m : ℕ) (i : Fin m) : ℝ := -(3 / 4) + legPlace m i * (couponRight G + 3 / 4)

/-- The abscissa of a mark on the sheet. -/
def markPlace (i : Fin n) : ℝ := -(1 / 2) + legPlace n i

/-- The place of the leg of a mark among the ports of a coupon. -/
def rowPort (i : Fin n) : Fin (n + 2 * G) := Fin.castAdd _ i

/-- The place of a foot of the loop or of the hook of a hole, the right one for `true`. -/
def footPort (j : Fin G) (e : Bool) : Fin (n + 2 * G) :=
  ⟨n + 2 * j + e.toNat, by
    have := j.2
    cases e <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

/-- The shift upwards of the loop and of the hook of the hole `j`. -/
def stagger (j : ℕ) : ℝ := j / (100 * (G + 1))

/-- The ordinate of the base of the upper coupon, beyond the disc. -/
def upperLevel : ℝ := 4 * (G : ℝ) + 4

/-- The weight of the places on the lower coupon, one minus that of the places higher up. -/
def lowerFan (y : ℝ) : ℝ := 1 - smoothStep (-(3 / 2)) (-(5 / 4)) y

/-- The weight of the places on the upper coupon. -/
def upperFan (y : ℝ) : ℝ := smoothStep (15 / 16 * upperLevel G) (upperLevel G) y

/-! ### In the handlebody -/

/-- The lower coupon. -/
def lowerSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(3 / 4) + q.1 * (couponRight G + 3 / 4), -(8 / 5) + q.2 / 10, 0)

/-- The ordinate along a leg of the lower coupon. -/
def lowerLegOrdinate (s : ℝ) : ℝ := -(3 / 2) * (1 - s) * (1 - smoothStep (1 / 2) (3 / 4) s)

/-- The normal coordinate along a leg of the lower coupon. -/
def lowerLegDepth (s : ℝ) : ℝ := sheetHeight G * (s * smoothStep (1 / 4) (1 / 2) s)

/-- A leg of the lower coupon: from its port up, and vertically into the sheet at its mark. -/
def lowerLeg (i : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  (markPlace n i +
      lowerFan (lowerLegOrdinate s) * (portPlace G (n + 2 * G) (rowPort G n i) - markPlace n i),
    lowerLegOrdinate s, lowerLegDepth G s)

/-- The normal of a leg of the lower coupon. -/
def lowerLegNormal (s : ℝ) : ℝ × ℝ × ℝ :=
  (0, -deriv (lowerLegDepth G) s, deriv lowerLegOrdinate s)

/-- The greatest ordinate of the loop round a hole, less that of its feet. -/
def loopRise (j : ℕ) : ℝ := 13 / 4 + stagger G j

/-- The ordinate along a loop. -/
def loopOrdinate (j : ℕ) (s : ℝ) : ℝ := -(3 / 2) + loopRise G j * sin (π * s)

/-- The abscissa of a foot of the loop or of the hook of a hole beyond its natural one `q`. -/
def footShift (j : Fin G) (e : Bool) (q : ℝ) : ℝ := portPlace G (n + 2 * G) (footPort G n j e) - q

/-- The loop round the hole `j`, from left to right. -/
def loop (j : Fin G) (s : ℝ) : ℝ × ℝ × ℝ :=
  (centre j - 29 / 20 * loopProfile s + lowerFan (loopOrdinate G j s) *
      ((1 + loopProfile s) / 2 * footShift G n j false (centre j - 29 / 20) +
        (1 - loopProfile s) / 2 * footShift G n j true (centre j + 29 / 20)),
    loopOrdinate G j s, 0)

/-! ### In the outside -/

/-- The upper coupon. -/
def upperSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(3 / 4) + q.1 * (couponRight G + 3 / 4), upperLevel G + q.2 / 10, 0)

/-- The ordinate along a leg of the upper coupon. -/
def upperLegOrdinate (s : ℝ) : ℝ := upperLevel G * (s * smoothStep (1 / 8) (1 / 4) s)

/-- The normal coordinate along a leg of the upper coupon. -/
def upperLegDepth (s : ℝ) : ℝ :=
  (1 - smoothStep (3 / 4) (7 / 8) s) * (sheetHeight G * (1 + s))

/-- A leg of the upper coupon: vertically out of the sheet at its mark, and up to its port. -/
def upperLeg (i : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  (markPlace n i + upperFan G (upperLegOrdinate G s) *
      (portPlace G (n + 2 * G) (rowPort G n i) - markPlace n i),
    upperLegOrdinate G s, upperLegDepth G s)

/-- The normal of a leg of the upper coupon. -/
def upperLegNormal (s : ℝ) : ℝ × ℝ × ℝ :=
  (0, -deriv (upperLegDepth G) s, deriv (upperLegOrdinate G) s)

/-- The width in the parameter of the bottom of a hook. -/
def hookWidth : ℝ := 1 / (4 * ((G : ℝ) + 1))

/-- The bottom of a hook has positive width. -/
theorem hookWidth_pos : 0 < hookWidth G := by unfold hookWidth; positivity

/-- The ordinate along a hook. -/
def hookOrdinate (j : ℕ) (s : ℝ) : ℝ :=
  stagger G j + (upperLevel G - stagger G j) * (2 * s - 1) ^ 2

/-- The sideways profile of a hook: one on its left and minus one on its right. -/
def hookProfile (s : ℝ) : ℝ := loopProfile ((1 + (2 * s - 1) / hookWidth G) / 2)

/-- The normal coordinate along a hook: in front on the left, behind on the right, and zero near
the coupon. -/
def hookDepth (j : ℕ) (s : ℝ) : ℝ :=
  -(2 * ((2 * s - 1) / √((2 * s - 1) ^ 2 + hookWidth G ^ 2))) *
    (1 - smoothStep (3 / 4 * upperLevel G) (7 / 8 * upperLevel G) (hookOrdinate G j s))

/-- The hook through the hole `j`, from left to right. -/
def hook (j : Fin G) (s : ℝ) : ℝ × ℝ × ℝ :=
  (centre j + 1 / 24 - 7 / 24 * hookProfile G s + upperFan G (hookOrdinate G j s) *
      ((1 + hookProfile G s) / 2 * footShift G n j false (centre j - 1 / 4) +
        (1 - hookProfile G s) / 2 * footShift G n j true (centre j + 1 / 3)),
    hookOrdinate G j s, hookDepth G j s)

/-! ### Smoothness -/

/-- The normal coordinate along a leg of the lower coupon is smooth. -/
theorem contDiff_lowerLegDepth : ContDiff ℝ ∞ (lowerLegDepth G) :=
  contDiff_const.mul (contDiff_id.mul (contDiff_smoothStep _ _))

/-- The ordinate along a leg of the lower coupon is smooth. -/
theorem contDiff_lowerLegOrdinate : ContDiff ℝ ∞ lowerLegOrdinate :=
  (contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
    (contDiff_const.sub (contDiff_smoothStep _ _))

/-- The normal coordinate along a leg of the upper coupon is smooth. -/
theorem contDiff_upperLegDepth : ContDiff ℝ ∞ (upperLegDepth G) :=
  (contDiff_const.sub (contDiff_smoothStep _ _)).mul
    (contDiff_const.mul (contDiff_const.add contDiff_id))

/-- The ordinate along a leg of the upper coupon is smooth. -/
theorem contDiff_upperLegOrdinate : ContDiff ℝ ∞ (upperLegOrdinate G) :=
  contDiff_const.mul (contDiff_id.mul (contDiff_smoothStep _ _))

/-- A leg of the lower coupon is smooth. -/
theorem contDiff_lowerLeg (i : Fin n) : ContDiff ℝ ∞ (lowerLeg G n i) := by
  have h := contDiff_lowerLegOrdinate
  have h' := contDiff_lowerLegDepth G
  have hs := contDiff_smoothStep (-(3 / 2)) (-(5 / 4))
  unfold lowerLeg lowerFan
  fun_prop

/-- Its normal is smooth. -/
theorem contDiff_lowerLegNormal : ContDiff ℝ ∞ (lowerLegNormal G) :=
  contDiff_const.prodMk ((contDiff_infty_iff_deriv.1 (contDiff_lowerLegDepth G)).2.neg.prodMk
    (contDiff_infty_iff_deriv.1 contDiff_lowerLegOrdinate).2)

/-- A leg of the upper coupon is smooth. -/
theorem contDiff_upperLeg (i : Fin n) : ContDiff ℝ ∞ (upperLeg G n i) := by
  have h := contDiff_upperLegOrdinate G
  have h' := contDiff_upperLegDepth G
  have hs := contDiff_smoothStep (15 / 16 * upperLevel G) (upperLevel G)
  unfold upperLeg upperFan
  fun_prop

/-- Its normal is smooth. -/
theorem contDiff_upperLegNormal : ContDiff ℝ ∞ (upperLegNormal G) :=
  contDiff_const.prodMk ((contDiff_infty_iff_deriv.1 (contDiff_upperLegDepth G)).2.neg.prodMk
    (contDiff_infty_iff_deriv.1 (contDiff_upperLegOrdinate G)).2)

/-- A loop is smooth. -/
theorem contDiff_loop (j : Fin G) : ContDiff ℝ ∞ (loop G n j) := by
  have h := DGGPR.StateSpace.Handlebody.contDiff_loopProfile
  have hs := contDiff_smoothStep (-(3 / 2)) (-(5 / 4))
  unfold loop loopOrdinate lowerFan
  fun_prop

/-- The normal coordinate along a hook is smooth. -/
theorem contDiff_hookDepth (j : ℕ) : ContDiff ℝ ∞ (hookDepth G j) := by
  have hs := contDiff_smoothStep (3 / 4 * upperLevel G) (7 / 8 * upperLevel G)
  have hr : ContDiff ℝ ∞ fun s : ℝ => √((2 * s - 1) ^ 2 + hookWidth G ^ 2) :=
    ContDiff.sqrt (by fun_prop) fun s => ne_of_gt
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hookWidth_pos G) 2))
  have hq : ContDiff ℝ ∞ fun s : ℝ => (2 * s - 1) / √((2 * s - 1) ^ 2 + hookWidth G ^ 2) :=
    ContDiff.div (by fun_prop) hr fun s => (Real.sqrt_pos.2
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hookWidth_pos G) 2))).ne'
  exact (contDiff_const.mul hq).neg.mul
    (contDiff_const.sub (hs.comp (by unfold hookOrdinate; fun_prop)))

/-- A hook is smooth. -/
theorem contDiff_hook (j : Fin G) : ContDiff ℝ ∞ (hook G n j) := by
  have h := DGGPR.StateSpace.Handlebody.contDiff_loopProfile
  have h' := contDiff_hookDepth G j
  have hs := contDiff_smoothStep (15 / 16 * upperLevel G) (upperLevel G)
  unfold hook hookOrdinate hookProfile upperFan
  fun_prop

/-! ### Ends -/

/-- The upper coupon is above the middle of the disc. -/
theorem upperLevel_pos : 0 < upperLevel G := by unfold upperLevel; positivity

/-- A leg of the lower coupon starts at its port. -/
theorem lowerLeg_zero (i : Fin n) :
    lowerLeg G n i 0 = lowerSquare G (legPlace (n + 2 * G) (rowPort G n i), 1) := by
  have e : lowerLegOrdinate 0 = -(3 / 2) := by
    rw [lowerLegOrdinate,
      smoothStep_of_le (show (1 / 2 : ℝ) < 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    ring
  simp only [lowerLeg, lowerSquare, e, lowerLegDepth, lowerFan, portPlace,
    smoothStep_of_le (show (-(3 / 2) : ℝ) < -(5 / 4) by norm_num) le_rfl, Prod.mk.injEq]
  exact ⟨by ring, by norm_num, by ring⟩

/-- A leg of the lower coupon ends on the sheet at its mark. -/
theorem lowerLeg_one (i : Fin n) : lowerLeg G n i 1 = (markPlace n i, 0, sheetHeight G) := by
  simp only [lowerLeg, lowerLegOrdinate, lowerLegDepth, lowerFan, sub_self, mul_zero, zero_mul,
    smoothStep_of_ge (show (-(3 / 2) : ℝ) < -(5 / 4) by norm_num)
      (show (-(5 / 4) : ℝ) ≤ 0 by norm_num),
    smoothStep_of_ge (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  simp

/-- A leg of the upper coupon starts on the sheet at its mark. -/
theorem upperLeg_zero (i : Fin n) : upperLeg G n i 0 = (markPlace n i, 0, sheetHeight G) := by
  have hY := upperLevel_pos G
  simp only [upperLeg, upperLegOrdinate, upperLegDepth, upperFan, zero_mul, mul_zero,
    smoothStep_of_le (show (15 / 16 : ℝ) * upperLevel G < upperLevel G by linarith)
      (show (0 : ℝ) ≤ 15 / 16 * upperLevel G by positivity),
    smoothStep_of_le (show (3 / 4 : ℝ) < 7 / 8 by norm_num) (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
  simp

/-- A leg of the upper coupon ends at its port. -/
theorem upperLeg_one (i : Fin n) :
    upperLeg G n i 1 = upperSquare G (legPlace (n + 2 * G) (rowPort G n i), 0) := by
  have hY := upperLevel_pos G
  simp only [upperLeg, upperSquare, upperLegOrdinate, upperLegDepth, upperFan, one_mul, mul_one,
    smoothStep_of_ge (show (1 / 8 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) ≤ 1 by norm_num),
    smoothStep_of_ge (show (15 / 16 : ℝ) * upperLevel G < upperLevel G by linarith) le_rfl,
    smoothStep_of_ge (show (3 / 4 : ℝ) < 7 / 8 by norm_num) (show (7 / 8 : ℝ) ≤ 1 by norm_num),
    portPlace, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- A loop has its feet on the lower coupon. -/
theorem loop_level (j : Fin G) (e : Bool) :
    loop G n j (level e) = lowerSquare G (legPlace (n + 2 * G) (footPort G n j e), 1) := by
  have hF : lowerFan (-(3 / 2)) = 1 := by
    simp [lowerFan, smoothStep_of_le (show (-(3 / 2) : ℝ) < -(5 / 4) by norm_num) le_rfl]
  cases e <;>
    simp only [loop, loopOrdinate, lowerSquare, level, Bool.false_eq_true, if_false, if_true,
      mul_zero, sin_zero, mul_one, sin_pi, add_zero, hF, footShift, portPlace,
      loopProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
      loopProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num), Prod.mk.injEq] <;>
    exact ⟨by ring, by norm_num, trivial⟩

/-- A hook has its feet on the upper coupon. -/
theorem hook_level (j : Fin G) (e : Bool) :
    hook G n j (level e) = upperSquare G (legPlace (n + 2 * G) (footPort G n j e), 0) := by
  have hY := upperLevel_pos G
  have hw : 1 ≤ 1 / hookWidth G := by
    rw [hookWidth, one_div_one_div]
    linarith [Nat.cast_nonneg (α := ℝ) G]
  have hF : upperFan G (upperLevel G) = 1 :=
    smoothStep_of_ge (show (15 / 16 : ℝ) * upperLevel G < upperLevel G by linarith) le_rfl
  have hO : hookOrdinate G j (level e) = upperLevel G := by
    cases e <;> norm_num [hookOrdinate, level]
  have hD : hookDepth G j (level e) = 0 := by
    rw [hookDepth, hO, smoothStep_of_ge (show 3 / 4 * upperLevel G < 7 / 8 * upperLevel G by
      linarith) (by linarith)]
    ring
  have hP : hookProfile G (level e) = if e then -1 else 1 := by
    cases e
    · refine loopProfile_of_le ?_
      simp only [level]
      norm_num [neg_div] at hw ⊢
      linarith
    · refine loopProfile_of_ge ?_
      simp only [level]
      norm_num at hw ⊢
      linarith
  cases e <;>
    simp only [hook, upperSquare, hO, hD, hP, hF, Bool.false_eq_true, if_false, if_true,
      footShift, portPlace, Prod.mk.injEq] <;>
    exact ⟨by ring, by norm_num, trivial⟩

end SkeinStructure.GraphBasis.Pairing

end
