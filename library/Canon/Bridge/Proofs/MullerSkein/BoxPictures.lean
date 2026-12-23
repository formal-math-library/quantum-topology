import Canon.Bridge.Proofs.MullerSkein.ExchangeBox
import Canon.Lemmas.Skein.Cut.CrossSlide

/-!
# The pictures of an exchange in a box and the path between them

The two straight pictures, with the upper end at the curve of slope `1` (`negPicture`) and at the
curve of slope `-1` (`posPicture`), and the crossed picture `crossPicture`, in which the upper end
leaves along the line of slope `-1` and crosses over to the line of slope `1`.  Three segments
lead from `negPicture` to `crossPicture`: the upper end is raised, the strands pass each other,
and the crossing gets its hills.

## Main definitions

* `Canon.MarkedSurface.BoxPicture.lerp`: a segment of pictures;
* `Canon.MarkedSurface.negPicture`, `posPicture`, `crossPicture`.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.MarkedSurface

open _root_.Skein (crossUpperY crossLowerY crossUpperZ crossLowerZ)

/-- The picture at the time `u` of the segment between two pictures, when on it the heights differ
where the slopes agree. -/
def BoxPicture.lerp (P Q : BoxPicture)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 4, x = 0 ∨
      (1 - u) * P.slope false x + u * Q.slope false x =
        (1 - u) * P.slope true x + u * Q.slope true x →
      1 / 2 < |(1 - u) * (P.height false x - P.height true x) +
        u * (Q.height false x - Q.height true x)|)
    (u : ℝ) : BoxPicture where
  slope k x := (1 - smoothTransition u) * P.slope k x + smoothTransition u * Q.slope k x
  height k x := (1 - smoothTransition u) * P.height k x + smoothTransition u * Q.height k x
  contDiff_slope k := (contDiff_const.mul (P.contDiff_slope k)).add
    (contDiff_const.mul (Q.contDiff_slope k))
  contDiff_height k := (contDiff_const.mul (P.contDiff_height k)).add
    (contDiff_const.mul (Q.contDiff_height k))
  slope_far k x hx := by rw [P.slope_far k x hx, Q.slope_far k x hx]; ring
  height_far k x hx := by rw [P.height_far k x hx, Q.height_far k x hx]; ring
  abs_slope_le k x := by
    have h0 := smoothTransition.nonneg u
    have h1 := sub_nonneg.2 (smoothTransition.le_one u)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
    nlinarith [mul_le_mul_of_nonneg_left (P.abs_slope_le k x) h1,
      mul_le_mul_of_nonneg_left (Q.abs_slope_le k x) h0]
  abs_height_le k x := by
    have h0 := smoothTransition.nonneg u
    have h1 := sub_nonneg.2 (smoothTransition.le_one u)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
    nlinarith [mul_le_mul_of_nonneg_left (P.abs_height_le k x) h1,
      mul_le_mul_of_nonneg_left (Q.abs_height_le k x) h0]
  separated x hx h := by
    refine lt_of_lt_of_eq (hsep _ ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩ x hx h)
      (congrArg abs ?_)
    ring

lemma BoxPicture.ext' {P Q : BoxPicture} (h : P.slope = Q.slope) (h' : P.height = Q.height) :
    P = Q := by
  cases P
  cases Q
  congr

/-- A segment starts at its first picture. -/
lemma BoxPicture.lerp_zero (P Q : BoxPicture) (hsep) : P.lerp Q hsep 0 = P :=
  BoxPicture.ext' (funext₂ fun k x => by simp [lerp]) (funext₂ fun k x => by simp [lerp])

/-- A segment ends at its second picture. -/
lemma BoxPicture.lerp_one (P Q : BoxPicture) (hsep) : P.lerp Q hsep 1 = Q :=
  BoxPicture.ext' (funext₂ fun k x => by simp [lerp]) (funext₂ fun k x => by simp [lerp])

/-- Two straight pictures: lines of slopes `∓ 1` with heights more than a width apart at the
marked point. -/
def straightPicture (Z : Bool → ℝ → ℝ) (hZ : ∀ k, ContDiff ℝ ∞ (Z k))
    (hfar : ∀ k, ∀ x : ℝ, 29 / 10 ≤ x → Z k x = 0) (hle : ∀ k x, |Z k x| ≤ 2)
    (h0 : 1 / 2 < |Z false 0 - Z true 0|) : BoxPicture where
  slope k _ := cond k 1 (-1)
  height := Z
  contDiff_slope _ := contDiff_const
  contDiff_height := hZ
  slope_far _ _ _ := rfl
  height_far := hfar
  abs_slope_le k _ := by cases k <;> norm_num
  abs_height_le := hle
  separated x _ h := by
    rcases h with rfl | h
    · exact h0
    · norm_num at h

/-- The height of an upper end: `1` at the marked point, `0` from `x = 1` on. -/
def endProfile (x : ℝ) : ℝ := smoothTransition (1 - x)

/-- The height of a raised upper end: `1` up to `x = 3 / 2`, `0` from `x = 5 / 2` on. -/
def raisedProfile (x : ℝ) : ℝ := smoothTransition (5 / 2 - x)

lemma contDiff_endProfile : ContDiff ℝ ∞ endProfile :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma contDiff_raisedProfile : ContDiff ℝ ∞ raisedProfile :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma endProfile_zero : endProfile 0 = 1 := by simp [endProfile]

lemma endProfile_eq_zero {x : ℝ} (hx : 1 ≤ x) : endProfile x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma raisedProfile_eq_zero {x : ℝ} (hx : 5 / 2 ≤ x) : raisedProfile x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma raisedProfile_eq_one {x : ℝ} (hx : x ≤ 3 / 2) : raisedProfile x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma abs_smoothTransition_le_two (y : ℝ) : |smoothTransition y| ≤ 2 := by
  rw [abs_of_nonneg (smoothTransition.nonneg y)]
  linarith [smoothTransition.le_one y]

/-- The strands with the upper end on the line of slope `1`. -/
def negPicture : BoxPicture :=
  straightPicture (fun k => cond k endProfile 0)
    (fun k => by cases k <;> [exact contDiff_const; exact contDiff_endProfile])
    (fun k x hx => by cases k <;> [rfl; exact endProfile_eq_zero (by linarith)])
    (fun k x => by cases k <;> [norm_num; exact abs_smoothTransition_le_two _])
    (by simp [endProfile_zero]; norm_num)

/-- The strands with the upper end on the line of slope `-1`. -/
def posPicture : BoxPicture :=
  straightPicture (fun k => cond k 0 endProfile)
    (fun k => by cases k <;> [exact contDiff_endProfile; exact contDiff_const])
    (fun k x hx => by cases k <;> [exact endProfile_eq_zero (by linarith); rfl])
    (fun k x => by cases k <;> [exact abs_smoothTransition_le_two _; norm_num])
    (by simp [endProfile_zero]; norm_num)

/-- `negPicture` with the upper end raised up to `x = 3 / 2`. -/
def raisedPicture : BoxPicture :=
  straightPicture (fun k => cond k raisedProfile 0)
    (fun k => by cases k <;> [exact contDiff_const; exact contDiff_raisedProfile])
    (fun k x hx => by cases k <;> [rfl; exact raisedProfile_eq_zero (by linarith)])
    (fun k x => by cases k <;> [norm_num; exact abs_smoothTransition_le_two _])
    (by simp [raisedProfile_eq_one (show (0 : ℝ) ≤ 3 / 2 by norm_num)]; norm_num)

lemma crossUpperY_far {x : ℝ} (hx : 3 / 2 ≤ x) : crossUpperY x = 1 :=
  _root_.Skein.twistCoord_self_of_le (by linarith)

lemma abs_cond_crossY_le (k : Bool) (x : ℝ) : |cond k crossUpperY crossLowerY x| ≤ 3 / 2 := by
  have h := _root_.Skein.abs_crossUpperY_le_one x
  cases k
  · show |-crossUpperY x| ≤ _
    rw [abs_neg]
    linarith
  · exact h.trans (by norm_num)

lemma contDiff_cond_crossY (k : Bool) : ContDiff ℝ ∞ (cond k crossUpperY crossLowerY) := by
  cases k
  · exact _root_.Skein.contDiff_crossUpperY.neg
  · exact _root_.Skein.contDiff_crossUpperY

lemma cond_crossY_far (k : Bool) {x : ℝ} (hx : 3 / 2 ≤ x) :
    cond k crossUpperY crossLowerY x = cond k (1 : ℝ) (-1) := by
  cases k
  · exact congrArg Neg.neg (crossUpperY_far hx)
  · exact crossUpperY_far hx

lemma eq_of_crossY_eq {x : ℝ}
    (h : cond false crossUpperY crossLowerY x = cond true crossUpperY crossLowerY x) :
    x = 11 / 8 := by
  refine _root_.Skein.crossUpperY_eq_zero_iff.1 ?_
  have h' : -crossUpperY x = crossUpperY x := h
  linarith

/-- The strands passed, the upper one raised. -/
def passedPicture : BoxPicture where
  slope k := cond k crossUpperY crossLowerY
  height k := cond k raisedProfile 0
  contDiff_slope := contDiff_cond_crossY
  contDiff_height k := by cases k <;> [exact contDiff_const; exact contDiff_raisedProfile]
  slope_far k x hx := cond_crossY_far k (by linarith)
  height_far k x hx := by cases k <;> [rfl; exact raisedProfile_eq_zero (by linarith)]
  abs_slope_le := abs_cond_crossY_le
  abs_height_le k x := by cases k <;> [norm_num; exact abs_smoothTransition_le_two _]
  separated x _ h := by
    have : x ≤ 3 / 2 := by
      rcases h with rfl | h
      · norm_num
      · linarith [eq_of_crossY_eq h]
    simp [raisedProfile_eq_one this]
    norm_num

lemma contDiff_crossUpperZ : ContDiff ℝ ∞ crossUpperZ :=
  (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).add
    (_root_.Skein.contDiff_hill.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma contDiff_crossLowerZ : ContDiff ℝ ∞ crossLowerZ :=
  (_root_.Skein.contDiff_hill.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).neg

lemma hill_shift_eq_zero {x : ℝ} (hx : x ≤ 21 / 16 ∨ 23 / 16 ≤ x) :
    _root_.Skein.hill (16 * x - 22) = 0 :=
  smoothTransition.zero_of_nonpos (by rcases hx with h | h <;> nlinarith)

lemma crossZ_zero : crossUpperZ 0 = 1 ∧ crossLowerZ 0 = 0 := by
  simp only [crossUpperZ, crossLowerZ,
    hill_shift_eq_zero (Or.inl (by norm_num : (0 : ℝ) ≤ 21 / 16))]
  simp

lemma crossZ_crossing : crossUpperZ (11 / 8) = 1 ∧ crossLowerZ (11 / 8) = -1 := by
  have h : _root_.Skein.hill 0 = 1 := by simp [_root_.Skein.hill]
  constructor
  · simp only [crossUpperZ]
    norm_num [h]
  · simp only [crossLowerZ]
    norm_num [h]

/-- The crossed strands. -/
def crossPicture : BoxPicture where
  slope k := cond k crossUpperY crossLowerY
  height k := cond k crossUpperZ crossLowerZ
  contDiff_slope := contDiff_cond_crossY
  contDiff_height k := by cases k <;> [exact contDiff_crossLowerZ; exact contDiff_crossUpperZ]
  slope_far k x hx := cond_crossY_far k (by linarith)
  height_far k x hx := by
    have h := hill_shift_eq_zero (x := x) (Or.inr (by linarith))
    cases k
    · simp [crossLowerZ, h]
    · simp [crossUpperZ, h, smoothTransition.zero_of_nonpos (show 1 - x ≤ 0 by linarith)]
  abs_slope_le := abs_cond_crossY_le
  abs_height_le k x := by
    have h0 := smoothTransition.nonneg (1 - x)
    have h1 := smoothTransition.le_one (1 - x)
    have h2 := smoothTransition.nonneg (1 - (16 * x - 22) * (16 * x - 22))
    have h3 := smoothTransition.le_one (1 - (16 * x - 22) * (16 * x - 22))
    cases k <;>
      simp only [cond_true, cond_false, crossUpperZ, crossLowerZ, _root_.Skein.hill, abs_le] <;>
      constructor <;> linarith
  separated x _ h := by
    rcases h with rfl | h
    · simp [crossZ_zero]
      norm_num
    · rw [eq_of_crossY_eq h]
      simp [crossZ_crossing]
      norm_num

/-- Raising the upper end. -/
def raisingPath : ℝ → BoxPicture :=
  negPicture.lerp raisedPicture fun u _ x _ h => by
    rcases h with rfl | h
    · simp [negPicture, raisedPicture, straightPicture, endProfile_zero,
        raisedProfile_eq_one (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
      norm_num [show u - 1 + -u = (-1 : ℝ) by ring]
    · exfalso
      simp [negPicture, raisedPicture, straightPicture] at h
      linarith

/-- The strands pass each other. -/
def passingPath : ℝ → BoxPicture :=
  raisedPicture.lerp passedPicture fun u hu x _ h => by
    have hx : x ≤ 3 / 2 := by
      rcases h with rfl | h
      · norm_num
      · by_contra hx
        simp only [raisedPicture, straightPicture, passedPicture, cond_false, cond_true,
          crossUpperY_far (le_of_not_ge hx), crossLowerY] at h
        rw [show _root_.Skein.twistCoord (16 * x - 22) (16 * x - 22) = 1 from
          crossUpperY_far (le_of_not_ge hx)] at h
        linarith
    simp [raisedPicture, straightPicture, passedPicture, raisedProfile_eq_one hx]
    norm_num [show u - 1 + -u = (-1 : ℝ) by ring]

/-- The crossing gets its hills. -/
def hillPath : ℝ → BoxPicture :=
  passedPicture.lerp crossPicture fun u hu x _ h => by
    rcases h with rfl | h
    · simp [passedPicture, crossPicture, crossZ_zero,
        raisedProfile_eq_one (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
      norm_num [show u - 1 + -u = (-1 : ℝ) by ring]
    · have hx : x = 11 / 8 := by
        refine eq_of_crossY_eq ?_
        simp only [passedPicture, crossPicture] at h
        linarith
      subst hx
      simp [passedPicture, crossPicture, crossZ_crossing,
        raisedProfile_eq_one (show (11 / 8 : ℝ) ≤ 3 / 2 by norm_num)]
      rw [lt_abs]
      right
      linarith [hu.1]

end Canon.MarkedSurface

end
