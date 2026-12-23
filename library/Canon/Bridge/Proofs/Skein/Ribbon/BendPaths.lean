import Canon.Bridge.Proofs.Skein.Ribbon.SliceTarget
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.RibbonGraph.TubePoints
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# The bend of a cup or a cap

In the figure of a slice with a cup or a cap the two strands run from the places of their ends to
a short arc above, respectively below, the middle of the slab. Together they are one curve: a blend
of two graphs over the height, whose height has one extremum.

## Main definitions

* `RibbonSkein.OtherBridge.armY`: the second coordinates of the two arms.
* `RibbonSkein.OtherBridge.bendHeight`, `bendCurve`: the bend.
* `RibbonSkein.OtherBridge.bendSign`: its sign in a given direction of the first arm.

## Main results

* `RibbonSkein.OtherBridge.bendCurve_arm`: the bend follows its arms outside the arc.
* `RibbonSkein.OtherBridge.bendY_one_sub_sub`: the order of the two halves.
-/

noncomputable section

open Set Function RibbonGraphB
open scoped ContDiff

namespace RibbonSkein.OtherBridge

/-- The place of an end of an arc in a square. -/
def armEnd (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 3 / 4

/-- The second coordinate of an arm in the figure of the elementary tangle. -/
def armInner (i : Fin 2) : ℝ → ℝ := wrapPath (rowPos i) (fun _ => armEnd i) (rowPos i)

/-- The second coordinate of an arm in a slice with a cup or a cap after `L` strands. -/
def armY (L : ℕ) (i : Fin 2) : ℝ → ℝ :=
  wrapPath (rowPos (L + i)) (fun u => 1 / 2 + 1 / 4 * armInner i u) (rowPos (L + i))

theorem isFlatPath_armInner (i : Fin 2) : IsFlatPath (armInner i) :=
  (isFlatPath_const _).wrap _ _

theorem isFlatPath_armY (L : ℕ) (i : Fin 2) : IsFlatPath (armY L i) :=
  ((isFlatPath_armInner i).comp_affine _ _).wrap _ _

theorem armInner_mem (i : Fin 2) (t : ℝ) : armInner i t ∈ Ioo (0 : ℝ) 1 := by
  have h : armEnd i ∈ Ioo (0 : ℝ) 1 := by fin_cases i <;> norm_num [armEnd]
  exact ⟨(wrapPath_const 0 t).symm.trans_lt (wrapPath_lt (isFlatPath_const _) (isFlatPath_const _)
      (rowPos_mem _).1 (fun _ _ => h.1) (rowPos_mem _).1 t),
    (wrapPath_lt (isFlatPath_const _) (isFlatPath_const _) (rowPos_mem _).2
      (fun _ _ => h.2) (rowPos_mem _).2 t).trans_eq (wrapPath_const 1 t)⟩

theorem armY_lt (L : ℕ) (t : ℝ) : armY L 0 t < armY L 1 t := by
  have hin : ∀ u, armInner 0 u < armInner 1 u := fun u =>
    wrapPath_lt (isFlatPath_const _) (isFlatPath_const _) (rowPos_strictMono Nat.one_pos)
      (fun _ _ => by norm_num [armEnd]) (rowPos_strictMono Nat.one_pos) u
  exact wrapPath_lt ((isFlatPath_armInner 0).comp_affine _ _)
    ((isFlatPath_armInner 1).comp_affine _ _) (rowPos_strictMono (by simp))
    (fun u _ => by linarith [hin u]) (rowPos_strictMono (by simp)) t

theorem armY_eq_of_le (L : ℕ) (i : Fin 2) {t : ℝ} (ht : t ≤ 1 / 12) :
    armY L i t = rowPos (L + i) := by
  rw [armY, wrapPath_of_le ((isFlatPath_armInner i).comp_affine _ _) (by linarith),
    slidePath_of_le (by linarith)]

theorem armY_eq_of_ge (L : ℕ) (i : Fin 2) {t : ℝ} (ht : 11 / 12 ≤ t) :
    armY L i t = rowPos (L + i) := by
  rw [armY, wrapPath_of_ge ((isFlatPath_armInner i).comp_affine _ _) (by linarith),
    slidePath_of_ge (by linarith)]

theorem armY_eq_of_mem (L : ℕ) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (5 / 8 : ℝ) (11 / 16)) :
    armY L i t = 1 / 2 + armEnd i / 4 := by
  rw [armY, wrapPath_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩, armInner,
    wrapPath_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  ring

theorem wallRight_congr_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) (n m n' : ℕ) :
    wallRight n n' t = wallRight m n' t := by
  rcases le_or_gt t (3 / 4) with h | h
  · rw [wallRight, wallRight, wrapPath_of_mem ⟨ht, h⟩, wrapPath_of_mem ⟨ht, h⟩]
  · rw [wallRight, wallRight, wrapPath_of_ge (isFlatPath_const _) h.le,
      wrapPath_of_ge (isFlatPath_const _) h.le]

theorem wallRight_congr_of_le {t : ℝ} (ht : t ≤ 3 / 4) (n n' m' : ℕ) :
    wallRight n n' t = wallRight n m' t := by
  rcases le_or_gt t (1 / 2) with h | h
  · rw [wallRight, wallRight, wrapPath_of_le (isFlatPath_const _) h,
      wrapPath_of_le (isFlatPath_const _) h]
  · rw [wallRight, wallRight, wrapPath_of_mem ⟨h.le, ht⟩, wrapPath_of_mem ⟨h.le, ht⟩]

/-- The arms lie between the walls. -/
theorem armY_between (L : ℕ) (i : Fin 2) (t : ℝ) :
    0 < armY L i t ∧ wallLeft L t < armY L i t ∧ armY L i t < wallRight (L + 2) (L + 2) t := by
  have hflat := (isFlatPath_armInner i).comp_affine (1 / 2) (1 / 4)
  have hi : L + (i : ℕ) < L + 2 := by omega
  refine ⟨(wrapPath_const 0 t).symm.trans_lt (wrapPath_lt (isFlatPath_const _) hflat
      (rowPos_mem _).1 (fun u _ => by linarith [(armInner_mem i u).1]) (rowPos_mem _).1 t), ?_, ?_⟩
  · exact wrapPath_lt (isFlatPath_const _) hflat (wall_lt_rowPos (Nat.le_add_right L _)).1
      (fun u _ => by linarith [(armInner_mem i u).1]) (wall_lt_rowPos (Nat.le_add_right L _)).1 t
  · exact wrapPath_lt hflat (isFlatPath_const _) (rowPos_lt_wallRight hi)
      (fun u _ => by linarith [(armInner_mem i u).2]) (rowPos_lt_wallRight hi) t

/-- How far the parameters of the bend reach beyond those of its arc. -/
def bendWidth (top : Bool) : ℝ := bif top then 5 else 10

/-- The height of the bend: it runs from one face to `21 / 32` and back. -/
def bendHeight (top : Bool) (s : ℝ) : ℝ :=
  (bif top then 11 / 16 else 5 / 8) - outward top * arcHeight s / 16

/-- The heights of the bend. -/
def bendRange (top : Bool) : Set ℝ := bif top then Icc (21 / 32) 1 else Icc 0 (21 / 32)

/-- The second coordinate of the bend: it changes from the left arm to the right one in the
arc. -/
def bendY (top : Bool) (L : ℕ) (s : ℝ) : ℝ :=
  (1 - smoothStep (1 / 3) (2 / 3) s) * armY L 0 (bendHeight top s) +
    smoothStep (1 / 3) (2 / 3) s * armY L 1 (bendHeight top s)

/-- The bend. -/
def bendCurve (top : Bool) (L : ℕ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, bendY top L s, bendHeight top s)

/-- The parameter of the bend at the distance given by `u` from the end of the arm `i`. -/
def armParam (i : Fin 2) (u : ℝ) : ℝ := if i = 0 then u else 1 - u

/-- Whether the arm `i` points upwards. -/
def armUp (top : Bool) (i : Fin 2) : Bool := if i = 0 then top else !top

/-- The sign of the bend along its parameter when its first arm points upwards if `d`. -/
def bendSign (top d : Bool) : ℝ := -(outward top * outward d)

theorem bendSign_ne_zero (top d : Bool) : bendSign top d ≠ 0 := by
  cases top <;> cases d <;> norm_num [bendSign, outward]

theorem bendSign_mul_arm (top d : Bool) (i : Fin 2) :
    bendSign top d * -outward (armUp top i) = outward (armUp d i) := by
  fin_cases i <;> cases top <;> cases d <;> norm_num [bendSign, armUp, outward]

theorem bendHeight_armParam (top : Bool) (i : Fin 2) (u : ℝ) :
    bendHeight top (armParam i u) = bendHeight top u := by
  simp only [bendHeight, armParam]
  split_ifs <;> simp [arcHeight_one_sub]

theorem bendHeight_half (top : Bool) : bendHeight top (1 / 2) = 21 / 32 := by
  cases top <;> norm_num [bendHeight, outward, arcHeight_half]

theorem contDiff_bendHeight (top : Bool) : ContDiff ℝ ∞ (bendHeight top) :=
  contDiff_const.sub ((contDiff_const.mul contDiff_arcHeight).div_const _)

theorem hasDerivAt_bendHeight (top : Bool) (s : ℝ) :
    HasDerivAt (bendHeight top) (-(outward top * deriv arcHeight s / 16)) s :=
  (((contDiff_arcHeight.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul
    (outward top)).div_const 16).const_sub _

theorem contDiff_bendY (top : Bool) (L : ℕ) : ContDiff ℝ ∞ (bendY top L) :=
  ((contDiff_const.sub (contDiff_smoothStep _ _)).mul
      ((isFlatPath_armY L 0).contDiff.comp (contDiff_bendHeight top))).add
    ((contDiff_smoothStep _ _).mul
      ((isFlatPath_armY L 1).contDiff.comp (contDiff_bendHeight top)))

theorem contDiff_bendCurve (top : Bool) (L : ℕ) : ContDiff ℝ ∞ (bendCurve top L) :=
  contDiff_const.prodMk ((contDiff_bendY top L).prodMk (contDiff_bendHeight top))

theorem hasDerivAt_bendCurve (top : Bool) (L : ℕ) (s : ℝ) :
    HasDerivAt (bendCurve top L)
      (0, deriv (bendY top L) s, -(outward top * deriv arcHeight s / 16)) s :=
  (hasDerivAt_const _ _).prodMk
    ((((contDiff_bendY top L).differentiable (by simp)) s).hasDerivAt.prodMk
      (hasDerivAt_bendHeight top s))

/-- On its parameters the profile of the arc stays between minus the width and one half. -/
theorem arcHeight_mem_of_le {w s : ℝ} (hw : 0 ≤ w) (hs : s ∈ Icc (-w) (1 + w)) :
    arcHeight s ∈ Icc (-w) (1 / 2) := by
  refine ⟨?_, arcHeight_le_half s⟩
  rcases le_or_gt s (1 / 3) with h | h
  · rw [arcHeight_of_le h]; exact hs.1
  rcases le_or_gt (2 / 3) s with h' | h'
  · rw [arcHeight_of_ge h']; linarith [hs.2]
  · linarith [arcHeight_nonneg (s := s) ⟨by linarith, by linarith⟩]

theorem bendWidth_nonneg (top : Bool) : 0 ≤ bendWidth top := by
  cases top <;> norm_num [bendWidth]

theorem bendHeight_mem (top : Bool) {s : ℝ}
    (hs : s ∈ Icc (-bendWidth top) (1 + bendWidth top)) : bendHeight top s ∈ bendRange top := by
  have h := arcHeight_mem_of_le (bendWidth_nonneg top) hs
  cases top <;>
    simp only [bendRange, bendHeight, bendWidth, outward, cond_true, cond_false, mem_Icc,
      Bool.false_eq_true, if_true, if_false] at h ⊢ <;>
    constructor <;> linarith [h.1, h.2]

/-- Each half of the bend has every height once. -/
theorem bijOn_bendHeight (top : Bool) :
    BijOn (bendHeight top) (Icc (-bendWidth top) (1 / 2)) (bendRange top) := by
  have hw := bendWidth_nonneg top
  refine ⟨fun s hs => bendHeight_mem top ⟨hs.1, by linarith [hs.2]⟩, fun s hs t ht e => ?_, ?_⟩
  · have e' : arcHeight s = arcHeight t := by
      cases top <;> simp [bendHeight, outward] at e <;> linarith
    rcases eq_or_eq_one_sub_of_arcHeight_eq e' with h | h
    · exact h.symm
    · linarith [hs.2, ht.2]
  · have hc := (contDiff_bendHeight top).continuous.continuousOn
      (s := Icc (-bendWidth top) (1 / 2))
    have h2 := bendHeight_half top
    have h1 : bendHeight top (-bendWidth top) = bif top then 1 else 0 := by
      rw [bendHeight, arcHeight_of_le (by linarith)]
      cases top <;> norm_num [bendWidth, outward]
    cases top
    · have := intermediate_value_Icc (by norm_num [bendWidth]) hc
      rw [h1, h2] at this
      exact this
    · have := intermediate_value_Icc' (by norm_num [bendWidth]) hc
      rw [h1, h2] at this
      exact this

/-- The parameters of both halves are parameters of the bend. -/
theorem armParam_mem {top : Bool} (i : Fin 2) {u : ℝ}
    (hu : u ∈ Icc (-bendWidth top) (1 / 2)) :
    armParam i u ∈ Icc (-bendWidth top) (1 + bendWidth top) := by
  have := bendWidth_nonneg top
  unfold armParam
  split_ifs <;> constructor <;> linarith [hu.1, hu.2]

theorem exists_armParam {top : Bool} {s : ℝ}
    (hs : s ∈ Icc (-bendWidth top) (1 + bendWidth top)) :
    ∃ i u, u ∈ Icc (-bendWidth top) (1 / 2) ∧ armParam i u = s := by
  rcases le_total s (1 / 2) with h | h
  · exact ⟨0, s, ⟨hs.1, h⟩, rfl⟩
  · refine ⟨1, 1 - s, ⟨by linarith [hs.2], by linarith⟩, ?_⟩
    show 1 - (1 - s) = s
    ring

theorem bendY_one_sub_sub (top : Bool) (L : ℕ) (s : ℝ) :
    bendY top L (1 - s) - bendY top L s = (1 - 2 * smoothStep (1 / 3) (2 / 3) s) *
      (armY L 1 (bendHeight top s) - armY L 0 (bendHeight top s)) := by
  have h : bendHeight top (1 - s) = bendHeight top s := bendHeight_armParam top 1 s
  simp only [bendY, h, smoothStep_third_one_sub]
  ring

/-- The bend meets itself nowhere. -/
theorem bendCurve_injective (top : Bool) (L : ℕ) : Injective (bendCurve top L) := by
  intro s t e
  have eh : arcHeight s = arcHeight t := by
    have := congrArg (fun w => w.2.2) e
    cases top <;> simp [bendCurve, bendHeight, outward] at this <;> linarith
  rcases eq_or_eq_one_sub_of_arcHeight_eq eh with h | rfl
  · exact h.symm
  have ey : bendY top L s = bendY top L (1 - s) := congrArg (fun w => w.2.1) e
  have := bendY_one_sub_sub top L s
  rw [← ey, sub_self] at this
  have hne := (sub_pos.2 (armY_lt L (bendHeight top s))).ne'
  rcases lt_trichotomy s (1 / 2) with h | h | h
  · exact absurd this.symm (mul_ne_zero (by linarith [smoothStep_third_lt_half h]) hne)
  · linarith
  · exact absurd this.symm (mul_ne_zero (by linarith [half_lt_smoothStep_third h]) hne)

/-- The bend lies between the arms. -/
theorem bendY_mem (top : Bool) (L : ℕ) (s : ℝ) :
    bendY top L s ∈ Icc (armY L 0 (bendHeight top s)) (armY L 1 (bendHeight top s)) := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) s
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) s
  have h := (armY_lt L (bendHeight top s)).le
  simp only [bendY, mem_Icc]
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h1)
      (sub_nonneg.2 h)]

/-- The bend never stands still in the plane. -/
theorem deriv_bendCurve_ne_zero (top : Bool) (L : ℕ) (s : ℝ) :
    (deriv (bendCurve top L) s).2.1 ≠ 0 ∨ (deriv (bendCurve top L) s).2.2 ≠ 0 := by
  rw [(hasDerivAt_bendCurve top L s).deriv]
  have ho : outward top ≠ 0 := by cases top <;> simp [outward]
  rcases lt_trichotomy s (1 / 2) with h | rfl | h
  · exact Or.inr (by simp [ho, (deriv_arcHeight_pos h).ne'])
  · left
    have hh := hasDerivAt_bendHeight top (1 / 2)
    rw [deriv_arcHeight_half, mul_zero, zero_div, neg_zero] at hh
    have hA : ∀ i, HasDerivAt (fun s => armY L i (bendHeight top s)) 0 (1 / 2) := fun i => by
      exact ((((isFlatPath_armY L i).contDiff.differentiable (by simp))
        (bendHeight top (1 / 2))).hasDerivAt.comp (1 / 2) hh).congr_deriv (mul_zero _)
    have hS := ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp) (1 / 2)).hasDerivAt
    have hY := (((hS.const_sub 1).mul (hA 0)).add (hS.mul (hA 1)))
    rw [show deriv (bendY top L) (1 / 2) = _ from hY.deriv]
    have hpos := deriv_smoothStep_pos (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hlt := armY_lt L (bendHeight top (1 / 2))
    simp only [mul_zero, add_zero]
    nlinarith [mul_pos hpos (sub_pos.2 hlt)]
  · exact Or.inr (by simp [ho, (deriv_arcHeight_neg h).ne])

/-- **The bend follows its arms.** -/
theorem bendCurve_arm (top : Bool) (L : ℕ) (i : Fin 2) {u : ℝ} (hu : u ≤ 0) :
    bendCurve top L (armParam i u) = graphCurve (fun _ => 1 / 2) (armY L i) (bendHeight top u) ∧
      deriv (bendCurve top L) (armParam i u) = (-(outward (armUp top i)) / 16) •
        deriv (graphCurve (fun _ => 1 / 2) (armY L i)) (bendHeight top u) := by
  set η := graphCurve (fun _ => (1 : ℝ) / 2) (armY L i)
  have hη : Differentiable ℝ η :=
    (contDiff_graphCurve contDiff_const (isFlatPath_armY L i).contDiff).differentiable (by simp)
  have hγ : Differentiable ℝ (bendCurve top L) :=
    (contDiff_bendCurve top L).differentiable (by simp)
  have hcomp : Differentiable ℝ (η ∘ bendHeight top) :=
    hη.comp ((contDiff_bendHeight top).differentiable (by simp))
  fin_cases i
  · have he : EqOn (bendCurve top L) (η ∘ bendHeight top) (Iic (1 / 3)) := fun s hs => by
      simp only [η, bendCurve, graphCurve, bendY, comp_apply,
        smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) hs]
      simp
    refine ⟨he (show u ≤ 1 / 3 by linarith), ?_⟩
    show deriv (bendCurve top L) u = _
    rw [deriv_eq_of_eqOn_Iic he (by linarith) (hγ u) (hcomp u),
      ((hη _).hasDerivAt.scomp u (hasDerivAt_bendHeight top u)).deriv,
      deriv_arcHeight_of_lt (by linarith)]
    simp [armUp, neg_div]
  · have he : EqOn (bendCurve top L) (η ∘ bendHeight top) (Ici (2 / 3)) := fun s hs => by
      simp only [η, bendCurve, graphCurve, bendY, comp_apply,
        smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) hs]
      simp
    have hh : bendHeight top (1 - u) = bendHeight top u := bendHeight_armParam top 1 u
    refine ⟨(he (show 2 / 3 ≤ 1 - u by linarith)).trans (congrArg η hh), ?_⟩
    show deriv (bendCurve top L) (1 - u) = _
    rw [deriv_eq_of_eqOn_Ici he (by linarith) (hγ _) (hcomp _),
      ((hη _).hasDerivAt.scomp (1 - u) (hasDerivAt_bendHeight top (1 - u))).deriv,
      deriv_arcHeight_of_gt (by linarith), hh]
    cases top <;> simp [armUp, outward, neg_div]

/-- Left of zero the height is affine. -/
theorem bendHeight_of_le (top : Bool) {u : ℝ} (hu : u ≤ 0) :
    bendHeight top u = (bif top then 11 / 16 else 5 / 8) - outward top * u / 16 := by
  rw [bendHeight, arcHeight_of_le (by linarith)]

/-- The heights of an arm. -/
theorem image_bendHeight_arm (top : Bool) :
    bendHeight top '' Icc (-bendWidth top) 0 =
      bif top then Icc (11 / 16) 1 else Icc 0 (5 / 8) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [bendHeight_of_le top hu.2]
    cases top <;> simp [bendWidth, outward] at hu ⊢ <;> constructor <;> linarith [hu.1, hu.2]
  · intro ht
    cases top
    · refine ⟨16 * t - 10, ?_, ?_⟩
      · simp [bendWidth] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
      · rw [bendHeight_of_le _ (by simp at ht; linarith [ht.2])]
        simp [outward]
        ring
    · refine ⟨11 - 16 * t, ?_, ?_⟩
      · simp [bendWidth] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
      · rw [bendHeight_of_le _ (by simp at ht; linarith [ht.1])]
        simp [outward]
        ring

/-- A height near the faces belongs to an arm. -/
theorem exists_arm_of_band {top : Bool} {s : ℝ}
    (hs : s ∈ Icc (-bendWidth top) (1 + bendWidth top))
    (h : bendHeight top s ≤ 1 / 12 ∨ 11 / 12 ≤ bendHeight top s) :
    ∃ i u, u ∈ Icc (-bendWidth top) 0 ∧ armParam i u = s := by
  obtain ⟨i, u, hu, rfl⟩ := exists_armParam hs
  refine ⟨i, u, ⟨hu.1, ?_⟩, rfl⟩
  by_contra hu0
  have h0 := arcHeight_nonneg (s := u) ⟨(not_le.1 hu0).le, by linarith [hu.2]⟩
  have h1 := arcHeight_le_half u
  rw [bendHeight_armParam] at h
  cases top <;> simp [bendHeight, outward] at h <;> rcases h with h | h <;> linarith

end RibbonSkein.OtherBridge
