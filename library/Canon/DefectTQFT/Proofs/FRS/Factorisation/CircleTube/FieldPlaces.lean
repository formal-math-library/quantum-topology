/-
The levels and places of the picture of a sheet that is cut, in its column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pulled
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyPlaces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Placement
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough

/-!
# Clocks for the picture of a sheet that is cut

The pull with a valley draws the windows of the two caps upright, raised by the rise at the
poles, and the lines of the fields from the floor of the column or from the valley up to them.
A clock sends the heights of the column of two fields to these levels.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.windowLevel`: the levels in a window.
* `DefectTQFT.FRS.Horseshoe.windowSide`: the place in the column of a place in a window.
* `DefectTQFT.FRS.Horseshoe.IsFieldClock`: the clocks.

## Main results

* `DefectTQFT.FRS.Horseshoe.exists_fieldClock`: there are clocks.
-/

open Set Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- The level of the height `h` in a window of the scale `c`. -/
def windowLevel (ε c h : ℝ) : ℝ :=
  columnLevel ε (c * h + valleyTop ε)

/-- The place in the column of the first coordinate `x` in the window at the pole under the half
`b` of the column. -/
def windowSide (c : ℝ) (b : Bool) (x : ℝ) : ℝ :=
  (columnUndo 1 (0, capAngle b + c * x, 0)).2.1

/-- The curve in the column of a ribbon of a window with the first coordinates `X`. -/
def windowCurve (c : ℝ) (Ψ : Bool → ℝ → ℝ) (X : CapRibbon → ℝ → ℝ) (r : FieldsRibbon) (s : ℝ) :
    ℝ × ℝ × ℝ :=
  (1 / 2, windowSide c r.1 (X r.2 s),
    Ψ (FieldsColumn.clock r.2) (FieldsColumn.height r s))

/-- The height of the loop of a window at its slots towards the highest points. -/
def edgeBottom : ℝ :=
  137 / 25

/-- The clocks: they send the levels of the column of two fields to those of the picture, the
windows of the scale `c`, the coupon across the glued disc of half length `s`. -/
structure IsFieldClock (ε c s : ℝ) (Ψ : Bool → ℝ → ℝ) : Prop where
  smooth : ∀ b, ContDiff ℝ ∞ (Ψ b)
  rising : ∀ b y, 0 < deriv (Ψ b) y
  agree : ∀ y ≤ (21 / 4 : ℝ), Ψ true y = Ψ false y
  floor : Ψ false (-11) = 0
  roof : Ψ false 7 = 1
  vertical : Ψ false (-8) = columnLevel ε (-(ε / 8))
  handle : Ψ false (-7) = columnLevel ε (ε / 4 - π * s / 2) ∧
    Ψ false (-6) = columnLevel ε (ε / 4 + π * s / 2)
  bend : Ψ false (1 / 4) = columnLevel ε (valleyShift ε (7 / 20))
  pair : Ψ false (1 / 2) = windowLevel ε c (1 / 2) ∧ Ψ false (3 / 2) = windowLevel ε c (773 / 625)
  field : Ψ false 3 = windowLevel ε c 3 ∧ Ψ false 4 = windowLevel ε c 4
  fan : Ψ false (19 / 4) = windowLevel ε c (5 - 48 / 625) ∧
    Ψ false (21 / 4) = windowLevel ε c (5 + 48 / 625)
  leftEdge : Ψ false (27 / 5) = windowLevel ε c edgeBottom ∧
    Ψ false (28 / 5) = windowLevel ε c (edgeBottom + 1 / 25)
  rightEdge : Ψ true (29 / 5) = windowLevel ε c edgeBottom ∧
    Ψ true 6 = windowLevel ε c (edgeBottom + 1 / 25)

variable {ε c s : ℝ}

theorem strictMono_columnLevel (hε : 0 < ε) : StrictMono (columnLevel ε) := fun x y h =>
  add_lt_add_left (div_lt_div_of_pos_right h (by positivity)) _

theorem windowLevel_lt (hε : 0 < ε) (hc : 0 < c) {h h' : ℝ} (hh : h < h') :
    windowLevel ε c h < windowLevel ε c h' :=
  strictMono_columnLevel hε (by nlinarith)

/-- The rise at `7 / 20` from a pole is between that at the middle and that at the poles. -/
theorem valleyShift_bend (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    3 / 4 * ε < valleyShift ε (7 / 20) ∧ valleyShift ε (7 / 20) ≤ valleyTop ε ∧
      valleyTop ε ≤ 9 / 4 * ε := by
  have hv : ∀ v : ℝ, ε / 480 ≤ v → flatAbs (ε / 960) v = v := fun v hv => by
    have hb : 0 < ε / 960 := by positivity
    rw [flatAbs, smoothTransition.one_of_one_le (by
        rw [le_sub_iff_add_le, le_div_iff₀ hb]; linarith),
      smoothTransition.zero_of_nonpos (x := -v / (ε / 960) - 1)
        (by linarith [div_nonpos_of_nonpos_of_nonneg (show -v ≤ 0 by linarith) hb.le]),
      sub_zero, mul_one]
  have h1 : 9 / 10 ≤ cos (7 / 20 : ℝ) := by
    have := one_sub_sq_div_two_le_cos (x := (7 / 20 : ℝ))
    linarith
  have e1 := hv (cos (7 / 20)) (by linarith)
  have e0 := hv 1 (by linarith)
  have hden : 0 < ε / 4 + cos (7 / 20 : ℝ) := by linarith
  refine ⟨?_, ?_, (le_abs_self _).trans (abs_valleyShift_le hε 0)⟩
  · rw [valleyShift, e1]
    have : 1 / 4 < cos (7 / 20) / (ε / 4 + cos (7 / 20)) := by
      rw [lt_div_iff₀ hden]
      linarith
    nlinarith
  · rw [valleyTop, valleyShift, valleyShift, e1, cos_zero, e0]
    have : cos (7 / 20) / (ε / 4 + cos (7 / 20)) ≤ 1 / (ε / 4 + 1) := by
      rw [div_le_div_iff₀ hden (by linarith)]
      nlinarith [cos_le_one (7 / 20 : ℝ)]
    nlinarith

/-- **There are clocks.** -/
theorem exists_fieldClock (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hc : 0 < c) (hcε : c ≤ ε)
    (hs : 0 < s) (hsε : s ≤ ε / 4000) : ∃ Ψ, IsFieldClock ε c s Ψ := by
  obtain ⟨b0, b1, b2⟩ := valleyShift_bend hε hε1
  have hπ := pi_pos
  have hπs : π * s / 2 ≤ ε / 1000 := by nlinarith [pi_lt_d2]
  have hπs0 : 0 < π * s / 2 := by positivity
  have mL : ∀ {x y : ℝ}, x < y → columnLevel ε x < columnLevel ε y :=
    fun h => strictMono_columnLevel hε h
  have mW : ∀ {x y : ℝ}, x < y → windowLevel ε c x < windowLevel ε c y :=
    fun h => windowLevel_lt hε hc h
  set t : Fin 14 → ℝ :=
    ![-11, -8, -7, -6, 1 / 4, 1 / 2, 3 / 2, 3, 4, 19 / 4, 21 / 4, 27 / 5, 28 / 5, 7] with ht
  set p : Fin 14 → ℝ := ![columnLevel ε (-(25 * ε)), columnLevel ε (-(ε / 8)),
    columnLevel ε (ε / 4 - π * s / 2), columnLevel ε (ε / 4 + π * s / 2),
    columnLevel ε (valleyShift ε (7 / 20)), windowLevel ε c (1 / 2), windowLevel ε c (773 / 625),
    windowLevel ε c 3, windowLevel ε c 4, windowLevel ε c (5 - 48 / 625),
    windowLevel ε c (5 + 48 / 625), windowLevel ε c edgeBottom,
    windowLevel ε c (edgeBottom + 1 / 25), columnLevel ε (25 * ε)] with hp
  have hmt : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [ht] <;> norm_num
  have hmp : StrictMono p := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [hp] <;> first
      | exact mL (by linarith)
      | exact mW (by norm_num [edgeBottom])
      | (simp only [windowLevel, edgeBottom]; exact mL (by nlinarith))
  obtain ⟨f, hf, hf', hfp⟩ := Canon.exists_increasing_through 13 t p hmt hmp
  obtain ⟨g, hg, hg', hgp⟩ := Canon.exists_increasing_through 1 (![29 / 5, 6] : Fin 2 → ℝ)
    ![windowLevel ε c edgeBottom, windowLevel ε c (edgeBottom + 1 / 25)]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exact mW (by norm_num [edgeBottom]))
  obtain ⟨h, hh, hh', hha, hhb⟩ := exists_smooth_increasing_glue hf hg hf' hg'
    (show (21 / 4 : ℝ) < 29 / 5 by norm_num) (by
      rw [show f (21 / 4) = _ from hfp 10, show g (29 / 5) = _ from hgp 0]
      exact mW (by norm_num [edgeBottom]))
  refine ⟨fun b => cond b h f, ⟨fun b => ?_, fun b => ?_, fun y hy => hha y hy, ?_, ?_, hfp 1,
    ⟨hfp 2, hfp 3⟩, hfp 4, ⟨hfp 5, hfp 6⟩, ⟨hfp 7, hfp 8⟩, ⟨hfp 9, hfp 10⟩, ⟨hfp 11, hfp 12⟩,
    (hhb _ le_rfl).trans (hgp 0), (hhb 6 (by norm_num)).trans (hgp 1)⟩⟩
  · cases b
    exacts [hf, hh]
  · cases b
    exacts [hf', hh']
  · refine (hfp 0).trans ?_
    simp [hp, columnLevel]
    field_simp
    norm_num
  · refine (hfp 13).trans ?_
    simp [hp, columnLevel]
    field_simp
    norm_num

end DefectTQFT.FRS.Horseshoe

end
