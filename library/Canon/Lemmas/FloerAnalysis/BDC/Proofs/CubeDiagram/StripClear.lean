/-
Plane sets of a strip over which a sheet meets no circle.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripModelEnds
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripCircles

/-!
# Where a sheet is clear in a strip

A point of a strip is clear on a sheet if it lies on no upper arc, on no lower arc but the short
one before the crossing, and on no loop lifted to that sheet.  The segments below join the
neighbourhoods of the crossing, of the levels and of the endless part of the strip.

## Main definitions

* `FloerAnalysis.BDC.StripModel.IsClear`: clear points of a sheet.

## Main results

* `FloerAnalysis.BDC.StripModel.isClear_hub`: near the end of the short arc both sheets are clear.
* `FloerAnalysis.BDC.StripModel.isClear_diagonal`: the sheet of the descent along the strip.
-/

open Set Metric

noncomputable section

namespace FloerAnalysis.BDC.StripModel

open StripLayout (parity upperSheet gapSheet)

variable {e : ℤˣ} {n : ℕ} {i : Fin 2} {z : ℂ}

/-- A point of the strip over which the sheet `i` is off all arcs and circles. -/
structure IsClear (e : ℤˣ) (n : ℕ) (i : Fin 2) (z : ℂ) : Prop where
  mem : z ∈ strip e n
  notMem_upperSet : z ∉ upperSet e n
  notMem_lowerArc : ∀ r : LowerRole n, r ≠ .gap → z ∉ lowerArc e r
  gap_ne : z ∈ gapRim → gapSheet e n z ≠ i
  rim_ne : ∀ r : UpperRole n, r ≠ .south → z ∈ upperRim e r → upperSheet r ≠ i

theorem parity_ne_iff {a b : ℕ} : parity a ≠ parity b ↔ a % 2 ≠ b % 2 := by
  simp [parity, Fin.ext_iff]

theorem parity_succ_ne (a : ℕ) : parity (a + 1) ≠ parity a := parity_ne_iff.2 (by omega)

/-! ### Points off the axes and levels -/

theorem false_of_mem_midRim {j : Fin n} (h : z ∈ upperRim e (.mid j : UpperRole n))
    (hz : |z.re| + |z.im| < 5) : False := by
  obtain ⟨-, hk⟩ := mem_upperRim.1 h
  obtain ⟨a1, a2⟩ := abs_le.1 (le_refl |z.re|)
  obtain ⟨b1, b2⟩ := abs_le.1 (le_refl |z.im|)
  have := (boxWidth_mem_Ico j.2).1
  have := le_level (j : ℕ)
  have := (j : ℕ).cast_nonneg (α := ℝ)
  simp only [discMap, discSides, stripMap_re, stripMap_im] at hk
  rcases across_along_cases e z with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hk <;>
    rcases hk with h | h | h | h <;> linarith

/-- Off the levels and the vertical axis, and meeting the other axis only inside the short lower
arc, a point is on no arc but that one. -/
theorem notMem_arcs (hlev : ∀ j : Fin n, along e z ≠ level j) (h0 : z.re ≠ 0)
    (h0' : z.im = 0 → z.re ∈ Ioo (-1) (-(1 / 2))) :
    z ∉ upperSet e n ∧ ∀ r : LowerRole n, r ≠ .gap → z ∉ lowerArc e r := by
  refine ⟨fun hz => ?_, fun r hr hz => ?_⟩
  · rcases mem_upperSet.1 hz with ⟨r, hz⟩ | ⟨r, hz⟩
    · cases r with
      | mid j => exact hlev j (mem_upperArc_mid.1 hz).1
      | south => exact h0 (mem_upperArc_south.1 hz).1
      | north => exact h0 (mem_upperArc_north.1 hz).1
      | west => linarith [(h0' (mem_upperArc_west.1 hz).1).1, (mem_upperArc_west.1 hz).2.2]
      | east => linarith [(h0' (mem_upperArc_east.1 hz).1).2, (mem_upperArc_east.1 hz).2.1]
    · cases r with
      | hit j side => exact hlev j (mem_stem_hit.1 hz).1
      | leg k =>
        have h := mem_stem_leg.1 hz
        fin_cases k <;> simp at h <;>
          first | exact h0 h.1 | linarith [(h0' h.1).1, (h0' h.1).2, h.2.1, h.2.2]
  · cases r with
    | gap => exact hr rfl
    | cross => exact h0 (mem_lowerArc_cross.1 hz).1
    | hit j side => exact hlev j (mem_lowerArc_hit.1 hz).1
    | leg k =>
      have h := mem_lowerArc_leg.1 hz
      fin_cases k <;> simp at h <;>
        first | exact h0 h.1 | linarith [(h0' h.1).1, (h0' h.1).2, h.2.1, h.2.2]

theorem along_ne_level (hr : |z.re| ≤ 2) (hi : |z.im| ≤ 2) (j : ℕ) : along e z ≠ level j :=
  fun h => by
  obtain ⟨a1, a2⟩ := abs_le.1 hr
  obtain ⟨b1, b2⟩ := abs_le.1 hi
  have := le_level j
  rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h <;> linarith

/-- Close to the crossing and off the axes only the loop of the gap and the two discs about the
stubs after it can be in the way. -/
theorem isClear_near (hr : |z.re| ≤ 2) (hi : |z.im| ≤ 2) (h0 : z.re ≠ 0) (h0' : z.im ≠ 0)
    (hg : z ∈ gapRim → gapSheet e n z ≠ i)
    (hE : z ∈ upperRim e (.east : UpperRole n) → parity n ≠ i)
    (hN : z ∈ upperRim e (.north : UpperRole n) → parity (n + 1) ≠ i) : IsClear e n i z := by
  obtain ⟨a1, a2⟩ := abs_le.1 hr
  obtain ⟨b1, b2⟩ := abs_le.1 hi
  obtain ⟨hup, hlow⟩ := notMem_arcs (e := e) (n := n) (z := z)
    (fun j => along_ne_level hr hi j) h0 fun h => absurd h h0'
  refine ⟨mem_strip_of_small (by linarith), hup, hlow, hg, fun r hs hz => ?_⟩
  · cases r with
    | south => exact absurd rfl hs
    | east => exact hE hz
    | north => exact hN hz
    | west =>
      obtain ⟨-, h⟩ := mem_upperRim.1 hz
      simp only [discMap, discSides, Homeomorph.refl_apply, id_eq] at h
      rcases h with h | h | h | h <;> linarith
    | mid j => exact (false_of_mem_midRim hz (by linarith)).elim

theorem notMem_gapRim (h1 : z.re ∈ Ioo (-(6 / 5)) (83 / 10))
    (h2 : z.im ∈ Ioo (-(6 / 5)) (7 / 10)) : z ∉ gapRim := fun h => h.2 ⟨h1, h2⟩

theorem notMem_eastRim_of_lt (h : z.re < -(7 / 10) ∨ z.im < -(2 / 5) ∨ 7 / 20 < z.im) :
    z ∉ upperRim e (.east : UpperRole n) := fun hz => by
  obtain ⟨⟨h1, -⟩, h3, h4⟩ := mem_upperDisc_east.1 hz.1
  rcases h with h | h | h <;> linarith

theorem notMem_eastRim_of_mem (h1 : z.re ∈ Ioo (-(7 / 10)) (11 / 5))
    (h2 : z.im ∈ Ioo (-(2 / 5)) (7 / 20)) : z ∉ upperRim e (.east : UpperRole n) :=
  fun hz => hz.2 (mem_upperInside_east.2 ⟨h1, h2⟩)

theorem notMem_northRim_of_lt (h : z.re < bendLeft z.im ∨ z.im < -(9 / 20)) :
    z ∉ upperRim e (.north : UpperRole n) := fun hz => by
  obtain ⟨⟨h1, -⟩, h3, -⟩ := mem_upperDisc_north.1 hz.1
  rcases h with h | h <;> linarith

theorem notMem_northRim_of_mem (h1 : z.re ∈ Ioo (bendLeft z.im) (bendRight z.im))
    (h2 : z.im ∈ Ioo (-(9 / 20)) (11 / 5)) : z ∉ upperRim e (.north : UpperRole n) :=
  fun hz => hz.2 (mem_upperInside_north.2 ⟨h1, h2⟩)

/-! ### Segments about the crossing -/

/-- The segment through the short lower arc is clear on both sheets. -/
theorem isClear_hub (hz : z ∈ rectangle (-(97 / 100), -(97 / 100), -1, 13 / 20)) :
    IsClear e n i z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  have hre : z.re = -(97 / 100) := le_antisymm h2 h1
  have hgap : z ∉ gapRim := notMem_gapRim ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hE : z ∉ upperRim e (.east : UpperRole n) := notMem_eastRim_of_lt (Or.inl (by linarith))
  have hN : z ∉ upperRim e (.north : UpperRole n) :=
    notMem_northRim_of_lt (Or.inl (by linarith [(bend_le (y := z.im)).1]))
  rcases eq_or_ne z.im 0 with h0 | h0
  · obtain ⟨hup, hlow⟩ := notMem_arcs (e := e) (n := n) (z := z)
      (fun j => along_ne_level (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [h0]; norm_num) j)
      (by linarith) fun _ => ⟨by linarith, by linarith⟩
    refine ⟨mem_strip_of_small ?_, hup, hlow, fun h => absurd h hgap, fun r hs hzr => ?_⟩
    · rw [hre, h0]
      norm_num
    · cases r with
      | south => exact absurd rfl hs
      | east => exact absurd hzr hE
      | north => exact absurd hzr hN
      | west =>
        obtain ⟨-, h⟩ := mem_upperRim.1 hzr
        simp only [discMap, discSides, Homeomorph.refl_apply, id_eq] at h
        rcases h with h | h | h | h <;> linarith
      | mid j =>
        exact (false_of_mem_midRim hzr (by rw [hre, h0]; norm_num)).elim
  · exact isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      (by linarith) h0 (fun h => absurd h hgap) (fun h => absurd h hE) fun h => absurd h hN

/-- Beside the stub before the gap, just off it, both sheets are clear. -/
theorem isClear_westSide {y : ℝ} (hy : y ≠ 0) (hy' : |y| ≤ 1 / 20)
    (hz : z ∈ rectangle (-(11 / 10), -(97 / 100), y, y)) : IsClear e n i z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  obtain rfl : z.im = y := le_antisymm h4 h3
  obtain ⟨b1, b2⟩ := abs_le.1 hy'
  refine isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (by linarith) hy (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)) (fun h => absurd h (notMem_eastRim_of_lt (Or.inl (by linarith))))
    fun h => absurd h (notMem_northRim_of_lt (Or.inl ?_))
  linarith [(bend_le (y := z.im)).1]

/-- Below the disc of the stub after the crossing, left of it, both sheets are clear. -/
theorem isClear_low {y : ℝ} (hy : -1 ≤ y) (hy' : y ≤ -(1 / 2))
    (hz : z ∈ rectangle (-(97 / 100), -(1 / 20), y, y)) : IsClear e n i z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  exact isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (by linarith) (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩))
    (fun h => absurd h (notMem_eastRim_of_lt (Or.inr (Or.inl (by linarith)))))
    fun h => absurd h (notMem_northRim_of_lt (Or.inr (by linarith)))

/-- Left of the crossing, outside the disc of the stub after the gap, the sheet of that stub is
clear across the disc of the stub after the crossing. -/
theorem isClear_left {y : ℝ} (hy : y = -(17 / 40) ∨ y = 3 / 8 ∨ y = 3 / 5)
    (hz : z ∈ rectangle (-(97 / 100), -(1 / 20), y, y)) : IsClear e n (parity n) z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  obtain rfl : z.im = y := le_antisymm h4 h3
  refine isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) ?_ (by linarith) ?_
    (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩ ?_))
    (fun h => absurd h (notMem_eastRim_of_lt (Or.inr ?_))) fun _ => parity_succ_ne n
  all_goals rcases hy with h | h | h <;> rw [h]
  all_goals norm_num

/-- In the notch of the disc of the stub after the crossing both sheets are clear. -/
theorem isClear_notch (hz : z ∈ rectangle (-(97 / 100), -(1 / 100), 43 / 100, 43 / 100)) :
    IsClear e n i z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  refine isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (by linarith) (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩))
    (fun h => absurd h (notMem_eastRim_of_lt (Or.inr (Or.inr (by linarith)))))
    fun h => absurd h (notMem_northRim_of_lt (Or.inl ?_))
  rw [(bend_of_mem_Icc (by linarith : 21 / 50 ≤ z.im) (by linarith)).1]
  linarith

/-- Under the stub after the gap, inside its disc. -/
theorem isClear_eastLow (hz : z ∈ rectangle (1 / 20, 1 / 2, -(1 / 5), -(1 / 5))) :
    IsClear e n i z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  obtain ⟨hl, hr⟩ := bend_of_le (y := z.im) (by linarith)
  exact isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (by linarith) (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩))
    (fun h => absurd h (notMem_eastRim_of_mem ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩))
    fun h => absurd h (notMem_northRim_of_mem ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)

/-- Above the stub after the gap, inside its disc. -/
theorem isClear_eastHigh (hz : z ∈ rectangle (1 / 10, 1 / 2, 1 / 5, 1 / 5)) :
    IsClear e n i z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  obtain ⟨hl, hr⟩ := bend_of_le (y := z.im) (by linarith)
  exact isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (by linarith) (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩))
    (fun h => absurd h (notMem_eastRim_of_mem ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩))
    fun h => absurd h (notMem_northRim_of_mem ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)

theorem bend_column (y : ℝ) : bendLeft y ≤ 1 / 20 ∧ 3 / 20 ≤ bendRight y := by
  have h := ramp_mem_Icc ((y - 2 / 5) * 50)
  have h' := ramp_mem_Icc ((y - 11 / 25) * 25)
  simp only [bendLeft, bendRight]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

/-- The column right of the stub after the crossing, on the sheet which leaves the disc of the
stub after the gap. -/
theorem isClear_column (hz : z ∈ rectangle (1 / 10, 1 / 10, 1 / 5, 3 / 5)) :
    IsClear e n (parity (n + 1)) z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  exact isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (by linarith) (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩))
    (fun _ => (parity_succ_ne n).symm)
    fun h => absurd h (notMem_northRim_of_mem
      ⟨by linarith [(bend_column z.im).1], by linarith [(bend_column z.im).2]⟩
      ⟨by linarith, by linarith⟩)

/-- Across the column at the height of the bend. -/
theorem isClear_bend (hz : z ∈ rectangle (1 / 100, 1 / 10, 41 / 100, 41 / 100)) :
    IsClear e n (parity (n + 1)) z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  obtain ⟨hl, hr⟩ := bend_of_mid (by linarith : 2 / 5 ≤ z.im) (by linarith)
  exact isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (by linarith) (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩))
    (fun h => absurd h (notMem_eastRim_of_lt (Or.inr (Or.inr (by linarith)))))
    fun h => absurd h (notMem_northRim_of_mem ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)

/-- Beside the stub after the crossing at the height three fifths. -/
theorem isClear_northSide (hz : z ∈ rectangle (1 / 20, 1 / 10, 3 / 5, 3 / 5)) :
    IsClear e n i z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  obtain ⟨hl, hr⟩ := bend_of_ge (y := z.im) (by linarith)
  exact isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (by linarith) (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩))
    (fun h => absurd h (notMem_eastRim_of_lt (Or.inr (Or.inr (by linarith)))))
    fun h => absurd h (notMem_northRim_of_mem
      ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)

/-! ### The descent along the strip -/

/-- The way from the short arc to the diagonal, on the sheet of the stub after the gap. -/
theorem isClear_exit
    (hz : z ∈ rectangle (-(8 / 5), -(97 / 100), (e : ℤ) * (3 / 5), (e : ℤ) * (3 / 5))) :
    IsClear e n (parity n) z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_rectangle.1 hz
  dsimp only at h1 h2 h3 h4
  have him : z.im = ((e : ℤ) : ℝ) * (3 / 5) := le_antisymm h4 h3
  have hpos : 0 < ((e : ℤ) : ℝ) * z.im := by
    rw [him, ← mul_assoc, unit_mul_self]
    norm_num
  refine isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) ?_ (by linarith) ?_ (fun _ => ?_)
    (fun h => absurd h (notMem_eastRim_of_lt (Or.inl (by linarith))))
    fun h => absurd h (notMem_northRim_of_lt (Or.inl (by linarith [(bend_le (y := z.im)).1])))
  · rw [him]
    rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num
  · intro h
    rw [h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · simp only [gapSheet, if_pos hpos, if_neg (show ¬(0 < z.re) by linarith)]
    exact parity_succ_ne n

/-- **The descent.**  On the diagonal next to the middle, between the levels `k - 1` and `k`, the
sheet of `n - k` is clear. -/
theorem isClear_diagonal {r : ℝ} {k : ℕ} (hk : k ≤ n) (hr : 11 / 5 ≤ r)
    (hlev : ∀ j : Fin n, r ≠ level j) (htop : ∀ j : Fin n, r = level j + 2 → (j : ℕ) + 1 = k)
    (hk0 : r ≤ 29 / 5 → k = 0) : IsClear e n (parity (n - k)) (point e (-1) r) := by
  set z := point e (-1) r
  have hre : z.re = (-1 - r) / 2 := rfl
  have him : ((e : ℤ) : ℝ) * z.im = (-1 + r) / 2 := by
    show ((e : ℤ) : ℝ) * (((e : ℤ) : ℝ) * ((-1 + r) / 2)) = _
    rw [← mul_assoc, unit_mul_self, one_mul]
  have hac : across e z = -1 := across_point e _ _
  have hal : along e z = r := along_point e _ _
  have him0 : z.im ≠ 0 := fun h => by
    rw [h, mul_zero] at him
    linarith
  obtain ⟨hup, hlow⟩ := notMem_arcs (e := e) (n := n) (z := z)
    (fun j h => hlev j (hal.symm.trans h)) (by linarith) fun h => absurd h him0
  refine ⟨⟨by rw [hac]; norm_num, by rw [hal]; linarith [n.cast_nonneg (α := ℝ)]⟩, hup, hlow,
    fun hz => ?_, fun s hs hz => ?_⟩
  · linarith [(mem_gapRim.1 hz).1.1.1]
  · cases s with
    | south => exact absurd rfl hs
    | east => exact absurd hz (notMem_eastRim_of_lt (Or.inl (by linarith)))
    | north =>
      exact absurd hz (notMem_northRim_of_lt (Or.inl (by linarith [(bend_le (y := z.im)).1])))
    | west =>
      obtain ⟨⟨⟨c1, c2⟩, d1, d2⟩, -⟩ := mem_upperRim.1 hz
      simp only [discMap, discSides, Homeomorph.refl_apply, id_eq] at c1 c2 d1 d2
      have : r ≤ 29 / 5 := by
        rcases Int.units_eq_one_or e with h | h <;> rw [h] at him <;> push_cast at him <;>
          linarith
      rw [hk0 this, Nat.sub_zero]
      exact parity_succ_ne n
    | mid j =>
      obtain ⟨-, h⟩ := mem_upperRim.1 hz
      simp only [discMap, discSides, stripMap_re, stripMap_im, hac, hal] at h
      have := (boxWidth_mem_Ico j.2).1
      have := (j : ℕ).cast_nonneg (α := ℝ)
      rcases h with h | h | h | h
      · linarith
      · linarith
      · linarith
      · have := htop j h
        exact parity_ne_iff.2 (by omega)

end FloerAnalysis.BDC.StripModel
