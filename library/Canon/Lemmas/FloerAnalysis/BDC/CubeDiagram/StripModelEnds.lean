/-
Where the circles of a strip meet the upper arcs.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripModelCrossings

/-!
# The upper arcs and the circles of a strip

The stub before the crossing on the under strand and the stems meet the lower arcs at common ends,
which both leave along one line.  The boundary of the disc of the gap meets the upper arcs on the
two axes alone, crossing them a little beyond one end of each.

## Main results

* `FloerAnalysis.BDC.StripModel.leavesAt_lowerArc_upperSet`: the common ends.
* `FloerAnalysis.BDC.StripModel.mem_upperSet_iff_of_mem_gapRim`: the loop of the gap on the axes.
* `FloerAnalysis.BDC.StripModel.upperSet_near_end`: the upper arcs near an end.
-/

open Set Metric Filter Topology

noncomputable section

namespace FloerAnalysis.BDC.StripModel

variable {e : ℤˣ} {n : ℕ} {z : ℂ}

theorem stemEnd_ne (r : OuterRole n) : stemEnd e r false ≠ stemEnd e r true := by
  intro h
  cases r with
  | leg i => simp [stemEnd] at h
  | hit j side =>
    have := congrArg (across e) h
    cases side <;> norm_num [stemEnd, sideSign] at this

theorem leavesAt_lowerArc_stem (r : OuterRole n) :
    ∃ d : ℂ, d ≠ 0 ∧ LeavesAt (lowerArc e r.lowerRole) (stemEnd e r false) d ∧
      LeavesAt (upperSet e n) (stemEnd e r false) (-d) := by
  have hl : LeavesAt (lowerArc e r.lowerRole) (stemEnd e r false)
      (lowerEnd e r.lowerRole false - lowerEnd e r.lowerRole true) := by
    have h := leavesAt_segment (lowerEnd_ne (e := e) r.lowerRole).symm
    rw [segment_symm, ← stemEnd_false] at h
    rw [lowerArc, ← stemEnd_false]
    exact h
  have hu : LeavesAt (upperSet e n) (stemEnd e r false) (stemEnd e r true - stemEnd e r false) :=
    (leavesAt_segment (stemEnd_ne r)).congr
      (eventually_upperSet_iff (r := Sum.inr r) (stemEnd_mem r))
  refine ⟨_, sub_ne_zero.2 (lowerEnd_ne r.lowerRole), hl, ?_⟩
  obtain ⟨k, hk, hkd⟩ : ∃ k : ℝ, 0 < k ∧ k • (stemEnd e r true - stemEnd e r false) =
      -(lowerEnd e r.lowerRole false - lowerEnd e r.lowerRole true) := by
    cases r with
    | leg i =>
      refine ⟨3, by norm_num, ?_⟩
      simp only [stemEnd, OuterRole.lowerRole, lowerEnd, cond_true, cond_false, Complex.real_smul]
      push_cast
      ring
    | hit j side =>
      refine ⟨2, by norm_num, ?_⟩
      simp only [stemEnd, OuterRole.lowerRole, lowerEnd, cond_true, cond_false]
      apply Complex.ext <;> simp [point] <;> ring
  exact hkd ▸ hu.smul hk

theorem eq_stemEnd_of_mem {r : LowerRole n} {r' : OuterRole n} (hz : z ∈ lowerArc e r)
    (hz' : z ∈ stem e r') : r = r'.lowerRole ∧ z = stemEnd e r' false := by
  have hac := across_along_cases e z
  cases r' with
  | leg k =>
    have b := mem_stem_leg.1 hz'
    cases r with
    | cross =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_cross.1 hz
      fin_cases k <;> obtain ⟨b0, b1, b2⟩ := b <;> linarith
    | gap =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_gap.1 hz
      fin_cases k <;> obtain ⟨b0, b1, b2⟩ := b <;> linarith
    | leg i =>
      have a := mem_lowerArc_leg.1 hz
      match i, k with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 =>
        obtain ⟨a0, a1, a2⟩ := a
        obtain ⟨b0, b1, b2⟩ := b
        refine ⟨rfl, Complex.ext ?_ ?_⟩ <;> simp [stemEnd, pow_succ] <;> linarith
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
        obtain ⟨a0, a1, a2⟩ := a
        obtain ⟨b0, b1, b2⟩ := b
        linarith
    | hit j side =>
      obtain ⟨a0, -⟩ := mem_lowerArc_hit.1 hz
      have := le_level (j : ℕ)
      fin_cases k <;> obtain ⟨b0, b1, b2⟩ := b <;>
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
  | hit j side =>
    obtain ⟨b0, b1, b2⟩ := mem_stem_hit.1 hz'
    have := le_level (j : ℕ)
    cases r with
    | cross =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_cross.1 hz
      rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    | gap =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_gap.1 hz
      rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    | leg i =>
      have a := mem_lowerArc_leg.1 hz
      fin_cases i <;> obtain ⟨a0, a1, a2⟩ := a <;>
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    | hit i side' =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_hit.1 hz
      obtain rfl : i = j := Fin.ext (by
        have : ((i : ℕ) : ℝ) = (j : ℕ) := by simp only [level] at a0 b0; linarith
        exact_mod_cast this)
      cases side <;> cases side' <;>
        simp only [sideSign, cond_false, cond_true, neg_mul, one_mul] at a1 a2 b1 b2 <;>
        first
        | (refine ⟨rfl, ?_⟩
           rw [← point_across_along e z, b0]
           simp only [stemEnd, sideSign, cond_false, cond_true]
           congr 1
           linarith)
        | linarith

/-- **The common ends.**  Where a lower arc meets the stub before the crossing on the under strand
or a stem, it leaves one of its ends opposite to the upper arcs. -/
theorem leavesAt_lowerArc_upperSet {r : LowerRole n} (hr : r ≠ .gap) (hz : z ∈ lowerArc e r)
    (hz' : z ∈ upperArc e (n := n) .south ∨ ∃ r' : OuterRole n, z ∈ stem e r') :
    (∃ b, z = lowerEnd e r b) ∧ ∃ d : ℂ, d ≠ 0 ∧ LeavesAt (lowerArc e r) z d ∧
      LeavesAt (upperSet e n) z (-d) := by
  rcases hz' with hz' | ⟨r', hz'⟩
  swap
  · obtain ⟨rfl, rfl⟩ := eq_stemEnd_of_mem hz hz'
    exact ⟨⟨true, stemEnd_false e r'⟩, leavesAt_lowerArc_stem r'⟩
  obtain ⟨b0, b1, b2⟩ := mem_upperArc_south.1 hz'
  have hsouth : upperEnd e (.south : UpperRole n) false ≠ upperEnd e (.south : UpperRole n) true :=
    fun h => absurd (congrArg Complex.im h) (by norm_num [upperEnd])
  cases r with
  | gap => exact absurd rfl hr
  | cross =>
    obtain ⟨a0, a1, a2⟩ := mem_lowerArc_cross.1 hz
    obtain rfl : z = lowerEnd e (.cross : LowerRole n) false :=
      Complex.ext (by simp [lowerEnd, a0]) (by simp [lowerEnd]; linarith)
    refine ⟨⟨false, rfl⟩, _, sub_ne_zero.2 (lowerEnd_ne (e := e) (LowerRole.cross : LowerRole n)).symm,
      leavesAt_segment (lowerEnd_ne _), ?_⟩
    have h := ((leavesAt_segment hsouth).smul (by norm_num : (0 : ℝ) < 3 / 2)).congr
      (eventually_upperSet_iff (r := Sum.inl .south) (left_mem_segment ℝ _ _))
    have e1 : upperEnd e (.south : UpperRole n) false = lowerEnd e (.cross : LowerRole n) false :=
      rfl
    convert h using 1
    · exact e1.symm
    · apply Complex.ext <;> norm_num [upperEnd, lowerEnd]
  | leg i =>
    have a := mem_lowerArc_leg.1 hz
    match i with
    | 0 | 1 | 2 => obtain ⟨a0, a1, a2⟩ := a; linarith
    | 3 =>
      obtain ⟨a0, a1, a2⟩ := a
      obtain rfl : z = lowerEnd e (.leg 3 : LowerRole n) false :=
        Complex.ext (by simp [lowerEnd, pow_succ, a0]) (by simp [lowerEnd, pow_succ]; linarith)
      refine ⟨⟨false, rfl⟩, _, sub_ne_zero.2 (lowerEnd_ne (e := e) (LowerRole.leg 3 : LowerRole n)).symm,
        leavesAt_segment (lowerEnd_ne _), ?_⟩
      have hs := leavesAt_segment hsouth.symm
      rw [segment_symm] at hs
      have h := (hs.smul (by norm_num : (0 : ℝ) < 6)).congr
        (eventually_upperSet_iff (r := Sum.inl .south) (right_mem_segment ℝ _ _))
      convert h using 1
      · apply Complex.ext <;> norm_num [upperEnd, lowerEnd, pow_succ]
      · apply Complex.ext <;> norm_num [upperEnd, lowerEnd, pow_succ]
  | hit j side =>
    obtain ⟨a0, -⟩ := mem_lowerArc_hit.1 hz
    have := le_level (j : ℕ)
    rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith

/-- **The loop of the gap meets the upper arcs on the axes.** -/
theorem mem_upperSet_iff_of_mem_gapRim (hz : z ∈ gapRim) :
    z ∈ upperSet e n ↔ z.re = 0 ∨ z.im = 0 := by
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, hk⟩ := mem_gapRim.1 hz
  constructor
  · intro h
    rcases mem_upperSet.1 h with ⟨r, hr⟩ | ⟨r, hr⟩
    · cases r with
      | west => exact Or.inr (mem_upperArc_west.1 hr).1
      | east => exact Or.inr (mem_upperArc_east.1 hr).1
      | south => exact Or.inl (mem_upperArc_south.1 hr).1
      | north => exact Or.inl (mem_upperArc_north.1 hr).1
      | mid j =>
        obtain ⟨h0, -⟩ := mem_upperArc_mid.1 hr
        have := le_level (j : ℕ)
        rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    · cases r with
      | leg i =>
        have a := mem_stem_leg.1 hr
        match i with
        | 0 | 2 => exact Or.inr a.1
        | 1 | 3 => exact Or.inl a.1
      | hit j side =>
        obtain ⟨h0, -⟩ := mem_stem_hit.1 hr
        have := le_level (j : ℕ)
        rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
  · rintro (h | h) <;> rcases hk with h' | h' | h' | h' <;> first
      | (exfalso; linarith)
      | exact mem_upperSet.2 (Or.inl ⟨.west, mem_upperArc_west.2 ⟨h, by linarith, by linarith⟩⟩)
      | exact mem_upperSet.2 (Or.inl ⟨.south, mem_upperArc_south.2 ⟨h, by linarith, by linarith⟩⟩)
      | exact mem_upperSet.2 (Or.inl ⟨.north, mem_upperArc_north.2 ⟨h, by linarith, by linarith⟩⟩)
      | exact mem_upperSet.2 (Or.inr ⟨.leg 0,
          mem_stem_leg.2 (show _ ∧ _ from ⟨h, by linarith, by linarith⟩)⟩)

/-- The loop of the gap crosses the stub before the crossing on the under strand and the stem
after it on the over strand. -/
theorem crossesAt_gapRim_upperSet (hz : z ∈ gapRim)
    (hz' : z ∈ upperArc e (n := n) .south ∨ ∃ r' : OuterRole n, z ∈ stem e r') :
    CrossesAt gapRim (upperSet e n) z := by
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, hk⟩ := mem_gapRim.1 hz
  rcases hz' with hz' | ⟨r', hz'⟩
  · obtain ⟨b0, b1, b2⟩ := mem_upperArc_south.1 hz'
    have him : z.im = -(6 / 5) := by
      rcases hk with h | h | h | h <;> first | exact h | linarith
    have hline := (isLineAt_segment (fun h => absurd (congrArg Complex.im h) (by norm_num [upperEnd]))
      hz' (fun h => absurd ((congrArg Complex.im h).symm.trans him) (by norm_num [upperEnd]))
      (fun h => absurd ((congrArg Complex.im h).symm.trans him) (by norm_num [upperEnd]))).congr
        (eventually_upperSet_iff (r := Sum.inl .south) hz')
    exact ⟨0, 1, _, _, isLineAt_gapRim_im (Or.inl him) ⟨by linarith, by linarith⟩, hline,
      by norm_num [upperEnd]⟩
  · cases r' with
    | leg i =>
      have b := mem_stem_leg.1 hz'
      match i with
      | 0 =>
        obtain ⟨b0, b1, b2⟩ := b
        have hre : z.re = 83 / 10 := by
          rcases hk with h | h | h | h <;> first | exact h | linarith
        have hline := (isLineAt_segment (stemEnd_ne _) hz'
          (fun h => absurd ((congrArg Complex.re h).symm.trans hre) (by norm_num [stemEnd]))
          (fun h => absurd ((congrArg Complex.re h).symm.trans hre) (by norm_num [stemEnd]))).congr
            (eventually_upperSet_iff (r := Sum.inr (.leg 0)) hz')
        exact ⟨1, 0, _, _, isLineAt_gapRim_re (Or.inr hre) ⟨by linarith, by linarith⟩, hline,
          by norm_num [stemEnd]⟩
      | 1 | 2 | 3 => obtain ⟨b0, b1, b2⟩ := b; linarith
    | hit j side =>
      obtain ⟨b0, -⟩ := mem_stem_hit.1 hz'
      have := le_level (j : ℕ)
      rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith

/-- The place of an end of an upper arc near which the loop of the gap crosses it, and the
direction in which the arc leaves it. -/
def gapExit : Fin 4 → ℂ × ℂ :=
  ![(⟨-1, 0⟩, -1), (⟨0, -1⟩, -Complex.I), (⟨0, 1 / 2⟩, Complex.I), (⟨8, 0⟩, 1)]

/-- **The upper arcs near an end.**  Near each of the four ends the upper arcs are the ray, and
no lower arc meets the open ray. -/
theorem upperSet_near_end (i : Fin 4) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 / 5)) :
    (gapExit i).1 + (gapExit i).2 * w ∈ strip e n ∧
    ((gapExit i).1 + (gapExit i).2 * w ∈ upperSet e n ↔ w.im = 0 ∧ 0 ≤ w.re) ∧
    (0 < w.re → w.im = 0 → ∀ r : LowerRole n,
      (gapExit i).1 + (gapExit i).2 * w ∉ lowerArc e r) := by
  rw [mem_ball_zero_iff] at hw
  obtain ⟨r1, r2⟩ := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  obtain ⟨i1, i2⟩ := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt hw)
  set u := (gapExit i).1 + (gapExit i).2 * w with hu
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · refine mem_strip_of_small ?_
    fin_cases i <;> simp [gapExit, u] <;>
      (apply le_trans (add_le_add (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩))
         (show (17 / 2 : ℝ) + 3 / 2 ≤ 10 by norm_num) <;> linarith)
  · intro h
    rcases mem_upperSet.1 h with ⟨r, hr⟩ | ⟨r, hr⟩
    · cases r with
      | mid j =>
        obtain ⟨h0, -⟩ := mem_upperArc_mid.1 hr
        have := le_level (j : ℕ)
        exfalso
        fin_cases i <;> simp [gapExit, u] at h0 <;>
          rcases across_along_cases e u with ⟨-, e2⟩ | ⟨-, e2⟩ <;>
          simp [gapExit, u] at e2 <;> linarith
      | _ =>
        simp only [mem_upperArc_west, mem_upperArc_east, mem_upperArc_south, mem_upperArc_north,
          mem_Icc] at hr
        fin_cases i <;> simp [gapExit, u] at hr <;> obtain ⟨h0, h1, h2⟩ := hr <;>
          constructor <;> linarith
    · cases r with
      | leg k =>
        have a := mem_stem_leg.1 hr
        fin_cases k <;> fin_cases i <;> simp [gapExit, u] at a <;> obtain ⟨h0, h1, h2⟩ := a <;>
          constructor <;> linarith
      | hit j side =>
        obtain ⟨h0, -⟩ := mem_stem_hit.1 hr
        have := le_level (j : ℕ)
        exfalso
        fin_cases i <;> simp [gapExit, u] at h0 <;>
          rcases across_along_cases e u with ⟨-, e2⟩ | ⟨-, e2⟩ <;>
          simp [gapExit, u] at e2 <;> linarith
  · rintro ⟨h0, h1⟩
    fin_cases i
    · refine mem_upperSet.2 (Or.inl ⟨.west, mem_upperArc_west.2 ?_⟩)
      simp [gapExit, u, h0]; constructor <;> linarith
    · refine mem_upperSet.2 (Or.inl ⟨.south, mem_upperArc_south.2 ?_⟩)
      simp [gapExit, u, h0]; constructor <;> linarith
    · refine mem_upperSet.2 (Or.inl ⟨.north, mem_upperArc_north.2 ?_⟩)
      simp [gapExit, u, h0]; constructor <;> linarith
    · refine mem_upperSet.2 (Or.inr ⟨.leg 0, mem_stem_leg.2 ?_⟩)
      show _ ∧ _
      simp [gapExit, u, h0]; constructor <;> linarith
  · intro hpos h0 r hr
    cases r with
    | cross =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_cross.1 hr
      fin_cases i <;> simp [gapExit, u, h0] at a0 a1 a2 <;> linarith
    | gap =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_gap.1 hr
      fin_cases i <;> simp [gapExit, u, h0] at a0 a1 a2 <;> linarith
    | leg k =>
      have a := mem_lowerArc_leg.1 hr
      fin_cases k <;> fin_cases i <;> simp [gapExit, u, h0] at a <;> linarith
    | hit j side =>
      obtain ⟨a0, -⟩ := mem_lowerArc_hit.1 hr
      have := le_level (j : ℕ)
      fin_cases i <;> rcases across_along_cases e u with ⟨-, e2⟩ | ⟨-, e2⟩ <;>
        rw [e2] at a0 <;> simp [gapExit, u, h0] at a0 <;> linarith

end FloerAnalysis.BDC.StripModel
