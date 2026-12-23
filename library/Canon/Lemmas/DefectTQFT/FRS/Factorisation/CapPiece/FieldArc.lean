/-
The lower arc of the loop of a cap, in the squares of the field and of the pair.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BulkPart
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Rays

/-!
# The arc of the field

Between its slots at the lower site the loop runs down through the square of the field, on between
the squares and through the square of the pair around the bottom.  These squares are upright
rectangles which meet the loop nowhere else, with finitely many points on their edges.

## Main definitions

* `DefectTQFT.FRS.CapPiece.linkEnd`, `DefectTQFT.FRS.CapPiece.linkStart`: where it changes over.
* `DefectTQFT.FRS.CapPiece.fieldCorner`, `DefectTQFT.FRS.CapPiece.fieldBase`,
  `DefectTQFT.FRS.CapPiece.fieldSide`: the squares.

## Main results

* `DefectTQFT.FRS.CapPiece.exists_time_of_mem_square`: where a square meets the loop.
* `DefectTQFT.FRS.CapPiece.loop_mem_square`: the loop in the squares.
-/

open Set Real RibbonGraphB

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane)

/-- Where the link leaves the pair. -/
def linkStart : ℝ :=
  -π + arcsin (24 / 25)

/-- Where it arrives at the field. -/
def linkEnd : ℝ :=
  -π - arcsin fieldBottom

/-- The corner of the square of the field (`true`) or of the pair. -/
def fieldCorner (field : Bool) : Plane :=
  if field then !₂[-(5 / 2), 3] else !₂[-1, 1 / 2]

/-- Its side along the bases. -/
def fieldBase (_field : Bool) : Plane :=
  !₂[2, 0]

/-- Its side from bottom to top. -/
def fieldSide (field : Bool) : Plane :=
  if field then !₂[0, 1] else !₂[0, 921 / 1250]

theorem fieldSquare_apply (field : Bool) (q : ℝ × ℝ) :
    affineSquare (fieldCorner field) (fieldBase field) (fieldSide field) q =
      if field then !₂[-(5 / 2) + 2 * q.1, 3 + q.2]
      else !₂[-1 + 2 * q.1, 1 / 2 + 921 / 1250 * q.2] := by
  cases field <;> ext k <;> fin_cases k <;>
    simp [affineSquare, fieldCorner, fieldBase, fieldSide, mul_comm]

theorem slotTime_zero : slotTime false 0 0 = -π - arcsin fieldTop ∧ slotTime false 0 1 = -arcsin
    (24 / 25) :=
  ⟨rfl, arcsin_neg _⟩

/-- The times in their order. -/
theorem field_times : slotTime false 0 0 < linkEnd ∧ linkEnd < linkStart ∧ linkStart < -(π / 2) ∧
    -(π / 2) < slotTime false 0 1 ∧ -π < slotTime false 0 0 ∧ slotTime false 0 1 < 0 := by
  obtain ⟨hb, hb'⟩ := fieldBottom_mem
  obtain ⟨ht, ht'⟩ := fieldTop_mem
  have h1 := strictMonoOn_arcsin (a := fieldBottom) (b := fieldTop)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h2 := strictMonoOn_arcsin (a := -(24 / 25 : ℝ)) (b := fieldBottom)
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h3 : arcsin (24 / 25 : ℝ) < π / 2 := arcsin_lt_pi_div_two.2 (by norm_num)
  have h4 : 0 < arcsin (24 / 25 : ℝ) := arcsin_pos.2 (by norm_num)
  have h5 : arcsin fieldTop < 0 := arcsin_lt_zero.2 (by linarith)
  rw [arcsin_neg] at h2
  obtain ⟨e0, e1⟩ := slotTime_zero
  rw [e0, e1, linkEnd, linkStart]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A time of the lower left quarter, by its sine. -/
theorem mem_Icc_sin {a b t : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) (hb0 : b ≤ 0)
    (ht : t ∈ Icc (-π - arcsin b) (-π - arcsin a)) :
    sin t ∈ Icc a b ∧ cos t ≤ 0 := by
  have h0 := arcsin_nonpos.2 hb0
  have h1 := neg_pi_div_two_le_arcsin a
  have h2 := arcsin_le_pi_div_two b
  have hI : -π - t ∈ Icc (arcsin a) (arcsin b) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨?_, ?_⟩
  · rw [← sin_neg_pi_sub]
    constructor
    · rw [← sin_arcsin ha.1 ha.2]
      exact sin_le_sin_of_le_of_le_pi_div_two h1 (by linarith [hI.2]) hI.1
    · rw [← sin_arcsin hb.1 hb.2]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hI.1]) h2 hI.2
  · rw [← cos_neg]
    exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [hI.1]) (by linarith [hI.2, pi_pos])

/-- The loop in the square of the field. -/
theorem sin_mem_field {t : ℝ} (ht : t ∈ Icc (slotTime false 0 0) linkEnd) :
    sin t ∈ Icc fieldBottom fieldTop ∧ cos t ≤ 0 := by
  obtain ⟨hb, hb'⟩ := fieldBottom_mem
  obtain ⟨hu, hu'⟩ := fieldTop_mem
  exact mem_Icc_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    (slotTime_zero.1 ▸ ht)

/-- The loop between the squares. -/
theorem sin_mem_link {t : ℝ} (ht : t ∈ Icc linkEnd linkStart) :
    sin t ∈ Icc (-(24 / 25)) fieldBottom ∧ cos t ≤ 0 := by
  obtain ⟨hb, hb'⟩ := fieldBottom_mem
  refine mem_Icc_sin ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    ⟨ht.1, ?_⟩
  rw [arcsin_neg, sub_neg_eq_add]
  exact ht.2

/-- The loop in the square of the pair. -/
theorem sin_le_pair {t : ℝ} (ht : t ∈ Icc linkStart (slotTime false 0 1)) : sin t ≤ -(24 / 25) := by
  have hs := sin_arcsin (show (-1 : ℝ) ≤ 24 / 25 by norm_num) (by norm_num)
  obtain ⟨-, -, h3, h4, -, h6⟩ := field_times
  rw [slotTime_zero.2] at ht h6 h4
  rcases le_total t (-(π / 2)) with h | h
  · rw [← sin_neg_pi_sub, ← hs, ← sin_neg]
    refine sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [pi_pos]) ?_
    linarith [ht.1, show linkStart = -π + arcsin (24 / 25) from rfl]
  · rw [← hs, ← sin_neg]
    exact sin_le_sin_of_le_of_le_pi_div_two h (by linarith [pi_pos]) ht.2

/-- The height in the order of the sine. -/
theorem height_le_height {s s' : ℝ} (h : s ≤ s') (h' : s' ≤ 1 / 2) : height s ≤ height s' := by
  rcases h.lt_or_eq with h | rfl
  exacts [(height_lt_height h h').le, le_rfl]

theorem height_neg_slot : height (-(24 / 25)) = 773 / 625 := by
  norm_num [height]

/-- The times at which the loop runs through a square. -/
def squareTimes (field : Bool) : Set ℝ :=
  if field then Icc (slotTime false 0 0) linkEnd else Icc linkStart (slotTime false 0 1)

/-- **The loop in the squares.** -/
theorem loop_mem_square (field : Bool) {t : ℝ} (ht : t ∈ squareTimes field) :
    loop t ∈
      affineSquare (fieldCorner field) (fieldBase field) (fieldSide field) '' unitSquare := by
  cases field
  swap
  · obtain ⟨hs, hc⟩ := sin_mem_field ht
    obtain ⟨hb, hb'⟩ := fieldBottom_mem
    obtain ⟨hu, hu'⟩ := fieldTop_mem
    have h3 := height_le_height hs.1 (by linarith [hs.2])
    have h4 := height_le_height hs.2 (by linarith)
    rw [height_fieldBottom] at h3
    rw [height_fieldTop] at h4
    have hsq := sin_sq_add_cos_sq t
    have hc' : cos t ≤ -(1 / 4) := by nlinarith [hs.1, hs.2]
    refine ⟨((loop t 0 + 5 / 2) / 2, loop t 1 - 3), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp; linarith [neg_one_le_cos t]
    · simp; linarith
    · simp [loop_one_apply]; linarith
    · simp [loop_one_apply]; linarith
    · rw [fieldSquare_apply, if_pos rfl]
      ext k
      fin_cases k <;> simp
      ring
  · have hs := sin_le_pair ht
    have h3 := height_le_height hs (by norm_num)
    rw [height_neg_slot] at h3
    have h1 : 1 ≤ height (sin t) := by
      simp only [height]
      nlinarith [neg_one_le_sin t]
    have hsq := sin_sq_add_cos_sq t
    have hc : cos t ^ 2 ≤ 49 / 625 := by nlinarith [neg_one_le_sin t]
    refine ⟨((loop t 0 + 1) / 2, (loop t 1 - 1 / 2) * (1250 / 921)), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp; nlinarith
    · simp; nlinarith
    · simp [loop_one_apply]; linarith
    · simp [loop_one_apply]; linarith
    · rw [fieldSquare_apply, if_neg (by simp)]
      ext k
      fin_cases k <;> simp <;> ring

/-- The times at which it passes its edge. -/
def edgeTimes (field : Bool) : Set ℝ :=
  if field then {slotTime false 0 0, linkEnd} else {linkStart, slotTime false 0 1}

/-- **Where a square meets the figure**: at the times of its arc, on the edge only at its ends. -/
theorem exists_time_of_mem_square (field : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hnet : affineSquare (fieldCorner field) (fieldBase field) (fieldSide field) q ∈ net) :
    ∃ t ∈ squareTimes field,
      loop t = affineSquare (fieldCorner field) (fieldBase field) (fieldSide field) q ∧
      ((q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) → t ∈ edgeTimes field) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hq
  rcases mem_net_iff.1 hnet with ⟨t, ht⟩ | ⟨-, h5⟩
  swap
  · rw [fieldSquare_apply] at h5
    cases field <;> simp at h5 <;> linarith
  have e0 := congrArg (fun z : Plane => z 0) ht
  have e1 := congrArg (fun z : Plane => z 1) ht
  simp only [loop_zero_apply, loop_one_apply, fieldSquare_apply] at e0 e1
  rw [← ht]
  set s := sin t with hs
  have hsq := sin_sq_add_cos_sq t
  obtain ⟨hsA, hsB⟩ := loop_eq_loop_arcsin t
  obtain ⟨hb, hb'⟩ := fieldBottom_mem
  obtain ⟨hu, hu'⟩ := fieldTop_mem
  have hle : height s < 5 → s ≤ 1 / 2 := fun h => by
    by_contra hne
    simp only [height] at h
    nlinarith [sin_le_one t]
  cases field
  · simp at e0 e1
    have hsh : height s ≤ 773 / 625 := by linarith
    have hs24 : s ≤ -(24 / 25) := le_of_not_gt fun hlt => by
      have := height_lt_height hlt (hle (by linarith))
      rw [height_neg_slot] at this
      linarith
    have hes : s = -(24 / 25) ∨ ¬ (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) := by
      have hc : cos t ^ 2 ≤ 49 / 625 := by nlinarith [neg_one_le_sin t]
      have h1' : 1 ≤ height s := by
        simp only [height]
        nlinarith [neg_one_le_sin t]
      rcases hs24.lt_or_eq with hlt | he
      · right
        have := height_lt_height hlt (by norm_num)
        rw [height_neg_slot] at this
        rintro (e | e | e | e) <;> nlinarith
      · exact Or.inl he
    have ha : arcsin s ≤ -arcsin (24 / 25) := by
      rw [← arcsin_neg]
      exact monotone_arcsin hs24
    obtain ⟨-, -, hL, hR, -, -⟩ := field_times
    rw [slotTime_zero.2] at hR
    rcases le_total 0 (cos t) with hc | hc
    · refine ⟨arcsin s, ⟨?_, slotTime_zero.2 ▸ ha⟩, (hsA hc).symm, fun he => Or.inr ?_⟩
      · linarith [neg_pi_div_two_le_arcsin s]
      · rw [slotTime_zero.2, ← arcsin_neg, hes.resolve_right (not_not.2 he)]
        rfl
    · refine ⟨-π - arcsin s, ⟨?_, ?_⟩, (hsB hc).symm, fun he => Or.inl ?_⟩
      · simp only [linkStart]; linarith
      · rw [slotTime_zero.2]; linarith [neg_pi_div_two_le_arcsin s]
      · rw [hes.resolve_right (not_not.2 he), arcsin_neg, linkStart]
        ring
  · simp at e0 e1
    have hc : cos t ≤ 0 := by linarith
    have hs12 : s ≤ 1 / 2 := by
      by_contra hne
      have : 5 ≤ height s := by
        simp only [height]
        nlinarith [sin_le_one t]
      linarith
    have hlo : fieldBottom ≤ s := le_of_not_gt fun hlt => by
      have := height_lt_height hlt (by linarith)
      rw [height_fieldBottom] at this
      linarith
    have hhi : s ≤ fieldTop := le_of_not_gt fun hlt => by
      have := height_lt_height hlt hs12
      rw [height_fieldTop] at this
      linarith
    refine ⟨-π - arcsin s, ⟨?_, ?_⟩, (hsB hc).symm, fun he => ?_⟩
    · rw [slotTime_zero.1]; linarith [monotone_arcsin hhi]
    · simp only [linkEnd]; linarith [monotone_arcsin hlo]
    · have hc2 : cos t ≤ -(1 / 2) := by nlinarith
      have hc1 : -1 ≤ cos t := neg_one_le_cos t
      rcases hlo.lt_or_eq with hlt | he'
      swap
      · exact Or.inr (by rw [← he']; rfl)
      rcases hhi.lt_or_eq with hlt' | he'
      swap
      · refine Or.inl ?_
        rw [he', slotTime_zero.1]
      have hh := height_lt_height hlt hs12
      have hh' := height_lt_height hlt' (by linarith)
      rw [height_fieldBottom] at hh
      rw [height_fieldTop] at hh'
      rcases he with e | e | e | e <;> nlinarith

end DefectTQFT.FRS.CapPiece

end
