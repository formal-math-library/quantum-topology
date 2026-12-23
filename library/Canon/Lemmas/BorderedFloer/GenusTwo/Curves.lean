/-
The curves of a bordered diagram of genus two.
-/
import Canon.Lemmas.BorderedFloer.GenusTwo.Segments

/-!
# Curves on a surface of genus two

Over the segments from the branch point zero to four of the others lie four circles, the arcs of a
bordered diagram; two further circles lie over disjoint chords between the others.

## Main definitions

* `BorderedFloer.GenusTwo.arc`, `BorderedFloer.GenusTwo.beta`: the circles.

## Main results

* `BorderedFloer.GenusTwo.range_arc_inter`, `BorderedFloer.GenusTwo.disjoint_beta`: their common
  points.
* `BorderedFloer.GenusTwo.transverse_arc_beta`: they cross transversely.
-/

open Set Filter FloerAnalysis.Diag.Hyperelliptic Complex HeegaardFloer
open scoped Topology Manifold ContDiff

noncomputable section

namespace BorderedFloer.GenusTwo

/-- The arcs. -/
def arc (i : Fin 4) (s : Circle) : Surf :=
  loop (tip i.castSucc / 2) (-(tip i.castSucc / 2)) (rayRoot i.castSucc) s

/-- The ends of the two chords. -/
def betaEnds : Fin 2 → Fin 5 × Fin 5 := ![(0, 4), (1, 3)]

/-- The circles. -/
def beta (j : Fin 2) (s : Circle) : Surf :=
  loop ((tip (betaEnds j).1 + tip (betaEnds j).2) / 2)
    ((tip (betaEnds j).1 - tip (betaEnds j).2) / 2) (chordRoot (betaEnds j).1 (betaEnds j).2) s

theorem betaEnds_lt (j : Fin 2) : (betaEnds j).1 < (betaEnds j).2 := by
  fin_cases j <;> decide

/-- The branch point at which the arcs meet. -/
def puncture : Surf := pt 0 0

theorem poly_zero : poly 0 = 0 := by simp [poly]

theorem exists_pt_of_mem_arc {i : Fin 4} {r : Surf} (h : r ∈ range (arc i)) :
    ∃ v Y, Y ^ 2 = poly v ∧ pt v Y = r :=
  (isSlit_ray i.castSucc).exists_pt h

theorem exists_pt_of_mem_beta {j : Fin 2} {r : Surf} (h : r ∈ range (beta j)) :
    ∃ v Y, Y ^ 2 = poly v ∧ pt v Y = r :=
  (isSlit_chord (betaEnds_lt j).ne).exists_pt h

theorem mem_arc_iff {i : Fin 4} {v Y : ℂ} (hY : Y ^ 2 = poly v) :
    pt v Y ∈ range (arc i) ↔ ∃ x ∈ Icc (0 : ℝ) 1, v = x * tip i.castSucc := by
  refine ((isSlit_ray i.castSucc).mem_range_iff hY).trans ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(1 - x) / 2, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by push_cast; ring⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨1 - 2 * x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by push_cast; ring⟩

theorem mem_beta_iff {j : Fin 2} {v Y : ℂ} (hY : Y ^ 2 = poly v) :
    pt v Y ∈ range (beta j) ↔ ∃ x ∈ Icc (0 : ℝ) 1,
      v = x * tip (betaEnds j).1 + (1 - x : ℝ) * tip (betaEnds j).2 := by
  refine ((isSlit_chord (betaEnds_lt j).ne).mem_range_iff hY).trans ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(1 + x) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by push_cast; ring⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨2 * x - 1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by push_cast; ring⟩

/-- The circles lie over lines. -/
theorem chordLine_of_mem_beta {j : Fin 2} {v Y : ℂ} (hY : Y ^ 2 = poly v)
    (h : pt v Y ∈ range (beta j)) : chordLine (betaEnds j).1 (betaEnds j).2 v = 0 := by
  obtain ⟨x, -, e⟩ := (mem_beta_iff hY).1 h
  rw [e, chordLine_combo _ _ (by ring), chordLine_tip, chordLine_tip]
  simp

/-- The arcs start at the puncture. -/
theorem arc_one (i : Fin 4) : arc i 1 = puncture := by
  obtain ⟨h1, h2⟩ := cosOf_coe 1
  rw [arc, loop, h1, h2]
  simp [puncture]

/-- The arcs meet only at the puncture. -/
theorem range_arc_inter {i i' : Fin 4} (h : i ≠ i') :
    range (arc i) ∩ range (arc i') = {puncture} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, arc_one i⟩, 1, arc_one i'⟩)
  rintro r ⟨hr, hr'⟩
  obtain ⟨v, Y, hY, rfl⟩ := exists_pt_of_mem_arc hr
  obtain ⟨x, hx, e⟩ := (mem_arc_iff hY).1 hr
  obtain ⟨x', hx', e'⟩ := (mem_arc_iff hY).1 hr'
  have hne : i'.castSucc ≠ i.castSucc := fun e => h (Fin.castSucc_injective 4 e).symm
  have h0 : v = 0 := by
    rcases eq_or_ne x' 0 with h0 | h0
    · rw [e', h0, ofReal_zero, zero_mul]
    · refine absurd ?_ (real_mul_tip_ne hne (x / x'))
      rw [ofReal_div, div_mul_eq_mul_div, div_eq_iff (ofReal_ne_zero.2 h0), mul_comm (tip _), ← e,
        e']
  rw [h0, poly_zero, sq_eq_zero_iff] at hY
  rw [h0, hY]
  rfl

/-- The circles are disjoint. -/
theorem disjoint_beta {j j' : Fin 2} (h : j ≠ j') :
    Disjoint (range (beta j)) (range (beta j')) := by
  have key : Disjoint (range (beta 0)) (range (beta 1)) := by
    refine disjoint_left.2 fun r hr hr' => ?_
    obtain ⟨v, Y, hY, rfl⟩ := exists_pt_of_mem_beta hr
    obtain ⟨x, hx, e⟩ := (mem_beta_iff hY).1 hr'
    have hx1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
    have h1 : chordLine 0 4 v = 0 := chordLine_of_mem_beta hY hr
    have h2 : chordLine 0 4 v = x * chordLine 0 4 (tip 1) + (1 - x) * chordLine 0 4 (tip 3) := by
      rw [e]
      exact chordLine_combo 0 4 (by ring) (tip 1) (tip 3)
    obtain ⟨m0, m1, -, m3, m4⟩ := mark_eq
    rw [h1, chordLine_tip, chordLine_tip, m0, m1, m3, m4] at h2
    norm_num at h2
    linarith [hx.1]
  fin_cases j <;> fin_cases j' <;> first
    | exact absurd rfl h
    | exact key
    | exact key.symm

/-- **The arcs cross the circles transversely.** -/
theorem transverse_arc_beta (i : Fin 4) (j : Fin 2) {s t : Circle} (e : arc i s = beta j t) :
    ((starRingEnd ℂ) (velocity (arc i) s) * velocity (beta j) t).im ≠ 0 := by
  have hy := (isSlit_ray i.castSucc).sq_loop (Circle.coe_ne_zero s)
  refine (isSlit_ray i.castSucc).transverse (isSlit_chord (betaEnds_lt j).ne) ?_ e fun hq => ?_
  · obtain ⟨hi1, hi2⟩ := tip_re_im i.castSucc
    obtain ⟨ha1, ha2⟩ := tip_re_im (betaEnds j).1
    obtain ⟨hb1, hb2⟩ := tip_re_im (betaEnds j).2
    have hlt := strictMono_mark (betaEnds_lt j)
    have hi := mark_nonneg i.castSucc
    have ha := mark_nonneg (betaEnds j).1
    have hb := mark_nonneg (betaEnds j).2
    have hab : mark (betaEnds j).1 * mark (betaEnds j).2 < 1 := by
      obtain ⟨m0, m1, -, m3, m4⟩ := mark_eq
      fin_cases j
      · show mark 0 * mark 4 < 1
        rw [m0, m4]; norm_num
      · show mark 1 * mark 3 < 1
        rw [m1, m3]; norm_num
    have key : ((starRingEnd ℂ) (-(tip i.castSucc / 2)) *
        ((tip (betaEnds j).1 - tip (betaEnds j).2) / 2)).im =
        -((mark (betaEnds j).2 - mark (betaEnds j).1) * (mark i.castSucc *
          (mark (betaEnds j).1 + mark (betaEnds j).2) +
            (1 - mark (betaEnds j).1 * mark (betaEnds j).2))) /
          (4 * ((1 + mark i.castSucc ^ 2) * (1 + mark (betaEnds j).1 ^ 2) *
            (1 + mark (betaEnds j).2 ^ 2))) := by
      rw [mul_im, conj_re, conj_im, neg_re, neg_im, div_ofNat_re, div_ofNat_im, div_ofNat_re,
        div_ofNat_im, sub_re, sub_im, hi1, hi2, ha1, ha2, hb1, hb2]
      field_simp
      ring
    rw [key]
    exact (div_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos (sub_pos.2 hlt) (add_pos_of_nonneg_of_pos
      (mul_nonneg hi (add_nonneg ha hb)) (sub_pos.2 hab)))) (by positivity)).ne
  · obtain ⟨x, hx, e⟩ := (mem_arc_iff hy).1 ⟨s, rfl⟩
    rw [e] at hq
    obtain ⟨hi1, hi2⟩ := tip_re_im i.castSucc
    have hre := congrArg re hq
    have him := congrArg im hq
    simp only [add_re, add_im, mul_re, mul_im, one_re, one_im, I_re, I_im, ofReal_re, ofReal_im,
      hi1, hi2, zero_re, zero_im] at hre him
    have hi := mark_nonneg i.castSucc
    have h0 : (0 : ℝ) ≤ x * (mark i.castSucc / (1 + mark i.castSucc ^ 2)) :=
      mul_nonneg hx.1 (by positivity)
    have h1 : (0 : ℝ) ≤ x * (1 / (1 + mark i.castSucc ^ 2)) := mul_nonneg hx.1 (by positivity)
    linarith

end BorderedFloer.GenusTwo

end
