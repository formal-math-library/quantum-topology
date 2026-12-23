import Canon.Bridge.Proofs.ShadowStateSum.Picture.Link
import Canon.Bridge.Proofs.ShadowStateSum.Picture.Stars

/-!
# A row of blocks with directions on each pair

The arcs of blocks along a row leave upright along the strands of their sides and are run in the
directions chosen there, so they continue along the legs, and their ribbon tubes become the tubes
of the strands.

## Main definitions

* `Canon.ShadowRow.IsBlockRow.rowArcs`: the arcs of the row.

## Main results

* `Canon.ShadowRow.IsBlockRow.blockPoint_meet`,
  `Canon.ShadowRow.IsBlockRow.exists_blockPoint_eq`.
-/

open Set Real Metric Function Topology Filter
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Canon.ShadowRow

open ChainMail CraneYetter Link Link.IsOpenTubeFamily

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ] {ν : Type*} {place : ν → ℕ} {B : ν → BlockArcs}
  {L L' : List (σ × Bool)} {dir : σ → Fin 4 → Bool} {side : ν → Fin 5 → σ × Bool}

/-- The tubes of blocks at different places are apart, those of one block meet only at one point. -/
theorem IsBlockRow.blockPoint_meet (R : IsBlockRow L L' dir place B side) {z z' : ν × Fin 10}
    {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 2) (ht : t ∈ Ioo (-1 : ℝ) 2) {e e' : ℂ} (he : ‖e‖ ≤ 3 / 2)
    (he' : ‖e'‖ ≤ 3 / 2) (h : blockPoint place B z s e = blockPoint place B z' t e') :
    z = z' ∧ s = t ∧ e = e' := by
  obtain ⟨ξ, a⟩ := z
  obtain ⟨η, b⟩ := z'
  obtain ⟨x0, x1⟩ := (arc_bounds (B ξ) a hs).1
  obtain ⟨y0, y1⟩ := (arc_bounds (B η) b ht).1
  obtain ⟨p0, p1⟩ := abs_le.1 (abs_ribbonTube_sub_le_of_le ((B ξ).arc a) s he 0)
  obtain ⟨q0, q1⟩ := abs_le.1 (abs_ribbonTube_sub_le_of_le ((B η).arc b) t he' 0)
  obtain rfl : ξ = η := R.injective_place (by
    have h0 := congrArg (fun p : E => p 0) h
    simp [blockPoint, blockShift] at h0
    rcases lt_trichotomy (place ξ) (place η) with c | c | c
    · have : (place ξ : ℝ) + 1 ≤ place η := by exact_mod_cast c
      linarith
    · exact c
    · have : (place η : ℝ) + 1 ≤ place ξ := by exact_mod_cast c
      linarith)
  obtain ⟨rfl, hp⟩ := (B ξ).ribbonTube_inj a b _ _ he he' (add_left_cancel h)
  exact ⟨rfl, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- Above its block the tube of an arc is that of its strand. -/
theorem IsBlockRow.blockPoint_eq_strandPoint (R : IsBlockRow L L' dir place B side) (z : ν × Fin 10)
    {s : ℝ} (e : ℂ) :
    (s ∈ Ioo (-1 : ℝ) 0 → blockPoint place B z s e = strandPoint L L' dir
        (blockEnd B side z false).1 (blockEnd B side z false).2 (45 / 2 - s) e) ∧
      (s ∈ Ioo (1 : ℝ) 2 → blockPoint place B z s e = strandPoint L L' dir
        (blockEnd B side z true).1 (blockEnd B side z true).2 (43 / 2 + s) e) := by
  obtain ⟨ξ, a⟩ := z
  have h25 := twentyFive_le_stepStart L'.length
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [blockPoint, ((B ξ).ribbonTube_eq a s e).1 hs.2.le, strandPoint_eq,
      sideCurve_of_le _ (by simp; linarith [hs.1]), rowLeg_of_le _ (by simp; linarith [hs.1])]
    simp only [blockEnd, R.pairDir_endAt, R.idxOf_side]
    ext i
    fin_cases i <;> simp [blockShift]
    ring
  · rw [blockPoint, ((B ξ).ribbonTube_eq a s e).2 hs.1.le, strandPoint_eq,
      sideCurve_of_le _ (by simp; linarith [hs.2]), rowLeg_of_le _ (by simp; linarith [hs.2])]
    simp only [blockEnd, R.pairDir_endAt, R.idxOf_side]
    ext i
    fin_cases i <;> simp [blockShift] <;> ring

/-- Low on a side the tube of a strand is that of an arc above its block. -/
theorem IsBlockRow.exists_blockPoint_eq (R : IsBlockRow L L' dir place B side) (x : σ × Bool)
    (m : Fin 4) {h : ℝ} (hh : h ∈ Ioo (45 / 2) (47 / 2 : ℝ)) :
    ∃ z, ∃ s ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 1 2, ∀ e,
      strandPoint L L' dir x m h e = blockPoint place B z s e := by
  obtain ⟨ξ, k, rfl⟩ := R.exists_side x
  obtain ⟨⟨a, c⟩, hac⟩ := (B ξ).bijective_endAt.2 (k, m)
  have hend : blockEnd B side (ξ, a) c = (side ξ k, m) := by
    simp only at hac
    simp [blockEnd, hac]
  cases c
  · refine ⟨(ξ, a), 45 / 2 - h, .inl ⟨by linarith [hh.2], by linarith [hh.1]⟩, fun e => ?_⟩
    rw [(R.blockPoint_eq_strandPoint (ξ, a) e).1
      ⟨by linarith [hh.2], by linarith [hh.1]⟩, hend, sub_sub_cancel]
  · refine ⟨(ξ, a), h - 43 / 2, .inr ⟨by linarith [hh.1], by linarith [hh.2]⟩, fun e => ?_⟩
    rw [(R.blockPoint_eq_strandPoint (ξ, a) e).2
      ⟨by linarith [hh.1], by linarith [hh.2]⟩, hend, add_sub_cancel]

/-- The arcs of a row of blocks, continued along the strands of the sides. -/
def IsBlockRow.rowArcs (R : IsBlockRow L L' dir place B side) :
    RowArcs L L' dir (ν × Fin 10) where
  arc z s := blockShift (place z.1) + (B z.1).arc z.2 s
  left z := blockEnd B side z false
  right z := blockEnd B side z true
  forward _ := true
  contDiff z := contDiff_const.add ((B z.1).contDiff_arc z.2)
  deriv_ne_zero z s e := by
    rw [deriv_const_add] at e
    rcases (B z.1).shadow_regular z.2 s with h | h <;> simp [e] at h
  eq_left z s hs := by
    rw [← blockPoint_zero, (R.blockPoint_eq_strandPoint z 0).1 hs,
      strandPoint_zero_of_le _ _ (by linarith [hs.1])]
  eq_right z s hs := by
    rw [← blockPoint_zero, (R.blockPoint_eq_strandPoint z 0).2 hs,
      strandPoint_zero_of_le _ _ (by linarith [hs.2])]
  forward_left z := by simp [blockEnd, R.pairDir_endAt]
  forward_right z := by simp [blockEnd, R.pairDir_endAt]
  apply_one_le z s hs := by
    simpa [blockShift] using ((B z.1).arc_mem z.2 s hs).2.1.2
  middle_inj z z' s hs t ht e := by
    have := R.blockPoint_meet (z := z) (z' := z') (s := s) (t := t) (e := 0) (e' := 0)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by norm_num) (by norm_num) (by rwa [blockPoint_zero, blockPoint_zero])
    exact ⟨this.1, this.2.1⟩
  exists_end w := by
    obtain ⟨ξ, k, hk⟩ := R.exists_side w.1
    obtain ⟨⟨a, c⟩, hac⟩ := (B ξ).bijective_endAt.2 (k, w.2)
    simp only at hac
    exact ⟨(ξ, a), by cases c <;> simp [blockEnd, hac, hk]⟩

end Canon.ShadowRow

end
