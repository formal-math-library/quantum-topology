/-
The value of the cocycle of the six cores on the parallels of the cores at the node.
-/
import Canon.Lemmas.Clasper.ParallelArcs

/-!
# The parallels at the node

The cocycle of `Clasper.exists_isCocycleOn_coreComplement` is trivial on the parallel of each
core at the node: the parallel passes under the leaf of its slot and twice under the core of the
slot before it, and the three letters multiply to `1`.

## Main results

* `Clasper.slotRot_mem_patchSet`, `Clasper.segOn_patch`: membership of a region in the
  coordinates of a slot, and the value on a segment inside a region.
* `Clasper.segOn_nodeParallel`: the value on the parallel of a core at the node is `1`.
-/

open Set
open scoped Real

noncomputable section

namespace Clasper

/-- The levels in the coordinates of a slot. -/
theorem wallLevel_add_slotRot (k n : Fin 3) (b : Bool) (q : ℝ × ℂ) :
    wallLevel (k + n, b) (slotRot k q) = wallLevel (n, b) q := by
  rw [wallLevel_slotRot]
  simp

/-- The level at the node of the slot `0`. -/
theorem wallLevel_zero_false (q : ℝ × ℂ) : wallLevel (0, false) q = coreLevel q := by
  rw [wallLevel_false, neg_zero, slotRot_zero]

/-- The level at the leaf of the slot `0`. -/
theorem wallLevel_zero_true (q : ℝ × ℂ) :
    wallLevel (0, true) q = coreLevel (stdFlip false q) := by
  rw [wallLevel_true, neg_zero, slotRot_zero]

/-- The sides in the coordinates of a slot. -/
theorem side_add_slotRot (k n : Fin 3) (b : Bool) (q : ℝ × ℂ) :
    side (k + n, b) (slotRot k q) = side (n, b) q := by
  unfold side
  rw [wallLevel_add_slotRot]

/-- The side of the core of the slot itself, in its coordinates. -/
theorem side_self_slotRot (k : Fin 3) (b : Bool) (q : ℝ × ℂ) :
    side (k, b) (slotRot k q) = side (0, b) q := by
  rw [← side_add_slotRot k 0, add_zero]

/-- Membership of a region for a point given in the coordinates of a slot: the conditions on the
levels in these coordinates, with the walls of the region counted from that slot. -/
theorem slotRot_mem_patchSet {k : Fin 3} {i : Patch} {q : ℝ × ℂ}
    (hu : ∀ n b, (k + n, b) ∈ i.support → IsUnder (n, b) q)
    (hw : ∀ n b, (k + n, b) ∉ i.support → ¬ OnWall (n, b) q) (hg : i.Guard (slotRot k q)) :
    slotRot k q ∈ patchSet i := by
  have e : ∀ x : Fin 3 × Bool, x = (k + (x.1 - k), x.2) := fun x => by simp
  refine ⟨fun x hx => ?_, fun x hx => ?_, hg⟩
  · rw [e x] at hx ⊢
    unfold IsUnder
    rw [wallLevel_add_slotRot]
    exact hu _ _ hx
  · rw [e x] at hx ⊢
    unfold OnWall
    rw [wallLevel_add_slotRot]
    exact hw _ _ hx

/-- A point off the cylinder of a core is not on its wall. -/
theorem not_onWall_of_re_ne_zero {x : Fin 3 × Bool} {p : ℝ × ℂ} (h : (wallLevel x p).re ≠ 0) :
    ¬ OnWall x p := fun h' => h h'.1

/-- Above a core where the cylinder is met there is no wall. -/
theorem not_onWall_of_im_pos {x : Fin 3 × Bool} {p : ℝ × ℂ}
    (h : (wallLevel x p).re = 0 → 0 < (wallLevel x p).im) : ¬ OnWall x p := fun h' =>
  absurd (h h'.1) (not_lt.2 h'.2)

/-- Below a core where the cylinder is met, a point is under the core. -/
theorem isUnder_of_im_neg {x : Fin 3 × Bool} {p : ℝ × ℂ}
    (h : (wallLevel x p).re = 0 → (wallLevel x p).im < 0) : IsUnder x p :=
  (eq_or_ne (wallLevel x p).re 0).elim (fun he => Or.inr (h he)) Or.inl

variable {Ψ : ∀ a b : ℝ × ℂ, Path a b → Equiv.Perm (Fin 5)}

/-- The value on a segment inside a region. -/
theorem segOn_patch (hP : ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ patchSet i) →
      Ψ _ _ γ = (patchValue i a)⁻¹ * patchValue i b)
    {F : ℝ → ℝ × ℂ} {a b : ℝ} (i : Patch) (hF : ContinuousOn F (uIcc a b))
    (hm : MapsTo F (uIcc a b) (patchSet i)) :
    VanKampen.segOn Ψ F a b = (patchValue i (F a))⁻¹ * patchValue i (F b) :=
  VanKampen.segOn_eq_increment (fun γ h => hP i γ h) hF hm

private theorem slots : ∀ k n : Fin 3, k + 2 = k - 1 ∧ k + 1 = k + 2 - 1 ∧
    ((k + n = k - 1) ↔ n = 2) := by
  decide

/-- **The parallel of a core at the node.**  The cocycle is trivial on it. -/
theorem segOn_nodeParallel (hΨ : VanKampen.IsCocycleOn {p | ∀ x, wallLevel x p ≠ 0} Ψ)
    (hP : ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ patchSet i) →
      Ψ _ _ γ = (patchValue i a)⁻¹ * patchValue i b) (k : Fin 3)
    (hFU : ∀ t, ∀ x, wallLevel x (slotRot k (stdTube (t, 1))) ≠ 0) :
    VanKampen.segOn Ψ (fun t => slotRot k (stdTube (t, 1))) 0 (2 * π) = 1 := by
  have hp := Real.pi_pos
  set F : ℝ → ℝ × ℂ := fun t => slotRot k (stdTube (t, 1)) with hFdef
  have hF : Continuous F :=
    (contDiff_slotRot k).continuous.comp
      (contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const))
  have hch : ∀ x y z, VanKampen.segOn Ψ F x y * VanKampen.segOn Ψ F y z =
      VanKampen.segOn Ψ F x z := fun x y z =>
    hΨ.segOn_mul_segOn ordConnected_univ hF.continuousOn (fun t _ => hFU t) trivial trivial
      trivial
  -- the core of the slot itself and the leaves of the other slots are never met
  have hself : ∀ t, (wallLevel (0, false) (stdTube (t, 1))).re ≠ 0 := fun t => by
    rw [wallLevel_zero_false, re_coreLevel_parallel]
    norm_num
  have hflip : ∀ t, wallLevel (0, true) (stdTube (t, 1)) =
      coreLevel (stdFlip false (stdTube (t, 1))) := fun t => wallLevel_zero_true _
  -- the arcs which meet no wall
  have hfree : ∀ t, ¬ OnWall (0, true) (stdTube (t, 1)) → ¬ OnWall (1, false) (stdTube (t, 1)) →
      ¬ OnWall (2, false) (stdTube (t, 1)) → F t ∈ patchSet .free := by
    intro t h0 h1 h2
    refine slotRot_mem_patchSet (fun n b h => by simp [Patch.support] at h) (fun n b _ => ?_)
      trivial
    fin_cases n <;> cases b
    exacts [not_onWall_of_re_ne_zero (hself t), h0, h1,
      not_onWall_of_re_ne_zero (re_leafLevel_pos (by decide) t).ne', h2,
      not_onWall_of_re_ne_zero (re_leafLevel_pos (by decide) t).ne']
  have hpos : ∀ {t : ℝ}, Real.cos t ≤ 1 / 2 → ¬ OnWall (0, true) (stdTube (t, 1)) := fun h =>
    not_onWall_of_re_ne_zero (by rw [hflip]; exact (re_flipLevel_pos h).ne')
  -- the first arc: under the leaf
  have v1 : VanKampen.segOn Ψ F 0 (π / 3) = (arcLetter k)⁻¹ := by
    rw [segOn_patch hP (.wall (k, true)) hF.continuousOn ?_]
    · have e0 : side (k, true) (F 0) = true := by
        rw [side_self_slotRot]
        refine side_of_neg ?_
        rw [hflip]
        exact re_flipLevel_neg Real.cos_zero
      have e1 : side (k, true) (F (π / 3)) = false := by
        rw [side_self_slotRot]
        refine side_of_nonneg ?_
        rw [hflip]
        exact (re_flipLevel_pos Real.cos_pi_div_three.le).le
      simp only [patchValue, e0, e1, cond_true, cond_false, mul_one]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_one ht
      refine slotRot_mem_patchSet (fun n b h => ?_) (fun n b h => ?_) trivial
      · simp [Patch.support] at h
        obtain ⟨rfl, rfl⟩ := h
        refine isUnder_of_im_neg ?_
        rw [hflip]
        exact im_flipLevel_neg hc hs
      · fin_cases n <;> cases b
        exacts [not_onWall_of_re_ne_zero (hself t), absurd (by simp [Patch.support]) h,
          not_onWall_of_re_ne_zero (re_levelNext_pos (Or.inr hc)).ne',
          not_onWall_of_re_ne_zero (re_leafLevel_pos (by decide) t).ne',
          not_onWall_of_re_ne_zero (re_levelPrev_pos (Or.inr hc)).ne',
          not_onWall_of_re_ne_zero (re_leafLevel_pos (by decide) t).ne']
  -- the second arc: over the next core
  have v2 : VanKampen.segOn Ψ F (π / 3) (2 * π / 3) = 1 := by
    rw [segOn_patch hP .free hF.continuousOn ?_]
    · simp [patchValue]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_two ht
      exact hfree t (hpos (abs_le.1 hc).2)
        (not_onWall_of_im_pos (im_levelNext_pos (Or.inl ⟨hc, hs⟩)))
        (not_onWall_of_re_ne_zero (re_levelPrev_pos (Or.inl ⟨hs, (abs_le.1 hc).1⟩)).ne')
  -- the third arc: under the previous core, inside the circle before it
  have hprev : ∀ {t}, ((|Real.cos t| ≤ 1 / 2 ∧ Real.sin t ≤ 0) ∨
      (Real.cos t ≤ -(1 / 2) ∧ 0 ≤ Real.sin t)) → Real.cos t ≤ 1 / 2 →
      (wallLevel (1, false) (stdTube (t, 1))).re ≠ 0 →
      F t ∈ patchSet (.wall (k + 2, false)) := by
    intro t hts hc h1
    refine slotRot_mem_patchSet (fun n b h => ?_) (fun n b h => ?_) ?_
    · simp [Patch.support] at h
      obtain ⟨rfl, rfl⟩ := h
      exact isUnder_of_im_neg (im_levelPrev_neg hts)
    · fin_cases n <;> cases b
      exacts [not_onWall_of_re_ne_zero (hself t), hpos hc, not_onWall_of_re_ne_zero h1,
        not_onWall_of_re_ne_zero (re_leafLevel_pos (by decide) t).ne',
        absurd (by simp [Patch.support]) h,
        not_onWall_of_re_ne_zero (re_leafLevel_pos (by decide) t).ne']
    · show (wallLevel (k + 2 - 1, false) (slotRot k (stdTube (t, 1)))).re ≠ 0
      rw [← (slots k k).2.1, wallLevel_add_slotRot]
      exact h1
  have hletter : ∀ t, side (k + 2 - 1, false) (F t) = side (1, false) (stdTube (t, 1)) := fun
      t => by
    rw [← (slots k k).2.1, side_add_slotRot]
  have v3 : VanKampen.segOn Ψ F (2 * π / 3) π = underLetter (k + 2) := by
    rw [segOn_patch hP (.wall (k + 2, false)) hF.continuousOn ?_]
    · obtain ⟨ha, ha'⟩ := cos_sin_arc_three (t := 2 * π / 3) ⟨le_rfl, by linarith⟩
      obtain ⟨ha2, -⟩ := cos_sin_arc_two (t := 2 * π / 3) ⟨by linarith, le_rfl⟩
      have e0 : side (k + 2, false) (F (2 * π / 3)) = false := by
        rw [side_add_slotRot]
        exact side_of_nonneg (re_levelPrev_pos (Or.inl ⟨ha', (abs_le.1 ha2).1⟩)).le
      have e1 : side (k + 2, false) (F π) = true := by
        rw [side_add_slotRot]
        exact side_of_neg (re_levelPrev_neg (by rw [Real.cos_pi]; norm_num) Real.sin_pi.le)
      have e2 : side (k + 2 - 1, false) (F π) = true := by
        rw [hletter]
        exact side_of_neg (re_levelNext_neg (by rw [Real.cos_pi]; norm_num) Real.sin_pi.ge)
      simp only [patchValue, nodeLetter, e0, e1, e2, cond_true, cond_false, inv_one, one_mul]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_three ht
      exact hprev (Or.inr ⟨hc, hs⟩) (by linarith) (re_levelNext_neg hc hs).ne
  -- the fourth arc: over the next core
  have v4 : VanKampen.segOn Ψ F π (4 * π / 3) = 1 := by
    rw [segOn_patch hP .free hF.continuousOn ?_]
    · simp [patchValue]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_four ht
      exact hfree t (hpos (by linarith))
        (not_onWall_of_im_pos (im_levelNext_pos (Or.inr ⟨hc, hs⟩)))
        (not_onWall_of_re_ne_zero (re_levelPrev_neg hc hs).ne)
  -- the fifth arc: under the previous core, outside the circle before it
  have v5 : VanKampen.segOn Ψ F (4 * π / 3) (5 * π / 3) = (arcLetter (k + 2))⁻¹ := by
    rw [segOn_patch hP (.wall (k + 2, false)) hF.continuousOn ?_]
    · obtain ⟨hb, hb'⟩ := cos_sin_arc_four (t := 4 * π / 3) ⟨by linarith, le_rfl⟩
      obtain ⟨hb2, -⟩ := cos_sin_arc_five (t := 4 * π / 3) ⟨le_rfl, by linarith⟩
      obtain ⟨hd, -⟩ := cos_sin_arc_six (t := 5 * π / 3) ⟨le_rfl, by linarith⟩
      have e0 : side (k + 2, false) (F (4 * π / 3)) = true := by
        rw [side_add_slotRot]
        exact side_of_neg (re_levelPrev_neg hb hb')
      have e1 : side (k + 2, false) (F (5 * π / 3)) = false := by
        rw [side_add_slotRot]
        exact side_of_nonneg (re_levelPrev_pos (Or.inr hd)).le
      have e2 : side (k + 2 - 1, false) (F (4 * π / 3)) = false := by
        rw [hletter]
        exact side_of_nonneg (re_levelNext_pos (Or.inl ⟨hb', (abs_le.1 hb2).1⟩)).le
      simp only [patchValue, nodeLetter, e0, e1, e2, cond_true, cond_false, mul_one]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_five ht
      exact hprev (Or.inl ⟨hc, hs⟩) (abs_le.1 hc).2
        (re_levelNext_pos (Or.inl ⟨hs, (abs_le.1 hc).1⟩)).ne'
  -- the sixth arc: over the leaf
  have v6 : VanKampen.segOn Ψ F (5 * π / 3) (2 * π) = 1 := by
    rw [segOn_patch hP .free hF.continuousOn ?_]
    · simp [patchValue]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_six ht
      exact hfree t (not_onWall_of_im_pos (by rw [hflip]; exact im_flipLevel_pos hc hs))
        (not_onWall_of_re_ne_zero (re_levelNext_pos (Or.inr hc)).ne')
        (not_onWall_of_re_ne_zero (re_levelPrev_pos (Or.inr hc)).ne')
  rw [← hch 0 (5 * π / 3) (2 * π), ← hch 0 (4 * π / 3) (5 * π / 3), ← hch 0 π (4 * π / 3),
    ← hch 0 (2 * π / 3) π, ← hch 0 (π / 3) (2 * π / 3), v1, v2, v3, v4, v5, v6, mul_one, mul_one,
    mul_one, (slots k k).1]
  exact letter_parallel k

end Clasper
