/-
The segments of a drawn closure and the velocities of their lifts.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.ClosureLift
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.RoundedCorners
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebPieces

/-!
# The segments of a drawn closure

Seen along the braid, the segments of the rows and of both ends of the bottom run forwards no
steeper than the diagonal; the other three segments of each closing rectangle run up, backwards and
down.  So a corner lies between two segments that run forwards, or is one of the four corners of a
rectangle.

## Main results

* `FloerLinks.Sweep.vel_seg`: the velocities.
* `FloerLinks.Sweep.exists_pred_seg`: the segment before.
* `FloerLinks.Sweep.tail_seg_bounds`: where the corners lie.
* `FloerLinks.Sweep.exists_crossing_centre`: the points of the crossings.
-/

noncomputable section

open Set AffineMap GlFoam GlFoam.BraidDrawing FoamCat Knot
open FloerLinks.SphereLoops
open scoped ContDiff

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n r : ℕ} {w : List (Fin (r - 1) × Bool)} {P : Fin n → ℝ → Space}
  {comp : Fin (diagram w).numEdges → Fin n} {lo hi : Fin (diagram w).numEdges → ℝ}

/-- The velocities of the five kinds of segments. -/
theorem vel_seg (hL : Lifts (diagram w) P comp lo hi) (j : Fin (turn w)) (p : Fin r) :
    ((j.1 ≤ 2 * w.length ∨ j.1 = 2 * w.length + 4) →
      spaceVel P comp lo hi (seg w j p) 1 < 0 ∧
        |spaceVel P comp lo hi (seg w j p) 0| ≤ -spaceVel P comp lo hi (seg w j p) 1) ∧
    (j.1 = 2 * w.length + 1 →
      0 < spaceVel P comp lo hi (seg w j p) 0 ∧ spaceVel P comp lo hi (seg w j p) 1 = 0) ∧
    (j.1 = 2 * w.length + 2 →
      spaceVel P comp lo hi (seg w j p) 0 = 0 ∧ 0 < spaceVel P comp lo hi (seg w j p) 1) ∧
    (j.1 = 2 * w.length + 3 →
      spaceVel P comp lo hi (seg w j p) 0 < 0 ∧ spaceVel P comp lo hi (seg w j p) 1 = 0) := by
  set e := seg w j p with he
  have hlen : 0 < (hi e - lo e)⁻¹ := inv_pos.2 (sub_pos.2 (hL.lt e))
  have hv := hL.planeProj_spaceVel e
  have h0 : spaceVel P comp lo hi e 0 =
      (hi e - lo e)⁻¹ * ((node w (next w j) (shift w j p)).1 - (node w j p).1) := by
    have := congrArg Prod.fst hv
    simpa [planeProj, planeVel, he, tail_seg, head_seg] using this
  have h1 : spaceVel P comp lo hi e 1 =
      (hi e - lo e)⁻¹ * ((node w (next w j) (shift w j p)).2 - (node w j p).2) := by
    have := congrArg Prod.snd hv
    simpa [planeProj, planeVel, he, tail_seg, head_seg] using this
  have hp : (p.1 : ℝ) + 1 ≤ r := by exact_mod_cast p.isLt
  have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · have key : (node w (next w j) (shift w j p)).2 - (node w j p).2 < 0 ∧
        |(node w (next w j) (shift w j p)).1 - (node w j p).1| ≤
          -((node w (next w j) (shift w j p)).2 - (node w j p).2) := by
      rcases Nat.lt_or_ge j.1 (2 * w.length) with hr | hr
      · obtain ⟨ht, hh⟩ := ends_of_row w (e := (j, p)) hr
        simp only [BraidDrawing.tail, BraidDrawing.head] at ht hh
        rw [ht, hh]
        refine ⟨by linarith, ?_⟩
        rcases shift_eq w j.1 p with ⟨c, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩ | ⟨h, -⟩ <;> simp [*]
      · have hs : shift w j.1 p = p := shift_eq_self w (fun c => by have := c.isLt; omega) p
        rcases hj with hj | hj
        · have hj' : j.1 = 2 * w.length := le_antisymm hj hr
          have hn : (next w j).1 = 2 * w.length + 1 := by rw [next_val w (by omega)]; omega
          rw [hn, hs, hj', node_corner₁, node_of_le w le_rfl]
          push_cast
          refine ⟨by linarith, ?_⟩
          rw [sub_self, abs_zero]
          linarith
        · rw [next_last w hj, hs, hj, node_corner₄, node_of_le w (Nat.zero_le _)]
          push_cast
          refine ⟨by linarith, ?_⟩
          rw [sub_self, abs_zero]
          linarith
    rw [h0, h1, abs_mul, abs_of_pos hlen, ← mul_neg]
    exact ⟨mul_neg_of_pos_of_neg hlen key.1, mul_le_mul_of_nonneg_left key.2 hlen.le⟩
  all_goals
    have hs : shift w j.1 p = p := shift_eq_self w (fun c => by have := c.isLt; omega) p
  · have hn : (next w j).1 = 2 * w.length + 2 := by rw [next_val w (by omega)]; omega
    rw [h0, h1, hn, hs, hj, node_corner₁, node_corner₂]
    exact ⟨mul_pos hlen (by simp only; linarith), by simp⟩
  · have hn : (next w j).1 = 2 * w.length + 3 := by rw [next_val w (by omega)]; omega
    rw [h0, h1, hn, hs, hj, node_corner₂, node_corner₃]
    exact ⟨by simp, mul_pos hlen (by simp only; linarith)⟩
  · have hn : (next w j).1 = 2 * w.length + 4 := by rw [next_val w (by omega)]; omega
    rw [h0, h1, hn, hs, hj, node_corner₃, node_corner₄]
    exact ⟨mul_neg_of_pos_of_neg hlen (by simp only; linarith), by simp⟩

/-- The segment before a segment. -/
theorem exists_pred_seg (j : Fin (turn w)) (p : Fin r) :
    ∃ j' q, (diagram w).succEdge.symm (seg w j p) = seg w j' q ∧
      (0 < j.1 → j'.1 + 1 = j.1) ∧ (j.1 = 0 → j'.1 = 2 * w.length + 4) ∧
      (2 * w.length < j.1 → q = p) := by
  obtain ⟨j', q, hjq⟩ := exists_seg w ((diagram w).succEdge.symm (seg w j p))
  have hfol : (diagram w).Follows (seg w j' q) (seg w j p) := by
    rw [DrawnDiagram.follows_iff, hjq]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨hjj, hpq⟩ := seg_inj w ((follows_seg_iff w).1 hfol)
  have hv : j.1 = if j'.1 + 1 = turn w then 0 else j'.1 + 1 := congrArg Fin.val hjj
  have := j'.isLt
  simp only [turn] at hv this
  refine ⟨j', q, hjq.symm, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · split_ifs at hv <;> omega
  · split_ifs at hv <;> omega
  · rw [hpq, shift_eq_self w (fun c => ?_)]
    have := c.isLt
    split_ifs at hv <;> omega

/-- The corners lie in the box of the closure, below its top but for the two upper corners of the
outermost rectangle. -/
theorem tail_seg_bounds (j : Fin (turn w)) (p : Fin r) :
    (0 ≤ (node w j p).1 ∧ (node w j p).1 ≤ 2 * r) ∧
    (-(2 * (w.length : ℝ)) - r ≤ (node w j p).2 ∧ (node w j p).2 ≤ r) ∧
    (p.1 = 0 ∧ (j.1 = 2 * w.length + 2 ∨ j.1 = 2 * w.length + 3) ∨
      (node w j p).1 ≤ 2 * (r : ℝ) - 1) := by
  have hp : (p.1 : ℝ) + 1 ≤ r := by exact_mod_cast p.isLt
  have hp0 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hj := j.isLt
  simp only [turn] at hj
  have hzero : p.1 = 0 ∨ (1 : ℝ) ≤ p.1 := by
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · exact .inl h
    · exact .inr (by exact_mod_cast h)
  rcases Nat.lt_or_ge (2 * w.length) j.1 with hr | hr
  · rcases (by omega : j.1 = 2 * w.length + 1 ∨ j.1 = 2 * w.length + 2 ∨ j.1 = 2 * w.length + 3 ∨
      j.1 = 2 * w.length + 4) with h | h | h | h
    · rw [h, node_corner₁]
      exact ⟨⟨hp0, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
        .inr (by simp only; linarith)⟩
    · rw [h, node_corner₂]
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩,
        ⟨by simp only; linarith, by simp only; linarith⟩,
        hzero.imp (fun h0 => ⟨h0, .inl rfl⟩) (fun h1 => by simp only; linarith)⟩
    · rw [h, node_corner₃]
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩,
        ⟨by simp only; linarith, by simp only; linarith⟩,
        hzero.imp (fun h0 => ⟨h0, .inr rfl⟩) (fun h1 => by simp only; linarith)⟩
    · rw [h, node_corner₄]
      exact ⟨⟨hp0, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
        .inr (by simp only; linarith)⟩
  · rw [node_of_le w hr]
    have hjr : (j.1 : ℝ) ≤ 2 * w.length := by exact_mod_cast hr
    have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
    exact ⟨⟨hp0, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
      .inr (by simp only; linarith)⟩

/-- A corner is half a unit from the place of a crossing. -/
theorem dist_tail_crossing (e : Fin (diagram w).numEdges) (p : ℕ) (y : ℝ) :
    1 / 2 ≤ dist ((p : ℝ) + 1 / 2, y) ((diagram w).tail e) := by
  obtain ⟨j, q, rfl⟩ := exists_seg w e
  rw [tail_seg, Prod.dist_eq]
  refine le_trans ?_ (le_max_left _ _)
  rw [Real.dist_eq]
  show (1 / 2 : ℝ) ≤ |(p : ℝ) + 1 / 2 - (((nodeInt w j q).1 : ℤ) : ℝ)|
  rcases le_or_gt (nodeInt w j q).1 (p : ℤ) with h | h
  · have h' : (((nodeInt w j q).1 : ℤ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have h' : (p : ℝ) + 1 ≤ (((nodeInt w j q).1 : ℤ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

/-- The segments of a crossing meet in their middles. -/
theorem exists_crossing_centre (c : Fin w.length) :
    Placement.IsCrossPoint (diagram w) c
        (((w.get c).1.1 : ℝ) + 1 / 2, -(2 * ((c : ℕ) : ℝ) + 1 / 2)) ∧
      lineMap ((diagram w).tail ((diagram w).overEdge c))
          ((diagram w).head ((diagram w).overEdge c))
          (1 / 2 : ℝ) = (((w.get c).1.1 : ℝ) + 1 / 2, -(2 * ((c : ℕ) : ℝ) + 1 / 2)) ∧
      lineMap ((diagram w).tail ((diagram w).underEdge c))
          ((diagram w).head ((diagram w).underEdge c)) (1 / 2 : ℝ) =
        (((w.get c).1.1 : ℝ) + 1 / 2, -(2 * ((c : ℕ) : ℝ) + 1 / 2)) := by
  set x : ℝ × ℝ := (((w.get c).1.1 : ℝ) + 1 / 2, -(2 * ((c : ℕ) : ℝ) + 1 / 2))
  obtain ⟨a, b⟩ := ends_fromLeft w c
  obtain ⟨a', b'⟩ := ends_fromRight w c
  have hmid : ∀ e : Edge w, (e = fromLeft w c ∨ e = fromRight w c) →
      lineMap ((diagram w).tail (finProdFinEquiv e)) ((diagram w).head (finProdFinEquiv e))
        (1 / 2 : ℝ) = x := by
    rintro e (rfl | rfl) <;>
      simp only [diagram, Equiv.symm_apply_apply, a, b, a', b', lineMap_apply_module, x] <;>
      refine Prod.ext ?_ ?_ <;> simp <;> ring
  have ho : BraidDrawing.over w c = fromLeft w c ∨ BraidDrawing.over w c = fromRight w c := by
    rcases over_under w c with h | h <;> simp [h.1]
  have hu : under w c = fromLeft w c ∨ under w c = fromRight w c := by
    rcases over_under w c with h | h <;> simp [h.2]
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨⟨by rw [segment_eq_image_lineMap]; exact ⟨_, hh, hmid _ ho⟩,
    by rw [segment_eq_image_lineMap]; exact ⟨_, hh, hmid _ hu⟩⟩, hmid _ ho, hmid _ hu⟩

end FloerLinks.Sweep

end
