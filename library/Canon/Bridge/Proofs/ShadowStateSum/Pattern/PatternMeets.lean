/-
The crossings of the shadows of a block given by a pattern.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.BlockPattern

/-!
# Where the shadows of a pattern cross

An arc with an end between those of a shallower one crosses it exactly once, with its upright part
through the course of the other.  So the sense of a crossing is given by the side to which the
shallower arc goes and the end of the deeper, and the order of the crossings along an upright part
by depths.

## Main results

* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.exists_meet_eq`: each crossing occurs;
* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.exists_crossing_arc`,
  `exists_between_of_groundPoint_arc`: the crossings of the arcs;
* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.Meet.unique`: and occurs once;
* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.Meet.planeCross_pos_iff`: its sense;
* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.Meet.lt_of_upright`: the order along an
  upright part.
-/

open Set
open Canon.CraneYetter
open Canon (groundPoint)

noncomputable section

namespace Geometry.SimplicialComplex.ShadowPicture.BlockPattern

variable {P : BlockPattern} {i j k : Fin 10} {e e' : Bool} {t t' u u' : ℝ}

/-- At a crossing the deeper arc is upright over its end. -/
theorem Meet.deep (h : P.Meet i j e t t') :
    (P.staple j).posX t' = slotPlace (P.endAt j e) ∧ (P.staple j).velX t' = 0 ∧
      (P.staple j).velY t' = (if e then 1 else -1) ∧
      (P.staple j).posY t' = (if e then 45 / 2 + (t' - (P.staple j).length) else 45 / 2 - t') := by
  have u := h.upright
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at u ⊢
  · exact ⟨by rw [Staple.posX_of_le _ u.2.le, P.staple_start],
      (Staple.velX_velY_of_le _ u.2.le).1, (Staple.velX_velY_of_le _ u.2.le).2,
      Staple.posY_of_le _ u.2.le⟩
  · exact ⟨by rw [Staple.posX_of_ge _ u.1.le, P.staple_finish],
      (Staple.velX_velY_of_ge _ u.1.le).1, (Staple.velX_velY_of_ge _ u.1.le).2,
      Staple.posY_of_ge _ u.1.le⟩

/-- A crossing is within both staples. -/
theorem Meet.mem_Ioo (h : P.Meet i j e t t') :
    t ∈ Ioo 0 (P.staple i).length ∧ t' ∈ Ioo 0 (P.staple j).length := by
  obtain ⟨hl, -⟩ := turnLoss_mem
  have a := (P.staple i).three_le_depth
  have b := (P.staple j).three_le_depth
  have w := (P.staple j).two_le_width
  have eS : (P.staple i).length =
      2 * (P.staple i).depth + (P.staple i).width + 2 * turnLoss := rfl
  have eT : (P.staple j).length =
      2 * (P.staple j).depth + (P.staple j).width + 2 * turnLoss := rfl
  obtain ⟨h1, h2⟩ := h.course
  have u := h.upright
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at u <;>
    exact ⟨by linarith [u.1, u.2], by linarith [u.1, u.2]⟩

/-- The shadows of the two points of a crossing are equal exactly when their places and heights
over the row are. -/
theorem groundPoint_point_eq_iff :
    groundPoint ((P.staple i).point t) = groundPoint ((P.staple j).point t') ↔
      (P.staple i).posX t = (P.staple j).posX t' ∧ (P.staple i).posY t = (P.staple j).posY t' := by
  simp [groundPoint, Staple.point]

/-- Shadows of two arcs over each other meet. -/
theorem exists_meet_of_eq (hij : i ≠ j) (h : P.rank i ≤ P.rank j)
    (e : groundPoint ((P.staple i).point t) = groundPoint ((P.staple j).point t')) :
    ∃ b, P.Meet i j b t t' := by
  rw [groundPoint_point_eq_iff] at e
  exact P.exists_meet hij h (by simp [e.1]; norm_num) (by simp [e.2]; norm_num)

/-- Every crossing occurs. -/
theorem exists_meet_eq (P : BlockPattern) (hij : i ≠ j) (h : P.rank i ≤ P.rank j)
    (hb : IsEndBetween P.endAt i j e) :
    ∃ t t', P.Meet i j e t t' ∧
      groundPoint ((P.staple i).point t) = groundPoint ((P.staple j).point t') := by
  set S := P.staple i with hS
  set T := P.staple j with hT
  obtain ⟨hlt, hlayer⟩ := P.apart i j e hij h hb
  have hle : S.depth ≤ S.depth + S.width + 1 / 2 := by linarith [S.two_le_width]
  have hc : ContinuousOn (fun t => sideSign S.right * S.posX t)
      (Icc S.depth (S.depth + S.width + 1 / 2)) :=
    fun t _ => ((S.hasDerivAt_posX t).const_mul _).continuousAt.continuousWithinAt
  have hm : sideSign S.right * slotPlace (P.endAt j e) ∈
      Ioo (sideSign S.right * slotPlace (P.endAt i false))
        (sideSign S.right * slotPlace (P.endAt i true)) := by
    change sideSign (P.right i) * _ ∈ Ioo (sideSign (P.right i) * _) (sideSign (P.right i) * _)
    obtain ⟨h1, h2⟩ := hb
    cases hr : P.right i
    · have hr' := of_decide_eq_false hr
      rw [min_eq_right (not_lt.1 hr')] at h1
      rw [max_eq_left (not_lt.1 hr')] at h2
      simp only [sideSign, cond_false]
      constructor <;> linarith [slotPlace_add_le h1, slotPlace_add_le h2]
    · have hr' : slotRank (P.endAt i false) < slotRank (P.endAt i true) := of_decide_eq_true hr
      rw [min_eq_left hr'.le] at h1
      rw [max_eq_right hr'.le] at h2
      simp only [sideSign, cond_true]
      constructor <;> linarith [slotPlace_add_le h1, slotPlace_add_le h2]
  obtain ⟨t, ht, e0⟩ := intermediate_value_Ioo hle hc
    (show sideSign S.right * slotPlace (P.endAt j e) ∈ _ by
      simp only [S.posX_of_le le_rfl, S.posX_of_ge le_rfl]
      simp only [S, P.staple_start, P.staple_finish]
      exact hm)
  have ex : S.posX t = slotPlace (P.endAt j e) := by
    have : sideSign S.right ≠ 0 := by cases S.right <;> simp [sideSign]
    exact mul_left_cancel₀ this e0
  obtain ⟨y1, y2⟩ := S.posY_mem_band ht.1.le ht.2.le
  have hd : S.depth + 3 ≤ T.depth := P.staple_depth_add hlt
  have h3 := S.three_le_depth
  obtain ⟨hl, -⟩ := turnLoss_mem
  have eT : T.length = 2 * T.depth + T.width + 2 * turnLoss := rfl
  let t' := if e then T.length + (S.posY t - 45 / 2) else 45 / 2 - S.posY t
  have hmt : P.Meet i j e t t' := by
    refine ⟨hij, hlt, hb, hlayer, ht, ?_⟩
    cases e <;> simp [t', ← hT] <;>
      constructor <;> linarith
  refine ⟨t, t', hmt, ?_⟩
  rw [groundPoint_point_eq_iff]
  refine ⟨ex.trans hmt.deep.1.symm, ?_⟩
  rw [hmt.deep.2.2.2]
  cases e <;> simp [t', ← hT, ← hS]

/-- Two arcs cross once at an end. -/
theorem Meet.unique (h : P.Meet i j e t t') (h' : P.Meet i j e u u')
    (ht : groundPoint ((P.staple i).point t) = groundPoint ((P.staple j).point t'))
    (hu : groundPoint ((P.staple i).point u) = groundPoint ((P.staple j).point u')) :
    t = u ∧ t' = u' := by
  rw [groundPoint_point_eq_iff] at ht hu
  have ex : (P.staple i).posX t = (P.staple i).posX u := by
    rw [ht.1, hu.1, h.deep.1, h'.deep.1]
  have heq : t = u := (P.staple i).strictMonoOn_progress.injOn
    (Ioo_subset_Icc_self h.course) (Ioo_subset_Icc_self h'.course) (by simp [ex])
  subst heq
  refine ⟨rfl, ?_⟩
  have ey := ht.2.symm.trans hu.2
  rw [h.deep.2.2.2, h'.deep.2.2.2] at ey
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at ey <;> linarith

/-- The sense of a crossing, the velocities taken with any positive speeds. -/
theorem Meet.planeCross_pos_iff (h : P.Meet i j e t t') {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 < Canon.Link.planeCross (a * (P.staple i).velX t, a * (P.staple i).velY t)
        (b * (P.staple j).velX t', b * (P.staple j).velY t') ↔ P.right i = e) ∧
      Canon.Link.planeCross (a * (P.staple i).velX t, a * (P.staple i).velY t)
        (b * (P.staple j).velX t', b * (P.staple j).velY t') ≠ 0 := by
  have hv : 0 < sideSign (P.right i) * (P.staple i).velX t :=
    (P.staple i).velX_pos h.course.1 h.course.2
  have hab := mul_pos ha hb
  rw [h.deep.2.1, h.deep.2.2.1]
  set v := (P.staple i).velX t
  set w := (P.staple i).velY t
  have hc : Canon.Link.planeCross (a * v, a * w) (b * 0, b * if e then 1 else -1) =
      a * b * v * (if e then 1 else -1) := by
    simp only [Canon.Link.planeCross]
    ring
  rw [hc]
  cases hr : P.right i <;> cases e <;>
    simp only [hr, sideSign, cond_true, cond_false, one_mul, neg_mul, Bool.false_eq_true,
      if_false, if_true, mul_neg, mul_one, neg_ne_zero, neg_pos] at hv ⊢
  · have := mul_neg_of_pos_of_neg hab hv
    exact ⟨by simp [this], this.ne⟩
  · have := mul_neg_of_pos_of_neg hab hv
    exact ⟨by simp [this.le], this.ne⟩
  · have := mul_pos hab hv
    exact ⟨by simp [this.le], this.ne'⟩
  · have := mul_pos hab hv
    exact ⟨by simp [this], this.ne'⟩

/-- Crossings on one upright part come in the order of the depths of the courses, down at the
first end and up at the last. -/
theorem Meet.lt_of_upright (h : P.Meet i j e t t') (h' : P.Meet k j e u u')
    (hk : if e then P.rank k < P.rank i else P.rank i < P.rank k)
    (ht : groundPoint ((P.staple i).point t) = groundPoint ((P.staple j).point t'))
    (hu : groundPoint ((P.staple k).point u) = groundPoint ((P.staple j).point u')) : t' < u' := by
  rw [groundPoint_point_eq_iff] at ht hu
  have yA := h.deep.2.2.2
  have yB := h'.deep.2.2.2
  rw [← ht.2] at yA
  rw [← hu.2] at yB
  obtain ⟨a1, a2⟩ := (P.staple i).posY_mem_band h.course.1.le h.course.2.le
  obtain ⟨b1, b2⟩ := (P.staple k).posY_mem_band h'.course.1.le h'.course.2.le
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at hk yA yB <;>
    linarith [P.staple_depth_add hk]

/-- Between its ends a staple takes every time between those of its ends. -/
theorem mem_Ioo_of_time_mem {s : ℝ}
    (h : (P.staple i).time s ∈ Set.Ioo 0 (P.staple i).length) : s ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨(P.staple i).strictMono_time.lt_iff_lt.1 ?_,
    (P.staple i).strictMono_time.lt_iff_lt.1 ?_⟩
  · rw [Staple.time_of_nonpos _ le_rfl]; exact h.1
  · rw [Staple.time_of_one_le _ le_rfl, sub_self, add_zero]; exact h.2

/-- Shadows of two arcs over each other are at a crossing of the pattern. -/
theorem exists_between_of_groundPoint_arc {s r : ℝ} (hij : i ≠ j) (h : P.rank i ≤ P.rank j)
    (e : groundPoint (P.arcs.arc i s) = groundPoint (P.arcs.arc j r)) :
    ∃ b, P.Meet i j b ((P.staple i).time s) ((P.staple j).time r) ∧
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ r ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨b, hb⟩ := exists_meet_of_eq hij h (t := (P.staple i).time s) (t' := (P.staple j).time r) e
  exact ⟨b, hb, mem_Ioo_of_time_mem hb.mem_Ioo.1, mem_Ioo_of_time_mem hb.mem_Ioo.2⟩

/-- Every crossing of a pattern occurs in its arcs, the higher layer on top, with its sense. -/
theorem exists_crossing_arc (P : BlockPattern) (hij : i ≠ j) (h : P.rank i ≤ P.rank j)
    (hb : IsEndBetween P.endAt i j e) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      P.Meet i j e ((P.staple i).time s) ((P.staple j).time r) ∧
      groundPoint (P.arcs.arc i s) = groundPoint (P.arcs.arc j r) ∧
      P.arcs.arc i s 2 = P.layer i ∧ P.arcs.arc j r 2 = P.layer j ∧
      (0 < Canon.Link.planeCross (deriv (fun v => groundPoint (P.arcs.arc i v)) s)
        (deriv (fun v => groundPoint (P.arcs.arc j v)) r) ↔ P.right i = e) ∧
      Canon.Link.planeCross (deriv (fun v => groundPoint (P.arcs.arc i v)) s)
        (deriv (fun v => groundPoint (P.arcs.arc j v)) r) ≠ 0 := by
  obtain ⟨t, t', hm, he⟩ := exists_meet_eq P hij h hb
  obtain ⟨s, hs, rfl⟩ := (P.staple i).exists_time hm.mem_Ioo.1
  obtain ⟨r, hr, rfl⟩ := (P.staple j).exists_time hm.mem_Ioo.2
  have hc := hm.planeCross_pos_iff ((P.staple i).deriv_time_pos s) ((P.staple j).deriv_time_pos r)
  refine ⟨s, hs, r, hr, hm, he, ?_, ?_, ?_, ?_⟩
  · simp [P.arcs_arc, Staple.curve, Staple.point, hm.posZ_eq.1]
  · simp [P.arcs_arc, Staple.curve, Staple.point, hm.posZ_eq.2]
  all_goals simp only [P.arcs_arc, deriv_groundPoint_curve]
  exacts [hc.1, hc.2]

end Geometry.SimplicialComplex.ShadowPicture.BlockPattern

end
