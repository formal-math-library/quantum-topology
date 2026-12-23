/-
The order of the lanes of a coupon piece and of their targets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponTarget

/-!
# The order of lanes

Two lanes present at one height are there in the same order as at a face that both reach and as in
the targets.

## Main results

* `DefectTQFT.FrobeniusNetwork.CouponLanes.lanes_order`: the order.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- Members of a list with a relation between all its successive entries are related in one of
the two senses. -/
theorem rel_or_rel_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a :=
  haveI : Std.Symm fun x y => R x y ∨ R y x := ⟨fun _ _ => Or.symm⟩
  (h.imp Or.inl : l.Pairwise fun x y => R x y ∨ R y x).forall ha hb hab

/-- A convex combination of smaller numbers is smaller. -/
theorem combo_lt {u a b a' b' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : a < a') (hb : b < b') :
    (1 - u) * a + u * b < (1 - u) * a' + u * b' := by
  rcases hu.2.lt_or_eq with h | h
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 ha), mul_le_mul_of_nonneg_left hb.le hu.1]
  · subst h
    linarith

/-- A convex combination of numbers in an open interval is in it. -/
theorem combo_mem {u a b lo hi : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : a ∈ Ioo lo hi)
    (hb : b ∈ Ioo lo hi) : (1 - u) * a + u * b ∈ Ioo lo hi :=
  (convex_Ioo lo hi) ha hb (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} {D : Diagram X Y}

namespace CouponLanes

variable (L : CouponLanes D)

/-- A ribbon not on one base is at the face of the other base. -/
theorem mem_face_of_notMem {r : Fin D.graph.ribbons} :
    (r ∉ L.above → r ∈ L.face false) ∧ (r ∉ L.below → r ∈ L.face true) := by
  have hall := L.mem_all r
  simp only [face, List.mem_append, Bool.false_eq_true, if_false, if_true] at hall ⊢
  exact ⟨fun h => hall.resolve_right h, fun h => by tauto⟩

/-- The heights reached by a lane. -/
theorem height_mem (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ribbonHeight D r s ∈ Icc (0 : ℝ) 1 ∧ (r ∈ L.below → ribbonHeight D r s ≤ L.bot) ∧
      (r ∈ L.above → L.top ≤ ribbonHeight D r s) := by
  have h : ribbonHeight D r s ∈ uIcc (ribbonHeight D r 0) (ribbonHeight D r 1) :=
    image_ribbonHeight hmono r ▸ mem_image_of_mem _ hs
  have := L.bot_pos
  have := L.bot_lt_top
  have := L.top_lt_one
  refine ⟨?_, fun hr => ?_, fun hr => ?_⟩
  · have hall := L.mem_all r
    simp only [List.mem_append] at hall
    rcases hall with ((hr | hr) | hr) | hr
    · rcases L.through_ends r (List.mem_append_left _ hr) with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
        rw [e0, e1] at h <;> simpa using h
    · rw [(L.below_ends r hr).1, (L.below_ends r hr).2, uIcc_of_le L.bot_pos.le] at h
      exact ⟨h.1, by linarith [h.2]⟩
    · rcases L.through_ends r (List.mem_append_right _ hr) with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
        rw [e0, e1] at h <;> simpa using h
    · rw [(L.above_ends r hr).1, (L.above_ends r hr).2, uIcc_of_le L.top_lt_one.le] at h
      exact ⟨by linarith [h.1], h.2⟩
  · rw [(L.below_ends r hr).1, (L.below_ends r hr).2, uIcc_of_le L.bot_pos.le] at h
    exact h.2
  · rw [(L.above_ends r hr).1, (L.above_ends r hr).2, uIcc_of_le L.top_lt_one.le] at h
    exact h.1

/-- A lane starts inside the open interval on each face that it reaches. -/
theorem pos_mem_of_face (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred)
    {top : Bool} {r : Fin D.graph.ribbons} (hr : r ∈ L.face top) :
    L.pos r (level top) ∈ Ioo (0 : ℝ) 1 :=
  ((if top then Y else X).mem_openSquare _ ((if top then Y else X).mem_pointList.1
    (L.pointList_face hD hX hY top ▸ List.mem_map_of_mem hr))).2

/-- At every height two lanes there are in one order, also at the face they share and in the
targets. -/
theorem lanes_order {e : Fin D.graph.ribbons → ℝ → ℝ} (he : L.IsTarget e)
    {r r' : Fin D.graph.ribbons} (hrr : r ≠ r') {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (hb : r ∈ L.below ∨ r' ∈ L.below → h ≤ L.bot) (ha : r ∈ L.above ∨ r' ∈ L.above → L.top ≤ h) :
    let R : Fin D.graph.ribbons → Fin D.graph.ribbons → Prop := fun x y =>
      L.pos x h < L.pos y h ∧ (∀ t, e x t < e y t) ∧ (h < L.bot → L.pos x 0 < L.pos y 0) ∧
        (L.top < h → L.pos x 1 < L.pos y 1)
    R r r' ∨ R r' r := by
  intro R
  have hbt := L.bot_lt_top
  have hside : ∀ {x : Fin D.graph.ribbons} {l : List (Fin D.graph.ribbons)},
      x = r ∨ x = r' → x ∈ l → r ∈ l ∨ r' ∈ l := by
    rintro x l (rfl | rfl) hm
    exacts [Or.inl hm, Or.inr hm]
  rcases le_or_gt h L.bot with hlo | hlo
  · have hm : ∀ {x}, x = r ∨ x = r' → x ∈ L.face false := fun {x} hx =>
      L.mem_face_of_notMem.1 fun h' => by
        have := ha (hside hx h')
        linarith
    have hp : (L.face false).Pairwise R := by
      rw [List.pairwise_iff_forall_sublist]
      intro x y hs
      exact ⟨List.pairwise_iff_forall_sublist.1 (L.low_order h ⟨hh.1, hlo⟩) hs,
        fun t => List.pairwise_iff_forall_sublist.1 (he.face_order false t) hs,
        fun _ => List.pairwise_iff_forall_sublist.1
          (L.low_order 0 (left_mem_Icc.2 L.bot_pos.le)) hs,
        fun h' => absurd h' (by linarith)⟩
    exact rel_or_rel_of_pairwise hp (hm (Or.inl rfl)) (hm (Or.inr rfl)) hrr
  rcases le_or_gt L.top h with hhi | hhi
  · have hm : ∀ {x}, x = r ∨ x = r' → x ∈ L.face true := fun {x} hx =>
      L.mem_face_of_notMem.2 fun h' => by
        have := hb (hside hx h')
        linarith
    have hp : (L.face true).Pairwise R := by
      rw [List.pairwise_iff_forall_sublist]
      intro x y hs
      exact ⟨List.pairwise_iff_forall_sublist.1 (L.high_order h ⟨hhi, hh.2⟩) hs,
        fun t => List.pairwise_iff_forall_sublist.1 (he.face_order true t) hs,
        fun h' => absurd h' (by linarith),
        fun _ => List.pairwise_iff_forall_sublist.1
          (L.high_order 1 (right_mem_Icc.2 L.top_lt_one.le)) hs⟩
    exact rel_or_rel_of_pairwise hp (hm (Or.inl rfl)) (hm (Or.inr rfl)) hrr
  have hm : ∀ {x}, x = r ∨ x = r' → x ∈ L.lefts ++ L.rights := fun {x} hx => by
    have h₁ : x ∉ L.below := fun h' => by
      have := hb (hside hx h')
      linarith
    have h₂ : x ∉ L.above := fun h' => by
      have := ha (hside hx h')
      linarith
    have hall := L.mem_all x
    simp only [List.mem_append] at hall ⊢
    tauto
  have hsub : (L.lefts ++ L.rights).Sublist (L.face false) :=
    ((List.sublist_append_left _ _).append_right _)
  have hp : (L.lefts ++ L.rights).Pairwise R := by
    have hmid : (L.lefts ++ L.rights).Pairwise fun x y => L.pos x h < L.pos y h :=
      List.pairwise_append.2 ⟨(L.through_order h hh).1, (L.through_order h hh).2, fun x hx y hy =>
        ((L.mid_left x hx h ⟨hlo.le, hhi.le⟩).trans L.left_lt_right).trans
          (L.mid_right y hy h ⟨hlo.le, hhi.le⟩)⟩
    rw [List.pairwise_iff_forall_sublist]
    intro x y hs
    exact ⟨List.pairwise_iff_forall_sublist.1 hmid hs,
      fun t => List.pairwise_iff_forall_sublist.1 ((he.face_order false t).sublist hsub) hs,
      fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩
  exact rel_or_rel_of_pairwise hp (hm (Or.inl rfl)) (hm (Or.inr rfl)) hrr

end CouponLanes

end DefectTQFT.FrobeniusNetwork

end
