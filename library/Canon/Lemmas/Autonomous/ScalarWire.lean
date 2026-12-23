/-
Explicit diagrams with a scalar box: the box alone, and the box beside a straight wire.
-/
import Canon.Lemmas.Autonomous.ExampleWires

/-!
# A scalar box beside a wire

A scalar is a morphism variable without inputs and outputs.

* `Autonomous.Diagram.scalarBox S s h`: the box of the scalar `s` alone, at the height `h`.
* `Autonomous.Diagram.scalarWire S a s h`: a straight wire at the height `0` and the box of the
  scalar `s` beside it at the height `h ≠ 0`, above the wire or below it.
* `Autonomous.Diagram.scalarWirePath S a s h h'`: the box slides from the height `h` to the
  height `h'` on the same side of the wire.

The laws of a diagram are checked here once and for all parameters.
-/

namespace Autonomous

namespace Diagram

universe u

/-- The box of a scalar `s`, a morphism variable without inputs and outputs, alone at the point
`(1/2, h)` of the rectangle `[0, 1] × (h - 1, h + 1)`. -/
noncomputable def scalarBox (S : Signature.{u}) (s : S.Mor) (hdom : S.dom s = ObjTerm.unit)
    (hcod : S.cod s = ObjTerm.unit) (h : ℝ) : Diagram S where
  left := 0
  right := 1
  bottom := h - 1
  top := h + 1
  edges := []
  boxes := [((1 / 2, h), s)]
  ins := []
  outs := []
  left_lt_right := by norm_num
  bottom_lt_top := by linarith
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by simp
  edge_runs := by simp
  edge_mem := by simp
  box_mem := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    norm_num
  planar := by simp
  box_planar := by simp
  joint_tgt := by simp
  joint_src := by simp
  tgt_inj := by simp
  src_inj := by simp
  joint_mem := by simp
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by simp
  outs_edge := by simp
  edge_ins := by simp
  edge_outs := by simp
  box_side := by simp
  box_dom := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hdom]
    exact ⟨[], rfl, List.Pairwise.nil, by simp, by simp⟩
  box_cod := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hcod]
    exact ⟨[], rfl, List.Pairwise.nil, by simp, by simp⟩

/-- The wire `(a, 0)` running straight from left to right at the height `0`, and the box of a
scalar `s` beside it at the point `(1/2, h)` with `h ≠ 0`: above the wire for `0 < h` and below
it for `h < 0`.  The rectangle is `[0, 1] × (-|h| - 1, |h| + 1)`. -/
noncomputable def scalarWire (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit) (h : ℝ) (hh : h ≠ 0) :
    Diagram S where
  left := 0
  right := 1
  bottom := -|h| - 1
  top := |h| + 1
  edges := [((0, 0), (1, 0), a, 0)]
  boxes := [((1 / 2, h), s)]
  ins := [(0, a, 0)]
  outs := [(0, a, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by have := abs_nonneg h; linarith
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    simp [Edge.src, Edge.tgt]
  edge_runs := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    norm_num [Edge.src, Edge.tgt, Edge.num, Runs, Forward]
  edge_mem := by
    intro e he p hp
    simp only [List.mem_singleton] at he
    subst he
    have := abs_nonneg h
    rcases hp with rfl | rfl <;>
      exact ⟨by norm_num [Edge.src, Edge.tgt], by norm_num [Edge.src, Edge.tgt],
        by simp only [Edge.src, Edge.tgt]; linarith, by simp only [Edge.src, Edge.tgt]; linarith⟩
  box_mem := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    have h1 := neg_abs_le h
    have h2 := le_abs_self h
    exact ⟨by norm_num, by norm_num, by show -|h| - 1 < h; linarith, by show h < |h| + 1; linarith⟩
  planar := by
    intro e he e' he' hne
    simp only [List.mem_singleton] at he he'
    exact absurd (he.trans he'.symm) hne
  box_planar := by
    intro b hb e he hseg
    simp only [List.mem_singleton] at hb he
    subst hb he
    exact absurd ((mem_segment_on_axis zero_le_one).1 hseg).1 hh
  joint_tgt := by
    intro e he h1 h2 _
    simp only [List.mem_singleton] at he
    subst he
    norm_num [Edge.tgt] at h2
  joint_src := by
    intro e he h1 h2 _
    simp only [List.mem_singleton] at he
    subst he
    norm_num [Edge.src] at h1
  tgt_inj := by
    intro e he e' he' _ _
    simp only [List.mem_singleton] at he he'
    exact he.trans he'.symm
  src_inj := by
    intro e he e' he' _ _
    simp only [List.mem_singleton] at he he'
    exact he.trans he'.symm
  joint_mem := by
    intro e he e' he' h
    simp only [List.mem_singleton] at he he'
    subst he he'
    norm_num [Edge.src, Edge.tgt] at h
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨_, List.mem_singleton_self _, Or.inl rfl, rfl⟩
  outs_edge := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨_, List.mem_singleton_self _, Or.inr rfl, rfl⟩
  edge_ins := by
    intro e he p hp h
    simp only [List.mem_singleton] at he
    subst he
    rcases hp with rfl | rfl
    · simp [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    · norm_num [Edge.tgt] at h
  edge_outs := by
    intro e he p hp h
    simp only [List.mem_singleton] at he
    subst he
    rcases hp with rfl | rfl
    · norm_num [Edge.src] at h
    · simp [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
  box_side := by
    intro b _ e he _
    simp only [List.mem_singleton] at he
    subst he
    norm_num [Edge.src, Edge.tgt]
  box_dom := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hdom]
    refine ⟨[], rfl, List.Pairwise.nil, by simp, fun e he q hq _ => ?_⟩
    simp only [List.mem_singleton] at he
    subst he
    rcases hq with ⟨h1, -⟩ | ⟨-, h2⟩
    · norm_num [Edge.src] at h1
    · norm_num [Edge.tgt] at h2
  box_cod := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hcod]
    refine ⟨[], rfl, List.Pairwise.nil, by simp, fun e he q hq _ => ?_⟩
    simp only [List.mem_singleton] at he
    subst he
    rcases hq with ⟨h1, -⟩ | ⟨-, h2⟩
    · norm_num [Edge.src] at h1
    · norm_num [Edge.tgt] at h2

/-- The diagrams of a scalar box beside a wire at equal heights are equal. -/
theorem scalarWire_congr (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit) {h h' : ℝ} (e : h = h')
    (hh : h ≠ 0) (hh' : h' ≠ 0) :
    scalarWire S a s hdom hcod h hh = scalarWire S a s hdom hcod h' hh' := by
  subst e
  rfl

/-- A point between two numbers of the same sign, none of them zero, is not zero. -/
theorem between_ne_zero {h h' t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hh : 0 < h * h') :
    h + t * (h' - h) ≠ 0 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (lt_between ht0 ht1 h1 h2).ne'
  · exact (between_lt ht0 ht1 h1 h2).ne

/-- The scalar box slides beside the wire from the height `h` to the height `h'`, the two on
the same side of the wire: at the time `t ∈ [0, 1]` the box is at the height `h + t (h' - h)`;
before the time `0` and after the time `1` the family stands still. -/
noncomputable def scalarWirePath (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit) (h h' : ℝ)
    (hh : 0 < h * h') (t : ℝ) : Diagram S :=
  scalarWire S a s hdom hcod (h + unitClamp t * (h' - h))
    (between_ne_zero (unitClamp_nonneg t) (unitClamp_le_one t) hh)

/-- The family starts with the box at the height `h`. -/
theorem scalarWirePath_zero (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit) (h h' : ℝ)
    (hh : 0 < h * h') (h0 : h ≠ 0) :
    scalarWirePath S a s hdom hcod h h' hh 0 = scalarWire S a s hdom hcod h h0 :=
  scalarWire_congr S a s hdom hcod (by simp [unitClamp_zero]) _ _

/-- The family ends with the box at the height `h'`. -/
theorem scalarWirePath_one (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit) (h h' : ℝ)
    (hh : 0 < h * h') (h0 : h' ≠ 0) :
    scalarWirePath S a s hdom hcod h h' hh 1 = scalarWire S a s hdom hcod h' h0 :=
  scalarWire_congr S a s hdom hcod (by simp [unitClamp_one]) _ _

end Diagram

end Autonomous
