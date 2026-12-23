/-
Explicit polygonal diagrams: a straight wire, a wire of three edges that may turn back, and a box
on a wire.
-/
import Canon.Autonomous.Diagram
import Canon.Lemmas.Autonomous.Segment
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Three families of explicit diagrams

* `Autonomous.Diagram.straightWire S a h`: a wire running straight from the left side to the
  right side at the height `h`, drawn with one edge.
* `Autonomous.Diagram.zigzagWire S a x y`: the wire through the points `(0, 0)`, `(x, 0)`,
  `(1/2, y)` and `(1, y)` in the rectangle between the abscissas `0` and `1`.  For `1/2 < x` the
  wire turns back twice, a zig-zag; for `x ≤ 1/2` it runs to the right all the way, and for
  `y = 0` it is a straight wire drawn with three edges.
* `Autonomous.Diagram.boxWire S f a b h`: a box labelled by a morphism variable `f` with one
  input wire `a` and one output wire `b`, at the height `h`.

They serve as examples for planar isotopy: the laws of a diagram are checked here once and for
all parameters.
-/

namespace Autonomous

namespace Diagram

universe u

/-- The points of a horizontal segment at the height `0`. -/
theorem mem_segment_on_axis {c d : ℝ} (hcd : c ≤ d) {p : ℝ × ℝ} :
    p ∈ segment ℝ ((c, 0) : ℝ × ℝ) (d, 0) ↔ p.2 = 0 ∧ c ≤ p.1 ∧ p.1 ≤ d := by
  rw [mem_segment_iff_exists]
  constructor
  · rintro ⟨t, h0, h1, hx, hy⟩
    refine ⟨by simpa using hy, ?_, ?_⟩
    · rw [hx]
      nlinarith
    · rw [hx]
      nlinarith
  · rintro ⟨hy, h0, h1⟩
    rcases hcd.eq_or_lt with rfl | hlt
    · exact ⟨0, le_rfl, zero_le_one, by simpa using le_antisymm h1 h0, by simpa using hy⟩
    · refine ⟨(p.1 - c) / (d - c), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_, by simpa using hy⟩
      have hne : d - c ≠ 0 := by linarith
      change p.1 = c + (p.1 - c) / (d - c) * (d - c)
      rw [div_mul_cancel₀ _ hne]
      ring

/-- A single wire `(a, 0)` running straight from left to right at the height `h`, drawn with
one edge in the rectangle `[0, 1] × (h - 1, h + 1)`. -/
def straightWire (S : Signature.{u}) (a : S.Obj) (h : ℝ) : Diagram S where
  left := 0
  right := 1
  bottom := h - 1
  top := h + 1
  edges := [((0, h), (1, h), a, 0)]
  boxes := []
  ins := [(h, a, 0)]
  outs := [(h, a, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by linarith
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
    rcases hp with rfl | rfl <;> norm_num [Edge.src, Edge.tgt]
  box_mem := by simp
  planar := by
    intro e he e' he' hne
    simp only [List.mem_singleton] at he he'
    exact absurd (he.trans he'.symm) hne
  box_planar := by simp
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
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The wire `(a, 0)` drawn with three edges through the points `(0, 0)`, `(x, 0)`, `(1/2, y)`
and `(1, y)`, in the rectangle `[0, 1] × (-1, 1)`, for `0 < x < 1` and `0 ≤ y < 1`, with
`x < 1/2` when `y = 0`.  The first and the last edge run to the right with the winding number
`0`.  The middle edge runs to the right, or straight up, with the number `0` when `x ≤ 1/2`, and
to the left with the number `1` when `1/2 < x`: then the wire turns counterclockwise at
`(x, 0)` and clockwise at `(1/2, y)`. -/
noncomputable def zigzagWire (S : Signature.{u}) (a : S.Obj) (x y : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 ≤ y) (hy1 : y < 1) (hxy : y = 0 → x < 1 / 2) : Diagram S where
  left := 0
  right := 1
  bottom := -1
  top := 1
  edges := [((0, 0), (x, 0), a, 0), ((x, 0), (1 / 2, y), a, if x ≤ 1 / 2 then 0 else 1),
    ((1 / 2, y), (1, y), a, 0)]
  boxes := []
  ins := [(0, a, 0)]
  outs := [(y, a, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by
    have h0 : (0 : ℝ) ≠ x := hx.ne
    norm_num [h0]
  boxes_nodup := by simp
  edge_ne := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp [Edge.src, Edge.tgt, hx.ne]
    · intro h
      have h1 : x = 1 / 2 := congrArg Prod.fst h
      have h2 : (0 : ℝ) = y := congrArg Prod.snd h
      have := hxy h2.symm
      linarith
    · norm_num [Edge.src, Edge.tgt]
  edge_runs := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl ⟨⟨0, rfl⟩, Or.inl (by simpa [Edge.src, Edge.tgt] using hx)⟩
    · rcases lt_trichotomy x (1 / 2) with h | h | h
      · have hn : Edge.num ((x, 0), (1 / 2, y), a, if x ≤ 1 / 2 then 0 else 1) = 0 :=
          if_pos h.le
        refine Or.inl ⟨by rw [hn]; exact ⟨0, rfl⟩, Or.inl ?_⟩
        simp only [Edge.src, Edge.tgt, Prod.fst_sub]
        linarith
      · have hy0 : 0 < y := lt_of_le_of_ne hy fun h0 => by
          have := hxy h0.symm
          linarith
        have hn : Edge.num ((x, 0), (1 / 2, y), a, if x ≤ 1 / 2 then 0 else 1) = 0 :=
          if_pos h.le
        refine Or.inl ⟨by rw [hn]; exact ⟨0, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
        · simp only [Edge.src, Edge.tgt, Prod.fst_sub]
          linarith
        · simpa [Edge.src, Edge.tgt] using hy0
      · have hn : Edge.num ((x, 0), (1 / 2, y), a, if x ≤ 1 / 2 then 0 else 1) = 1 :=
          if_neg (not_le.2 h)
        refine Or.inr ⟨by rw [hn]; exact ⟨0, rfl⟩, Or.inl ?_⟩
        simp only [Edge.src, Edge.tgt, Prod.fst_sub, Prod.fst_neg]
        linarith
    · exact Or.inl ⟨⟨0, rfl⟩, Or.inl (by norm_num [Edge.src, Edge.tgt])⟩
  edge_mem := by
    intro e he p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;>
      simp only [Edge.src, Edge.tgt] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  box_mem := by simp
  planar := by
    intro e he e' he' hne p hp hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    have hxy' : y ≠ 0 ∨ x < 1 / 2 := by
      by_cases h : y = 0
      · exact Or.inr (hxy h)
      · exact Or.inl h
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
    · exact absurd rfl hne
    · refine segments_meet_only_at_ends (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))) hp hp'
      rcases hxy' with h | h
      · left
        simp only [orient, Edge.src, Edge.tgt]
        have : x * y ≠ 0 := mul_ne_zero hx.ne' h
        intro h'
        apply this
        linarith
      · right
        simp only [dotp, Edge.src, Edge.tgt]
        nlinarith
    · rcases hxy' with h | h
      · refine segments_meet_only_at_ends (Or.inl ?_) hp hp'
        simp only [orient, Edge.src, Edge.tgt]
        have h1 : 0 < (x * y) ^ 2 := by positivity
        nlinarith
      · exact (segment_disjoint_of_separated 1 0 (-((x + 1 / 2) / 2))
          (by simp only [Edge.src]; linarith) (by simp only [Edge.tgt]; linarith)
          (by simp only [Edge.src]; linarith) (by simp only [Edge.tgt]; linarith) hp hp').elim
    · refine segments_meet_only_at_ends
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))))) hp hp'
      rcases hxy' with h | h
      · left
        simp only [orient, Edge.src, Edge.tgt]
        have : x * y ≠ 0 := mul_ne_zero hx.ne' h
        intro h'
        apply this
        linarith
      · right
        simp only [dotp, Edge.src, Edge.tgt]
        nlinarith
    · exact absurd rfl hne
    · refine segments_meet_only_at_ends (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))) hp hp'
      rcases hxy' with h | h
      · left
        simp only [orient, Edge.src, Edge.tgt]
        intro h'
        apply h
        linarith
      · right
        simp only [dotp, Edge.src, Edge.tgt]
        nlinarith
    · rcases hxy' with h | h
      · refine segments_meet_only_at_ends (Or.inr (Or.inl ?_)) hp hp'
        simp only [orient, Edge.src, Edge.tgt]
        have h1 : 0 < (x * y) ^ 2 := by positivity
        nlinarith
      · exact (segment_disjoint_of_separated 1 0 (-((x + 1 / 2) / 2))
          (by simp only [Edge.src]; linarith) (by simp only [Edge.tgt]; linarith)
          (by simp only [Edge.src]; linarith) (by simp only [Edge.tgt]; linarith) hp' hp).elim
    · refine segments_meet_only_at_ends
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))))) hp hp'
      rcases hxy' with h | h
      · left
        simp only [orient, Edge.src, Edge.tgt]
        intro h'
        apply h
        linarith
      · right
        simp only [dotp, Edge.src, Edge.tgt]
        nlinarith
    · exact absurd rfl hne
  box_planar := by simp
  joint_tgt := by
    intro e he h1 h2 _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨((x, 0), (1 / 2, y), a, if x ≤ 1 / 2 then 0 else 1), by simp, rfl, rfl, ?_⟩
      by_cases h : x ≤ 1 / 2
      · exact Or.inl (if_pos h)
      · have hy0 : 0 < y := lt_of_le_of_ne hy fun h0 => h (hxy h0.symm).le
        refine Or.inr (Or.inl ⟨(if_neg h).trans (zero_add 1).symm, ?_⟩)
        simp only [cross, Edge.src, Edge.tgt, Prod.fst_sub, Prod.snd_sub]
        nlinarith
    · refine ⟨((1 / 2, y), (1, y), a, 0), by simp, rfl, rfl, ?_⟩
      by_cases h : x ≤ 1 / 2
      · exact Or.inl (if_pos h).symm
      · have hy0 : 0 < y := lt_of_le_of_ne hy fun h0 => h (hxy h0.symm).le
        have hn : Edge.num ((x, 0), (1 / 2, y), a, if x ≤ 1 / 2 then 0 else 1) = 1 := if_neg h
        refine Or.inr (Or.inr ⟨by rw [hn]; rfl, ?_⟩)
        simp only [cross, Edge.src, Edge.tgt, Prod.fst_sub, Prod.snd_sub]
        nlinarith
    · norm_num [Edge.tgt] at h2
  joint_src := by
    intro e he h1 h2 _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · norm_num [Edge.src] at h1
    · exact ⟨((0, 0), (x, 0), a, 0), by simp, rfl⟩
    · exact ⟨((x, 0), (1 / 2, y), a, if x ≤ 1 / 2 then 0 else 1), by simp, rfl⟩
  tgt_inj := by
    intro e he e' he' h _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      first
        | rfl
        | (exfalso
           have h1 := congrArg Prod.fst h
           have h2 := congrArg Prod.snd h
           simp only [Edge.tgt] at h1 h2
           first
             | linarith
             | (have := hxy h2.symm; linarith)
             | (have := hxy h2; linarith))
  src_inj := by
    intro e he e' he' h _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      first
        | rfl
        | (exfalso
           have h1 := congrArg Prod.fst h
           have h2 := congrArg Prod.snd h
           simp only [Edge.src] at h1 h2
           first
             | linarith
             | (have := hxy h2.symm; linarith)
             | (have := hxy h2; linarith))
  joint_mem := by
    intro e he e' he' h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      first
        | (simp only [Edge.tgt]
           constructor <;> linarith)
        | (exfalso
           have h1 := congrArg Prod.fst h
           simp only [Edge.src, Edge.tgt] at h1
           linarith)
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨((0, 0), (x, 0), a, 0), by simp, Or.inl rfl, rfl⟩
  outs_edge := by
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨((1 / 2, y), (1, y), a, 0), by simp, Or.inr rfl, rfl⟩
  edge_ins := by
    intro e he p hp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;>
      simp only [Edge.src, Edge.tgt] at h ⊢
    · exact ⟨by simp [Edge.label, Edge.obj, Edge.num], hx.ne⟩
    · exact absurd h hx.ne'
    · exact absurd h hx.ne'
    · norm_num at h
    · norm_num at h
    · norm_num at h
  edge_outs := by
    intro e he p hp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;>
      simp only [Edge.src, Edge.tgt] at h ⊢
    · norm_num at h
    · exact absurd h hx1.ne
    · exact absurd h hx1.ne
    · norm_num at h
    · norm_num at h
    · exact ⟨by simp [Edge.label, Edge.obj, Edge.num], by norm_num⟩
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- A box labelled by the morphism variable `f`, whose domain is the object variable `a` and
whose codomain is the object variable `b`, on a horizontal wire at the height `h`: the wire
`(a, 0)` runs from the left side `x = 0` to the box at `(1/2, h)`, and the wire `(b, 0)` from
the box to the right side `x = 1`. -/
noncomputable def boxWire (S : Signature.{u}) (f : S.Mor) (a b : S.Obj)
    (hdom : S.dom f = ObjTerm.var a) (hcod : S.cod f = ObjTerm.var b) (h : ℝ) : Diagram S where
  left := 0
  right := 1
  bottom := h - 1
  top := h + 1
  edges := [((0, h), (1 / 2, h), a, 0), ((1 / 2, h), (1, h), b, 0)]
  boxes := [((1 / 2, h), f)]
  ins := [(h, a, 0)]
  outs := [(h, b, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by linarith
  edges_nodup := by norm_num
  boxes_nodup := by simp
  edge_ne := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num [Edge.src, Edge.tgt]
  edge_runs := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      exact Or.inl ⟨⟨0, rfl⟩, Or.inl (by norm_num [Edge.src, Edge.tgt])⟩
  edge_mem := by
    intro e he p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases hp with rfl | rfl <;> norm_num [Edge.src, Edge.tgt]
  box_mem := by
    intro b' hb
    simp only [List.mem_singleton] at hb
    subst hb
    norm_num
  planar := by
    intro e he e' he' hne p hp hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      first
        | exact absurd rfl hne
        | exact segments_meet_only_at_ends (by norm_num [orient, dotp, Edge.src, Edge.tgt]) hp hp'
  box_planar := by
    intro b' hb e he _
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  joint_tgt := by
    intro e he h1 h2 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact absurd (by simp [Edge.tgt]) h3
    · norm_num [Edge.tgt] at h2
  joint_src := by
    intro e he h1 h2 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · norm_num [Edge.src] at h1
    · exact absurd (by simp [Edge.src]) h3
  tgt_inj := by
    intro e he e' he' h _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      first | rfl | (norm_num [Edge.tgt] at h)
  src_inj := by
    intro e he e' he' h _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      first | rfl | (norm_num [Edge.src] at h)
  joint_mem := by
    intro e he e' he' h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      first | (norm_num [Edge.src, Edge.tgt] at h; done) | norm_num [Edge.tgt]
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨((0, h), (1 / 2, h), a, 0), by simp, Or.inl rfl, rfl⟩
  outs_edge := by
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨((1 / 2, h), (1, h), b, 0), by simp, Or.inr rfl, rfl⟩
  edge_ins := by
    intro e he p hp h0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases hp with rfl | rfl <;>
      first
        | (norm_num [Edge.src, Edge.tgt] at h0; done)
        | simp [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
  edge_outs := by
    intro e he p hp h0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases hp with rfl | rfl <;>
      first
        | (norm_num [Edge.src, Edge.tgt] at h0; done)
        | norm_num [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
  box_side := by
    intro b' _ e he _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num [Edge.src, Edge.tgt]
  box_dom := by
    intro b' hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hdom]
    refine ⟨[((0, h), a, 0)], rfl, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨by norm_num, _, List.mem_cons_self .., Or.inr ⟨rfl, rfl⟩, rfl⟩
    · intro e he q hq hpos
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · norm_num [Edge.src] at h1
      · subst h1
        simp [Edge.src, Edge.label, Edge.obj, Edge.num]
      · subst h2
        norm_num [Edge.tgt] at hpos
      · norm_num [Edge.tgt] at h2
  box_cod := by
    intro b' hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hcod]
    refine ⟨[((1, h), b, 0)], rfl, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨by norm_num, _, List.mem_cons_of_mem _ (List.mem_cons_self ..),
        Or.inl ⟨rfl, rfl⟩, rfl⟩
    · intro e he q hq hpos
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · norm_num [Edge.src] at h1
      · subst h1
        norm_num [Edge.src] at hpos
      · subst h2
        simp [Edge.tgt, Edge.label, Edge.obj, Edge.num]
      · norm_num [Edge.tgt] at h2

/-! ### Zig-zag wires with other parameters -/

/-- Zig-zag wires with equal parameters are equal. -/
theorem zigzagWire_congr (S : Signature.{u}) (a : S.Obj) {x y x' y' : ℝ} (hxx : x = x')
    (hyy : y = y') (hx : 0 < x) (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1)
    (hxy : y = 0 → x < 1 / 2) (hx' : 0 < x') (hx1' : x' < 1) (hy' : 0 ≤ y') (hy1' : y' < 1)
    (hxy' : y' = 0 → x' < 1 / 2) :
    zigzagWire S a x y hx hx1 hy hy1 hxy = zigzagWire S a x' y' hx' hx1' hy' hy1' hxy' := by
  subst hxx hyy
  rfl

/-- The time `t` brought back into the unit interval: `0` before the time `0` and `1` after the
time `1`. -/
noncomputable def unitClamp (t : ℝ) : ℝ := max 0 (min 1 t)

/-- At the time `0` nothing is changed. -/
theorem unitClamp_zero : unitClamp 0 = 0 := by simp [unitClamp]

/-- At the time `1` nothing is changed. -/
theorem unitClamp_one : unitClamp 1 = 1 := by simp [unitClamp]

/-- The clamped time is not negative. -/
theorem unitClamp_nonneg (t : ℝ) : 0 ≤ unitClamp t := le_max_left _ _

/-- The clamped time is at most `1`. -/
theorem unitClamp_le_one (t : ℝ) : unitClamp t ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- A point between two numbers above `c` lies above `c`. -/
theorem lt_between {c x x' s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : c < x) (hx' : c < x') :
    c < x + s * (x' - x) := by
  rcases le_total x x' with h | h
  · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h)]

/-- A point between two numbers below `c` lies below `c`. -/
theorem between_lt {c x x' s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : x < c) (hx' : x' < c) :
    x + s * (x' - x) < c := by
  rcases le_total x x' with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h)]

/-- A point between two numbers that are not negative is not negative. -/
theorem nonneg_between {y y' s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    0 ≤ y + s * (y' - y) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) hy, mul_nonneg hs0 hy']

/-- The parameters of the zig-zag wires form a convex set: the condition for the height `0`
holds between two pairs of parameters. -/
theorem flat_between {x y x' y' s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hxy : y = 0 → x < 1 / 2) (hxy' : y' = 0 → x' < 1 / 2) (h : y + s * (y' - y) = 0) :
    x + s * (x' - x) < 1 / 2 := by
  have h1 : (1 - s) * y = 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) hy, mul_nonneg hs0 hy']
  have h2 : s * y' = 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) hy, mul_nonneg hs0 hy']
  rcases mul_eq_zero.1 h1 with h3 | h3
  · have hs : s = 1 := by linarith
    rcases mul_eq_zero.1 h2 with h4 | h4
    · linarith
    · have := hxy' h4
      rw [hs]
      linarith
  · rcases mul_eq_zero.1 h2 with h4 | h4
    · have := hxy h3
      rw [h4]
      linarith
    · exact between_lt hs0 hs1 (hxy h3) (hxy' h4)

/-- The zig-zag wires between two given ones: at the time `t ∈ [0, 1]` the parameters are
`x + t (x' - x)` and `y + t (y' - y)`; before the time `0` and after the time `1` the family
stands still. -/
noncomputable def zigzagPath (S : Signature.{u}) (a : S.Obj) (x y x' y' : ℝ) (hx : 0 < x)
    (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1) (hxy : y = 0 → x < 1 / 2) (hx' : 0 < x')
    (hx1' : x' < 1) (hy' : 0 ≤ y') (hy1' : y' < 1) (hxy' : y' = 0 → x' < 1 / 2) (t : ℝ) :
    Diagram S :=
  zigzagWire S a (x + unitClamp t * (x' - x)) (y + unitClamp t * (y' - y))
    (lt_between (unitClamp_nonneg t) (unitClamp_le_one t) hx hx')
    (between_lt (unitClamp_nonneg t) (unitClamp_le_one t) hx1 hx1')
    (nonneg_between (unitClamp_nonneg t) (unitClamp_le_one t) hy hy')
    (between_lt (unitClamp_nonneg t) (unitClamp_le_one t) hy1 hy1')
    (flat_between (unitClamp_nonneg t) (unitClamp_le_one t) hy hy' hxy hxy')

/-- The family of zig-zag wires starts at the first one. -/
theorem zigzagPath_zero (S : Signature.{u}) (a : S.Obj) (x y x' y' : ℝ) (hx : 0 < x)
    (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1) (hxy : y = 0 → x < 1 / 2) (hx' : 0 < x')
    (hx1' : x' < 1) (hy' : 0 ≤ y') (hy1' : y' < 1) (hxy' : y' = 0 → x' < 1 / 2) :
    zigzagPath S a x y x' y' hx hx1 hy hy1 hxy hx' hx1' hy' hy1' hxy' 0 =
      zigzagWire S a x y hx hx1 hy hy1 hxy :=
  zigzagWire_congr S a (by simp [unitClamp_zero]) (by simp [unitClamp_zero]) _ _ _ _ _ _ _ _ _ _

/-- The family of zig-zag wires ends at the second one. -/
theorem zigzagPath_one (S : Signature.{u}) (a : S.Obj) (x y x' y' : ℝ) (hx : 0 < x)
    (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1) (hxy : y = 0 → x < 1 / 2) (hx' : 0 < x')
    (hx1' : x' < 1) (hy' : 0 ≤ y') (hy1' : y' < 1) (hxy' : y' = 0 → x' < 1 / 2) :
    zigzagPath S a x y x' y' hx hx1 hy hy1 hxy hx' hx1' hy' hy1' hxy' 1 =
      zigzagWire S a x' y' hx' hx1' hy' hy1' hxy' :=
  zigzagWire_congr S a (by simp [unitClamp_one]) (by simp [unitClamp_one]) _ _ _ _ _ _ _ _ _ _

/-- A zig-zag wire at the height `0` covers the same labelled points as the straight wire at the
height `0`: its three edges lie on one line, one after the other, and carry the number `0`. -/
theorem zigzagWire_flat_points (S : Signature.{u}) (a : S.Obj) {x : ℝ} (hx : 0 < x)
    (hx1 : x < 1) (hy : (0 : ℝ) ≤ 0) (hy1 : (0 : ℝ) < 1) (hxy : (0 : ℝ) = 0 → x < 1 / 2)
    (p : ℝ × ℝ) (w : S.Obj × ℤ) :
    (∃ e ∈ (zigzagWire S a x 0 hx hx1 hy hy1 hxy).edges,
        e.label = w ∧ p ∈ segment ℝ e.src e.tgt) ↔
      ∃ e ∈ (straightWire S a 0).edges, e.label = w ∧ p ∈ segment ℝ e.src e.tgt := by
  have hx2 : x < 1 / 2 := hxy rfl
  have hif : (if x ≤ 1 / 2 then (0 : ℤ) else 1) = 0 := if_pos hx2.le
  have h1 := @mem_segment_on_axis 0 x hx.le p
  have h2 := @mem_segment_on_axis x (1 / 2) hx2.le p
  have h3 := @mem_segment_on_axis (1 / 2) 1 (by norm_num) p
  have h4 := @mem_segment_on_axis 0 1 zero_le_one p
  simp only [zigzagWire, straightWire, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Edge.label, Edge.obj, Edge.num, Edge.src, Edge.tgt, hif,
    h1, h2, h3, h4]
  constructor
  · rintro (⟨hw, hp, h5, h6⟩ | ⟨hw, hp, h5, h6⟩ | ⟨hw, hp, h5, h6⟩)
    · exact ⟨hw, hp, h5, by linarith⟩
    · exact ⟨hw, hp, by linarith, by linarith⟩
    · exact ⟨hw, hp, by linarith, h6⟩
  · rintro ⟨hw, hp, h5, h6⟩
    rcases le_total p.1 x with h7 | h7
    · exact Or.inl ⟨hw, hp, h5, h7⟩
    · rcases le_total p.1 (1 / 2) with h8 | h8
      · exact Or.inr (Or.inl ⟨hw, hp, h7, h8⟩)
      · exact Or.inr (Or.inr ⟨hw, hp, h8, h6⟩)

/-- A box on a wire at the height `0`, with the same object variable on both sides, covers the
same labelled points as the straight wire at the height `0`: its two edges lie on one line, one
after the other, and carry the number `0`. -/
theorem boxWire_points (S : Signature.{u}) (f : S.Mor) (a : S.Obj)
    (hdom : S.dom f = ObjTerm.var a) (hcod : S.cod f = ObjTerm.var a) (p : ℝ × ℝ)
    (w : S.Obj × ℤ) :
    (∃ e ∈ (boxWire S f a a hdom hcod 0).edges, e.label = w ∧ p ∈ segment ℝ e.src e.tgt) ↔
      ∃ e ∈ (straightWire S a 0).edges, e.label = w ∧ p ∈ segment ℝ e.src e.tgt := by
  have h1 := @mem_segment_on_axis 0 (1 / 2) (by norm_num) p
  have h2 := @mem_segment_on_axis (1 / 2) 1 (by norm_num) p
  have h3 := @mem_segment_on_axis 0 1 zero_le_one p
  simp only [boxWire, straightWire, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Edge.label, Edge.obj, Edge.num, Edge.src, Edge.tgt,
    h1, h2, h3]
  constructor
  · rintro (⟨hw, hp, h5, h6⟩ | ⟨hw, hp, h5, h6⟩)
    · exact ⟨hw, hp, h5, by linarith⟩
    · exact ⟨hw, hp, by linarith, h6⟩
  · rintro ⟨hw, hp, h5, h6⟩
    rcases le_total p.1 (1 / 2) with h7 | h7
    · exact Or.inl ⟨hw, hp, h5, h7⟩
    · exact Or.inr ⟨hw, hp, h7, h6⟩

end Diagram

end Autonomous
