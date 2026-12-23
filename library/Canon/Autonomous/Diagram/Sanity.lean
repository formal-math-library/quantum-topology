/-
Tests for diagrams of the graphical language of autonomous categories.
-/
import Canon.Autonomous.Diagram
import Canon.Lemmas.Autonomous.ClosedWire
import Canon.Lemmas.Autonomous.Segment
import Mathlib.Tactic.NormNum

/-!
# Tests for diagrams

Values of the direction and turning rules; consequences of the laws of a diagram, among them
that wires do not cross or touch, that the winding number goes up by one at a counterclockwise
turn and down by one at a clockwise turn, that no wire closes up, and that a box is not
rotated; and explicit diagrams: the empty diagram, a cap, a cup, a wire running to the
left, a wire that turns back twice, a box with its legs, a wire multiplied with a unit, and a
wire with the winding number `2`, to which no wire with the winding number `0` leads without a box.
-/

namespace Autonomous.DiagramSanity

universe u

variable {S : Signature.{u}}

/-! ### The direction and turning rules -/

/-- The vector pointing to the right runs forward. -/
theorem forward_right : Forward (1, 0) := by norm_num [Forward]

/-- The vector pointing straight up runs forward. -/
theorem forward_up : Forward (0, 1) := by norm_num [Forward]

/-- The vector pointing to the left does not run forward. -/
theorem not_forward_left : ¬ Forward (-1, 0) := by norm_num [Forward]

/-- The vector pointing straight down does not run forward. -/
theorem not_forward_down : ¬ Forward (0, -1) := by norm_num [Forward]

/-- A piece pointing to the right may carry the winding number `2` but not `1`. -/
theorem runs_right : Runs (1, 0) 2 ∧ ¬ Runs (1, 0) 1 := by
  constructor
  · exact Or.inl ⟨by decide, by norm_num [Forward]⟩
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · norm_num [Forward] at h

/-- A piece pointing to the left may carry the winding number `-3` but not `0`. -/
theorem runs_left : Runs (-1, 0) (-3) ∧ ¬ Runs (-1, 0) 0 := by
  constructor
  · exact Or.inr ⟨by decide, by norm_num [Forward]⟩
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · norm_num [Forward] at h
    · exact absurd h (by decide)

/-- A piece pointing straight up may carry the winding number `0` but not `1`, and a piece
pointing straight down the winding number `-1` but not `0`. -/
theorem runs_up_down :
    (Runs (0, 1) 0 ∧ ¬ Runs (0, 1) 1) ∧ (Runs (0, -1) (-1) ∧ ¬ Runs (0, -1) 0) := by
  refine ⟨⟨Or.inl ⟨by decide, by norm_num [Forward]⟩, ?_⟩,
    ⟨Or.inr ⟨by decide, by norm_num [Forward]⟩, ?_⟩⟩
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · norm_num [Forward] at h
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · norm_num [Forward] at h
    · exact absurd h (by decide)

/-- Turning from the right to the upper left is counterclockwise: the winding number goes up
by one, and it cannot go down by one. -/
theorem turn_counterclockwise : Turn (1, 0) 0 (-1, 1) 1 ∧ ¬ Turn (1, 0) 0 (-1, 1) (-1) := by
  norm_num [Turn, cross]

/-- Turning from the right to the lower left is clockwise: the winding number goes down by one,
and it cannot go up by one. -/
theorem turn_clockwise : Turn (1, 0) 0 (-1, -1) (-1) ∧ ¬ Turn (1, 0) 0 (-1, -1) 1 := by
  norm_num [Turn, cross]

/-- The winding number never jumps by two. -/
theorem not_turn_two (u v : ℝ × ℝ) (n : ℤ) : ¬ Turn u n v (n + 2) := by
  rintro (h | ⟨h, -⟩ | ⟨h, -⟩) <;> omega

/-- Two edges that arrive at the origin from the left, the first from above and the second from
below: read from top to bottom they carry the label of the first and then that of the second. -/
theorem isFan_left_two (α : Type u) (a : α) :
    IsFan [((-1, 1), (0, 0), a, 0), ((-1, -1), (0, 0), a, 2)] (0, 0) (-1) [(a, 0), (a, 2)] := by
  refine ⟨[((-1, 1), a, 0), ((-1, -1), a, 2)], rfl, ?_, ?_, ?_⟩
  · norm_num [cross]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by norm_num, _, List.mem_cons_self .., Or.inr ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨by norm_num, _, List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inr ⟨rfl, rfl⟩, rfl⟩
  · intro e he q hq _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · norm_num [Edge.src] at h1
    · subst h1; simp [Edge.src, Edge.label, Edge.obj, Edge.num]
    · norm_num [Edge.src] at h1
    · subst h1; simp [Edge.src, Edge.label, Edge.obj, Edge.num]

/-! ### The rectangle -/

/-- The rectangle of a diagram has positive width. -/
theorem left_lt_right (S : Signature.{u}) (D : Diagram S) : D.left < D.right := D.left_lt_right

/-- The rectangle of a diagram has positive height. -/
theorem bottom_lt_top (S : Signature.{u}) (D : Diagram S) : D.bottom < D.top := D.bottom_lt_top

/-- The open rectangle of a diagram is not empty: there is a point at which a box could be
drawn. -/
theorem exists_mem_frame (S : Signature.{u}) (D : Diagram S) :
    ∃ p : ℝ × ℝ, D.left < p.1 ∧ p.1 < D.right ∧ D.bottom < p.2 ∧ p.2 < D.top := by
  have h₁ := D.left_lt_right
  have h₂ := D.bottom_lt_top
  exact ⟨((D.left + D.right) / 2, (D.bottom + D.top) / 2), by
    simp only; constructor <;> [skip; constructor <;> [skip; constructor]] <;> linarith⟩

/-! ### Wires do not cross or touch -/

/-- Two wires never cross: the edges from `(0, 0)` to `(2, 2)` and from `(0, 2)` to `(2, 0)`,
which meet in the interior point `(1, 1)` of both, are never both edges of a diagram. -/
theorem not_crossing (D : Diagram S) (a b : S.Obj) (n m : ℤ) :
    ¬ (((0, 0), (2, 2), a, n) ∈ D.edges ∧ ((0, 2), (2, 0), b, m) ∈ D.edges) := by
  rintro ⟨h1, h2⟩
  have hne : (((0, 0), (2, 2), a, n) : Edge S.Obj) ≠ ((0, 2), (2, 0), b, m) := by
    intro h
    simp only [Prod.mk.injEq] at h
    norm_num at h
  have hp : ((1 : ℝ), (1 : ℝ)) ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (2 : ℝ)) :=
    mem_segment_iff_exists.2 ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp' : ((1 : ℝ), (1 : ℝ)) ∈ segment ℝ ((0 : ℝ), (2 : ℝ)) ((2 : ℝ), (0 : ℝ)) :=
    mem_segment_iff_exists.2 ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rcases (D.planar _ h1 _ h2 hne (1, 1) hp hp').1 with h | h <;>
    norm_num [Edge.src, Edge.tgt] at h

/-- Two wires never touch: the edge from `(0, -1)` to `(1, 0)`, which ends in an interior point
of the edge from `(0, 0)` to `(2, 0)`, is never an edge of the same diagram. -/
theorem not_touching (D : Diagram S) (a b : S.Obj) (n m : ℤ) :
    ¬ (((0, 0), (2, 0), a, n) ∈ D.edges ∧ ((0, -1), (1, 0), b, m) ∈ D.edges) := by
  rintro ⟨h1, h2⟩
  have hne : (((0, 0), (2, 0), a, n) : Edge S.Obj) ≠ ((0, -1), (1, 0), b, m) := by
    intro h
    simp only [Prod.mk.injEq] at h
    norm_num at h
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ)) :=
    mem_segment_iff_exists.2 ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp' : ((1 : ℝ), (0 : ℝ)) ∈ segment ℝ ((0 : ℝ), (-1 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
    right_mem_segment ℝ _ _
  rcases (D.planar _ h1 _ h2 hne (1, 0) hp hp').1 with h | h <;>
    norm_num [Edge.src, Edge.tgt] at h

/-! ### The direction of an edge and the parity of its winding number -/

/-- An edge with an even winding number runs to the right, or straight up. -/
theorem even_edge (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) (h : Even e.num) :
    e.src.1 < e.tgt.1 ∨ (e.src.1 = e.tgt.1 ∧ e.src.2 < e.tgt.2) := by
  rcases D.edge_runs e he with ⟨-, h1⟩ | ⟨h1, -⟩
  · rcases h1 with h1 | ⟨h1, h2⟩
    · left; simpa using h1
    · right
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
      exact ⟨by linarith, by linarith⟩
  · exact absurd h (Int.not_even_iff_odd.2 h1)

/-- An edge with an odd winding number runs to the left, or straight down. -/
theorem odd_edge (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) (h : Odd e.num) :
    e.tgt.1 < e.src.1 ∨ (e.src.1 = e.tgt.1 ∧ e.tgt.2 < e.src.2) := by
  rcases D.edge_runs e he with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact absurd h (Int.not_odd_iff_even.2 h1)
  · rcases h1 with h1 | ⟨h1, h2⟩
    · left; simpa using h1
    · right
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] at h1 h2
      exact ⟨by linarith, by linarith⟩

/-- An edge that runs to the right has an even winding number. -/
theorem even_of_lt (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) (h : e.src.1 < e.tgt.1) :
    Even e.num := by
  by_contra hn
  rcases odd_edge D he (Int.not_even_iff_odd.1 hn) with h1 | ⟨h1, -⟩ <;> linarith

/-- An edge that runs to the left has an odd winding number. -/
theorem odd_of_lt (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) (h : e.tgt.1 < e.src.1) :
    Odd e.num := by
  by_contra hn
  rcases even_edge D he (Int.not_odd_iff_even.1 hn) with h1 | ⟨h1, -⟩ <;> linarith

/-! ### Along a wire -/

/-- Away from the boxes and the two sides, the end of an edge is the start of exactly one
edge: the wire goes on, and it does not branch. -/
theorem existsUnique_next (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h1 : D.left < e.tgt.1) (h2 : e.tgt.1 < D.right) (hb : e.tgt ∉ D.boxes.map Prod.fst) :
    ∃! e', e' ∈ D.edges ∧ e'.src = e.tgt := by
  obtain ⟨e', he', hs, -, -⟩ := D.joint_tgt e he h1 h2 hb
  refine ⟨e', ⟨he', hs⟩, ?_⟩
  rintro e'' ⟨he'', hs''⟩
  exact D.src_inj e'' he'' e' he' (hs''.trans hs.symm) (by rw [hs'']; exact hb)

/-- Away from the boxes and the two sides, the start of an edge is the end of exactly one
edge: no wire begins in the middle of the diagram, and two wires do not merge. -/
theorem existsUnique_prev (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h1 : D.left < e.src.1) (h2 : e.src.1 < D.right) (hb : e.src ∉ D.boxes.map Prod.fst) :
    ∃! e', e' ∈ D.edges ∧ e'.tgt = e.src := by
  obtain ⟨e', he', hs⟩ := D.joint_src e he h1 h2 hb
  refine ⟨e', ⟨he', hs⟩, ?_⟩
  rintro e'' ⟨he'', hs''⟩
  exact D.tgt_inj e'' he'' e' he' (hs''.trans hs.symm) (by rw [hs'']; exact hb)

/-- Two consecutive edges of a wire, joined away from the boxes, carry the same object
variable, and their winding numbers obey the turning rule. -/
theorem turn_of_consecutive (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) (h : e.tgt = e'.src) (hb : e.tgt ∉ D.boxes.map Prod.fst) :
    e'.obj = e.obj ∧ Turn (e.tgt - e.src) e.num (e'.tgt - e'.src) e'.num := by
  obtain ⟨h1, h2⟩ := D.joint_mem e he e' he' h
  obtain ⟨e'', he'', hs, ho, ht⟩ := D.joint_tgt e he h1 h2 hb
  have : e'' = e' := D.src_inj e'' he'' e' he' (hs.trans h) (by rw [hs]; exact hb)
  subst this
  exact ⟨ho, ht⟩

/-- Where a wire goes on running to the right, its winding number does not change. -/
theorem num_eq_of_right_right (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) (h : e.tgt = e'.src) (hb : e.tgt ∉ D.boxes.map Prod.fst)
    (hr : e.src.1 < e.tgt.1) (hr' : e'.src.1 < e'.tgt.1) : e'.num = e.num := by
  have h1 := even_of_lt D he hr
  have h2 := even_of_lt D he' hr'
  rcases (turn_of_consecutive D he he' h hb).2 with h3 | ⟨h3, -⟩ | ⟨h3, -⟩
  · exact h3
  · rw [h3] at h2
    exact absurd h2 (Int.not_even_iff_odd.2 h1.add_one)
  · rw [h3] at h2
    exact absurd h2 (Int.not_even_iff_odd.2 (h1.sub_odd odd_one))

/-- Where a wire that runs to the right turns back to the left, either it turns
counterclockwise and its winding number goes up by one, or it turns clockwise and its winding
number goes down by one. -/
theorem num_of_right_left (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) (h : e.tgt = e'.src) (hb : e.tgt ∉ D.boxes.map Prod.fst)
    (hr : e.src.1 < e.tgt.1) (hl : e'.tgt.1 < e'.src.1) :
    (0 < cross (e.tgt - e.src) (e'.tgt - e'.src) ∧ e'.num = e.num + 1) ∨
      (cross (e.tgt - e.src) (e'.tgt - e'.src) < 0 ∧ e'.num = e.num - 1) := by
  have h1 := even_of_lt D he hr
  have h2 := odd_of_lt D he' hl
  rcases (turn_of_consecutive D he he' h hb).2 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3] at h2
    exact absurd h1 (Int.not_even_iff_odd.2 h2)
  · exact Or.inl ⟨h4, h3⟩
  · exact Or.inr ⟨h4, h3⟩

/-- Where a wire that runs to the left turns back to the right, either it turns
counterclockwise and its winding number goes up by one, or it turns clockwise and its winding
number goes down by one. -/
theorem num_of_left_right (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) (h : e.tgt = e'.src) (hb : e.tgt ∉ D.boxes.map Prod.fst)
    (hl : e.tgt.1 < e.src.1) (hr : e'.src.1 < e'.tgt.1) :
    (0 < cross (e.tgt - e.src) (e'.tgt - e'.src) ∧ e'.num = e.num + 1) ∨
      (cross (e.tgt - e.src) (e'.tgt - e'.src) < 0 ∧ e'.num = e.num - 1) := by
  have h1 := odd_of_lt D he hl
  have h2 := even_of_lt D he' hr
  rcases (turn_of_consecutive D he he' h hb).2 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3] at h2
    exact absurd h2 (Int.not_even_iff_odd.2 h1)
  · exact Or.inl ⟨h4, h3⟩
  · exact Or.inr ⟨h4, h3⟩

/-- A cap whose winding number goes down at its counterclockwise turn is not part of a
diagram: after the edge from `(0, 0)` to `(1, 1)` with the number `0`, the edge from `(1, 1)`
to `(0, 2)` cannot carry the number `-1`. -/
theorem not_cap_down (D : Diagram S) (a b : S.Obj)
    (h : ((1 : ℝ), (1 : ℝ)) ∉ D.boxes.map Prod.fst) :
    ¬ (((0, 0), (1, 1), a, 0) ∈ D.edges ∧ ((1, 1), (0, 2), b, -1) ∈ D.edges) := by
  rintro ⟨h1, h2⟩
  rcases num_of_right_left D h1 h2 rfl h (by norm_num [Edge.src, Edge.tgt])
    (by norm_num [Edge.src, Edge.tgt]) with ⟨-, h3⟩ | ⟨h3, -⟩
  · norm_num [Edge.num] at h3
  · norm_num [Edge.src, Edge.tgt, cross] at h3

/-- No wire closes up in a triangle away from the boxes: at the three corners the winding
number would change three times in the same sense, or not at all. -/
theorem not_closed_triangle (D : Diagram S) (p q r : ℝ × ℝ) (a b c : S.Obj) (n m k : ℤ)
    (hp : p ∉ D.boxes.map Prod.fst) (hq : q ∉ D.boxes.map Prod.fst)
    (hr : r ∉ D.boxes.map Prod.fst) :
    ¬ ((p, q, a, n) ∈ D.edges ∧ (q, r, b, m) ∈ D.edges ∧ (r, p, c, k) ∈ D.edges) := by
  rintro ⟨h1, h2, h3⟩
  have t1 := (turn_of_consecutive D h1 h2 rfl hq).2
  have t2 := (turn_of_consecutive D h2 h3 rfl hr).2
  have t3 := (turn_of_consecutive D h3 h1 rfl hp).2
  have r1 := D.edge_runs _ h1
  have r2 := D.edge_runs _ h2
  have r3 := D.edge_runs _ h3
  simp only [Edge.src, Edge.tgt, Edge.num] at t1 t2 t3 r1 r2 r3
  have c2 : cross (r - q) (p - r) = cross (q - p) (r - q) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  have c3 : cross (p - r) (q - p) = cross (q - p) (r - q) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  simp only [Turn] at t1 t2 t3
  rw [c2] at t2
  rw [c3] at t3
  have hnm : m = n ∧ k = n := by
    rcases t1 with t1 | ⟨t1, s1⟩ | ⟨t1, s1⟩ <;> rcases t2 with t2 | ⟨t2, s2⟩ | ⟨t2, s2⟩ <;>
      rcases t3 with t3 | ⟨t3, s3⟩ | ⟨t3, s3⟩ <;>
      first | exact ⟨by omega, by omega⟩ | (exfalso; linarith)
  obtain ⟨rfl, rfl⟩ := hnm
  simp only [Runs, Forward, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at r1 r2 r3
  rcases r1 with ⟨e1, f1⟩ | ⟨o1, f1⟩
  · have f2 := r2.resolve_right fun h => Int.not_even_iff_odd.2 h.1 e1
    have f3 := r3.resolve_right fun h => Int.not_even_iff_odd.2 h.1 e1
    rcases f1 with f1 | ⟨f1, g1⟩ <;> rcases f2.2 with f2 | ⟨f2, g2⟩ <;>
      rcases f3.2 with f3 | ⟨f3, g3⟩ <;> linarith
  · have f2 := r2.resolve_left fun h => Int.not_even_iff_odd.2 o1 h.1
    have f3 := r3.resolve_left fun h => Int.not_even_iff_odd.2 o1 h.1
    rcases f1 with f1 | ⟨f1, g1⟩ <;> rcases f2.2 with f2 | ⟨f2, g2⟩ <;>
      rcases f3.2 with f3 | ⟨f3, g3⟩ <;> linarith

/-! ### The two sides: inputs and outputs -/

/-- The inputs are exactly the end points of the edges on the left side, with the labels of
these edges. -/
theorem mem_ins_iff (D : Diagram S) (y : ℝ) (w : S.Obj × ℤ) :
    (y, w) ∈ D.ins ↔ ∃ e ∈ D.edges, e.EndsAt (D.left, y) ∧ e.label = w := by
  constructor
  · intro h
    exact D.ins_edge _ h
  · rintro ⟨e, he, h1, rfl⟩
    exact (D.edge_ins e he _ h1 rfl).1

/-- The outputs are exactly the end points of the edges on the right side, with the labels of
these edges. -/
theorem mem_outs_iff (D : Diagram S) (y : ℝ) (w : S.Obj × ℤ) :
    (y, w) ∈ D.outs ↔ ∃ e ∈ D.edges, e.EndsAt (D.right, y) ∧ e.label = w := by
  constructor
  · intro h
    exact D.outs_edge _ h
  · rintro ⟨e, he, h1, rfl⟩
    exact (D.edge_outs e he _ h1 rfl).1

/-- At most one edge ends at a point of the left or of the right side: wires do not meet on
the sides, and no wire touches a side and goes on. -/
theorem eq_of_endsAt_side (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) {p : ℝ × ℝ} (hp : p.1 = D.left ∨ p.1 = D.right) (h : e.EndsAt p)
    (h' : e'.EndsAt p) : e = e' := by
  have hb : p ∉ D.boxes.map Prod.fst := by
    intro hp'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp'
    have := D.box_mem b hb
    rcases hp with hp | hp <;> linarith
  rcases h with h | h <;> rcases h' with h' | h'
  · exact D.src_inj e he e' he' (h.trans h'.symm) (by rw [h]; exact hb)
  · have := D.joint_mem e' he' e he (h'.trans h.symm)
    rw [h'] at this
    rcases hp with hp | hp <;> linarith
  · have := D.joint_mem e he e' he' (h.trans h'.symm)
    rw [h] at this
    rcases hp with hp | hp <;> linarith
  · exact D.tgt_inj e he e' he' (h.trans h'.symm) (by rw [h]; exact hb)

/-- A wire that starts on the left side enters the diagram running to the right: its winding
number there is even. -/
theorem even_of_src_left (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.src.1 = D.left) : Even e.num := by
  have h1 := (D.edge_ins e he e.src (Or.inl rfl) h).2
  have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).1
  exact even_of_lt D he (lt_of_le_of_ne (h ▸ h2) h1)

/-- A wire that ends on the left side leaves the diagram running to the left: its winding
number there is odd. -/
theorem odd_of_tgt_left (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.tgt.1 = D.left) : Odd e.num := by
  have h1 := (D.edge_ins e he e.tgt (Or.inr rfl) h).2
  have h2 := (D.edge_mem e he e.src (Or.inl rfl)).1
  exact odd_of_lt D he (lt_of_le_of_ne (h ▸ h2) (Ne.symm h1))

/-- A wire that ends on the right side leaves the diagram running to the right: its winding
number there is even. -/
theorem even_of_tgt_right (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.tgt.1 = D.right) : Even e.num := by
  have h1 := (D.edge_outs e he e.tgt (Or.inr rfl) h).2
  have h2 := (D.edge_mem e he e.src (Or.inl rfl)).2.1
  exact even_of_lt D he (lt_of_le_of_ne (h ▸ h2) h1)

/-- A wire that starts on the right side enters the diagram running to the left: its winding
number there is odd. -/
theorem odd_of_src_right (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.src.1 = D.right) : Odd e.num := by
  have h1 := (D.edge_outs e he e.src (Or.inl rfl) h).2
  have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).2.1
  exact odd_of_lt D he (lt_of_le_of_ne (h ▸ h2) (Ne.symm h1))

/-- The inputs of a diagram, and so its domain, are determined by its edges and its left
side. -/
theorem ins_eq_of_edges_eq (D D' : Diagram S) (h : D.edges = D'.edges) (hl : D.left = D'.left) :
    D.ins = D'.ins ∧ D.dom = D'.dom := by
  have hmem : ∀ x, x ∈ D.ins ↔ x ∈ D'.ins := by
    rintro ⟨y, w⟩
    rw [mem_ins_iff, mem_ins_iff, h, hl]
  have hnd : ∀ D : Diagram S, D.ins.Nodup := fun D =>
    D.ins_sorted.imp fun {a b} hab hab' => by rw [hab'] at hab; exact lt_irrefl _ hab
  have : D.ins = D'.ins := ((List.perm_ext_iff_of_nodup (hnd D) (hnd D')).2 hmem).eq_of_pairwise
    (fun a b _ _ h1 h2 => absurd h1 (lt_asymm h2)) D.ins_sorted D'.ins_sorted
  exact ⟨this, by rw [Diagram.dom, Diagram.dom, this]⟩

/-- The outputs of a diagram, and so its codomain, are determined by its edges and its right
side. -/
theorem outs_eq_of_edges_eq (D D' : Diagram S) (h : D.edges = D'.edges)
    (hr : D.right = D'.right) : D.outs = D'.outs ∧ D.cod = D'.cod := by
  have hmem : ∀ x, x ∈ D.outs ↔ x ∈ D'.outs := by
    rintro ⟨y, w⟩
    rw [mem_outs_iff, mem_outs_iff, h, hr]
  have hnd : ∀ D : Diagram S, D.outs.Nodup := fun D =>
    D.outs_sorted.imp fun {a b} hab hab' => by rw [hab'] at hab; exact lt_irrefl _ hab
  have : D.outs = D'.outs :=
    ((List.perm_ext_iff_of_nodup (hnd D) (hnd D')).2 hmem).eq_of_pairwise
      (fun a b _ _ h1 h2 => absurd h1 (lt_asymm h2)) D.outs_sorted D'.outs_sorted
  exact ⟨this, by rw [Diagram.cod, Diagram.cod, this]⟩

/-! ### Boxes -/

/-- A box is not rotated: an edge that joins a box to a point on its left carries the label of
one of the wires of the domain of its morphism variable. -/
theorem label_mem_wires_dom (D : Diagram S) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes)
    {e : Edge S.Obj} (he : e ∈ D.edges) {q : ℝ × ℝ} (hj : e.Joins b.1 q) (hq : q.1 < b.1.1) :
    e.label ∈ (S.dom b.2).wires := by
  obtain ⟨l, hl, -, -, h4⟩ := D.box_dom b hb
  rw [← hl]
  exact List.mem_map.2 ⟨_, h4 e he q hj (by linarith), rfl⟩

/-- An edge that joins a box to a point on its right carries the label of one of the wires of
the codomain of its morphism variable. -/
theorem label_mem_wires_cod (D : Diagram S) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes)
    {e : Edge S.Obj} (he : e ∈ D.edges) {q : ℝ × ℝ} (hj : e.Joins b.1 q) (hq : b.1.1 < q.1) :
    e.label ∈ (S.cod b.2).wires := by
  obtain ⟨l, hl, -, -, h4⟩ := D.box_cod b hb
  rw [← hl]
  exact List.mem_map.2 ⟨_, h4 e he q hj (by linarith), rfl⟩

/-- The far end of an edge at a box lies on its left or on its right, never straight above or
below it. -/
theorem ne_of_joins_box (D : Diagram S) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes)
    {e : Edge S.Obj} (he : e ∈ D.edges) {q : ℝ × ℝ} (hj : e.Joins b.1 q) : q.1 ≠ b.1.1 := by
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := D.box_side b hb e he (Or.inl h1)
    rw [h1, h2] at this
    exact Ne.symm this
  · have := D.box_side b hb e he (Or.inr h2)
    rw [h1, h2] at this
    exact this

/-- An input leg of a box with an even winding number arrives at the box, and one with an odd
winding number leaves it: the leg for a dual object is directed away from the box. -/
theorem tgt_eq_iff_even_of_left_leg (D : Diagram S) {b : (ℝ × ℝ) × S.Mor}
    {e : Edge S.Obj} (he : e ∈ D.edges) {q : ℝ × ℝ} (hj : e.Joins b.1 q) (hq : q.1 < b.1.1) :
    (e.tgt = b.1 ↔ Even e.num) ∧ (e.src = b.1 ↔ Odd e.num) := by
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ho : Odd e.num := odd_of_lt D he (by rw [h1, h2]; exact hq)
    have hne : e.tgt ≠ b.1 := by
      rw [h2]
      intro h
      rw [h] at hq
      exact lt_irrefl _ hq
    exact ⟨⟨fun h => absurd h hne, fun h => absurd h (Int.not_even_iff_odd.2 ho)⟩,
      ⟨fun _ => ho, fun _ => h1⟩⟩
  · have hev : Even e.num := even_of_lt D he (by rw [h1, h2]; exact hq)
    have hne : e.src ≠ b.1 := by
      rw [h1]
      intro h
      rw [h] at hq
      exact lt_irrefl _ hq
    exact ⟨⟨fun _ => hev, fun _ => h2⟩,
      ⟨fun h => absurd h hne, fun h => absurd hev (Int.not_even_iff_odd.2 h)⟩⟩

/-- The input legs of a box are read from top to bottom: when the domain of its morphism
variable has two wires with different labels, the leg with the first label lies above the leg
with the second label. -/
theorem cross_pos_of_left_legs (D : Diagram S) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes)
    {w₁ w₂ : S.Obj × ℤ} (hw : (S.dom b.2).wires = [w₁, w₂]) (hne : w₁ ≠ w₂)
    {e₁ e₂ : Edge S.Obj} (he₁ : e₁ ∈ D.edges) (he₂ : e₂ ∈ D.edges) {q₁ q₂ : ℝ × ℝ}
    (hj₁ : e₁.Joins b.1 q₁) (hj₂ : e₂.Joins b.1 q₂) (hq₁ : q₁.1 < b.1.1) (hq₂ : q₂.1 < b.1.1)
    (hl₁ : e₁.label = w₁) (hl₂ : e₂.label = w₂) : 0 < cross (q₁ - b.1) (q₂ - b.1) := by
  obtain ⟨l, hl, hp, -, h4⟩ := D.box_dom b hb
  have m1 := h4 e₁ he₁ q₁ hj₁ (by linarith)
  have m2 := h4 e₂ he₂ q₂ hj₂ (by linarith)
  rw [hl₁] at m1
  rw [hl₂] at m2
  rw [hw] at hl
  have hlen : l.length = 2 := by simpa using congrArg List.length hl
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
  obtain ⟨hx, hy⟩ := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m1 m2
  have e1 : x = (q₁, w₁) := by
    rcases m1 with m1 | m1
    · exact m1.symm
    · rw [← m1] at hy
      exact absurd hy hne
  have e2 : y = (q₂, w₂) := by
    rcases m2 with m2 | m2
    · rw [← m2] at hx
      exact absurd hx.symm hne
    · exact m2.symm
  subst e1 e2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at hp
  linarith

/-- The diagram of a box: when every edge joins the box `b` to a point on the left or on the
right side of the rectangle, the inputs of the diagram carry, from top to bottom, the labels of
the wires of the domain of the morphism variable of `b`. -/
theorem dom_eq_wires_of_star (D : Diagram S) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes)
    (h : ∀ e ∈ D.edges, ∃ q, e.Joins b.1 q ∧ (q.1 = D.left ∨ q.1 = D.right)) :
    D.dom = (S.dom b.2).wires := by
  obtain ⟨l, hl, hp, h3, h4⟩ := D.box_dom b hb
  obtain ⟨hb1, hb2, -, -⟩ := D.box_mem b hb
  have hleft : ∀ x ∈ l, x.1.1 = D.left := by
    intro x hx
    obtain ⟨hx1, e, he, hj, -⟩ := h3 x hx
    obtain ⟨q, hq, hq'⟩ := h e he
    have hne := D.edge_ne e he
    have : x.1 = q := by
      rcases hj with ⟨j1, j2⟩ | ⟨j1, j2⟩ <;> rcases hq with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact j2.symm.trans k2
      · exact absurd (j1.trans k2.symm) hne
      · exact absurd (k1.trans j2.symm) hne
      · exact j1.symm.trans k1
    rcases hq' with hq' | hq'
    · rw [this]
      exact hq'
    · rw [this, hq'] at hx1
      linarith
  have hmem : ∀ x, x ∈ D.ins ↔ x ∈ l.map fun x => (x.1.2, x.2) := by
    rintro ⟨y, w⟩
    rw [mem_ins_iff, List.mem_map]
    constructor
    · rintro ⟨e, he, hend, hlab⟩
      obtain ⟨q, hq, -⟩ := h e he
      have hj : e.Joins b.1 (D.left, y) := by
        rcases hq with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases hend with hend | hend
        · rw [k1] at hend
          rw [hend] at hb1
          exact absurd hb1 (lt_irrefl _)
        · exact Or.inl ⟨k1, hend⟩
        · exact Or.inr ⟨hend, k2⟩
        · rw [k2] at hend
          rw [hend] at hb1
          exact absurd hb1 (lt_irrefl _)
      exact ⟨((D.left, y), e.label), h4 e he _ hj (by simp only; linarith), by rw [hlab]⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨-, e, he, hj, hlab⟩ := h3 x hx
      have h1 := hleft x hx
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      refine ⟨e, he, ?_, hlab⟩
      have : x.1 = (D.left, x.1.2) := Prod.ext h1 rfl
      rw [← this]
      rcases hj with ⟨-, j2⟩ | ⟨j1, -⟩
      · exact Or.inr j2
      · exact Or.inl j1
  have hs : (l.map fun x => (x.1.2, x.2)).Pairwise fun a c => c.1 < a.1 := by
    rw [List.pairwise_map]
    refine hp.imp_of_mem ?_
    intro a c ha hc hac
    have h1 := hleft a ha
    have h2 := hleft c hc
    simp only [cross, Prod.fst_sub, Prod.snd_sub, h1, h2] at hac
    by_contra hcon
    nlinarith [mul_nonneg (sub_nonneg.2 hb1.le) (sub_nonneg.2 (not_lt.1 hcon))]
  have hnd : ∀ {l' : List (ℝ × S.Obj × ℤ)}, (l'.Pairwise fun a c => c.1 < a.1) → l'.Nodup :=
    fun h => h.imp fun {a c} hac hac' => by rw [hac'] at hac; exact lt_irrefl _ hac
  have key : D.ins = l.map fun x => (x.1.2, x.2) :=
    ((List.perm_ext_iff_of_nodup (hnd D.ins_sorted) (hnd hs)).2 hmem).eq_of_pairwise
      (fun a c _ _ h1 h2 => absurd h1 (lt_asymm h2)) D.ins_sorted hs
  rw [Diagram.dom, key, ← hl, List.map_map]
  rfl

/-- The diagram of a box: when every edge joins the box `b` to a point on the left or on the
right side of the rectangle, the outputs of the diagram carry, from top to bottom, the labels
of the wires of the codomain of the morphism variable of `b`. -/
theorem cod_eq_wires_of_star (D : Diagram S) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes)
    (h : ∀ e ∈ D.edges, ∃ q, e.Joins b.1 q ∧ (q.1 = D.left ∨ q.1 = D.right)) :
    D.cod = (S.cod b.2).wires := by
  obtain ⟨l, hl, hp, h3, h4⟩ := D.box_cod b hb
  obtain ⟨hb1, hb2, -, -⟩ := D.box_mem b hb
  have hright : ∀ x ∈ l, x.1.1 = D.right := by
    intro x hx
    obtain ⟨hx1, e, he, hj, -⟩ := h3 x hx
    obtain ⟨q, hq, hq'⟩ := h e he
    have hne := D.edge_ne e he
    have : x.1 = q := by
      rcases hj with ⟨j1, j2⟩ | ⟨j1, j2⟩ <;> rcases hq with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact j2.symm.trans k2
      · exact absurd (j1.trans k2.symm) hne
      · exact absurd (k1.trans j2.symm) hne
      · exact j1.symm.trans k1
    rcases hq' with hq' | hq'
    · rw [this, hq'] at hx1
      linarith
    · rw [this]
      exact hq'
  have hmem : ∀ x, x ∈ D.outs ↔ x ∈ l.map fun x => (x.1.2, x.2) := by
    rintro ⟨y, w⟩
    rw [mem_outs_iff, List.mem_map]
    constructor
    · rintro ⟨e, he, hend, hlab⟩
      obtain ⟨q, hq, -⟩ := h e he
      have hj : e.Joins b.1 (D.right, y) := by
        rcases hq with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases hend with hend | hend
        · rw [k1] at hend
          rw [hend] at hb2
          exact absurd hb2 (lt_irrefl _)
        · exact Or.inl ⟨k1, hend⟩
        · exact Or.inr ⟨hend, k2⟩
        · rw [k2] at hend
          rw [hend] at hb2
          exact absurd hb2 (lt_irrefl _)
      exact ⟨((D.right, y), e.label), h4 e he _ hj (by simp only; linarith), by rw [hlab]⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨-, e, he, hj, hlab⟩ := h3 x hx
      have h1 := hright x hx
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      refine ⟨e, he, ?_, hlab⟩
      have : x.1 = (D.right, x.1.2) := Prod.ext h1 rfl
      rw [← this]
      rcases hj with ⟨-, j2⟩ | ⟨j1, -⟩
      · exact Or.inr j2
      · exact Or.inl j1
  have hs : (l.map fun x => (x.1.2, x.2)).Pairwise fun a c => c.1 < a.1 := by
    rw [List.pairwise_map]
    refine hp.imp_of_mem ?_
    intro a c ha hc hac
    have h1 := hright a ha
    have h2 := hright c hc
    simp only [cross, Prod.fst_sub, Prod.snd_sub, h1, h2] at hac
    by_contra hcon
    nlinarith [mul_nonneg (sub_nonneg.2 hb2.le) (sub_nonneg.2 (not_lt.1 hcon))]
  have hnd : ∀ {l' : List (ℝ × S.Obj × ℤ)}, (l'.Pairwise fun a c => c.1 < a.1) → l'.Nodup :=
    fun h => h.imp fun {a c} hac hac' => by rw [hac'] at hac; exact lt_irrefl _ hac
  have key : D.outs = l.map fun x => (x.1.2, x.2) :=
    ((List.perm_ext_iff_of_nodup (hnd D.outs_sorted) (hnd hs)).2 hmem).eq_of_pairwise
      (fun a c _ _ h1 h2 => absurd h1 (lt_asymm h2)) D.outs_sorted hs
  rw [Diagram.cod, key, ← hl, List.map_map]
  rfl

/-! ### Explicit diagrams -/

/-- The empty diagram: no wire and no box. -/
def emptyDiagram (S : Signature.{u}) : Diagram S where
  left := 0
  right := 1
  bottom := 0
  top := 1
  edges := []
  boxes := []
  ins := []
  outs := []
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by simp
  edge_runs := by simp
  edge_mem := by simp
  box_mem := by simp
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
  box_dom := by simp
  box_cod := by simp

/-- The empty diagram has no input and no output. -/
theorem emptyDiagram_dom_cod (S : Signature.{u}) :
    (emptyDiagram S).dom = [] ∧ (emptyDiagram S).cod = [] := ⟨rfl, rfl⟩

/-- The cap on the wire `(a, 0)`: the wire enters at the bottom left running right, turns
back counterclockwise at the point `(1, 1)` and leaves at the top left with the winding
number `1`. -/
def capDiagram (a : S.Obj) : Diagram S where
  left := 0
  right := 2
  bottom := -1
  top := 3
  edges := [((0, 0), (1, 1), a, 0), ((1, 1), (0, 2), a, 1)]
  boxes := []
  ins := [(2, a, 1), (0, a, 0)]
  outs := []
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  edge_runs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt, Edge.num, Runs, Forward]
    norm_num
  edge_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, or_imp, forall_and, forall_eq']
    norm_num
  box_mem := by simp
  planar := pairwise_meet_only_at_ends _ Edge.src Edge.tgt (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, orient, dotp, Edge.src,
      Edge.tgt]
    norm_num)
  box_planar := by simp
  joint_tgt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt, Edge.obj, Edge.num, Turn, cross]
    norm_num
  joint_src := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt]
    norm_num
  tgt_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.tgt]
    norm_num
  src_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src]
    norm_num
  joint_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  ins_sorted := by norm_num
  outs_sorted := by simp
  ins_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj,
      Edge.num]
    norm_num
  outs_edge := by simp
  edge_ins := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  edge_outs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The inputs of the cap, from top to bottom: the wire `(a, 1)`, then the wire `(a, 0)`. -/
theorem capDiagram_dom (a : S.Obj) : (capDiagram a : Diagram S).dom = [(a, 1), (a, 0)] := rfl

/-- The cap has no output. -/
theorem capDiagram_cod (a : S.Obj) : (capDiagram a : Diagram S).cod = [] := rfl

/-- The cup on the wire `(a, 0)`: the wire enters at the bottom right running left with the
winding number `1`, turns back clockwise at the point `(1, 1)` and leaves at the top right with
the winding number `0`. -/
def cupDiagram (a : S.Obj) : Diagram S where
  left := 0
  right := 2
  bottom := -1
  top := 3
  edges := [((2, 0), (1, 1), a, 1), ((1, 1), (2, 2), a, 0)]
  boxes := []
  ins := []
  outs := [(2, a, 0), (0, a, 1)]
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  edge_runs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt, Edge.num, Runs, Forward]
    norm_num
  edge_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, or_imp, forall_and, forall_eq']
    norm_num
  box_mem := by simp
  planar := pairwise_meet_only_at_ends _ Edge.src Edge.tgt (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, orient, dotp, Edge.src,
      Edge.tgt]
    norm_num)
  box_planar := by simp
  joint_tgt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt, Edge.obj, Edge.num, Turn, cross]
    norm_num
  joint_src := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt]
    norm_num
  tgt_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.tgt]
    norm_num
  src_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src]
    norm_num
  joint_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  ins_sorted := by simp
  outs_sorted := by norm_num
  ins_edge := by simp
  outs_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj,
      Edge.num]
    norm_num
  edge_ins := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  edge_outs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The cup has no input. -/
theorem cupDiagram_dom (a : S.Obj) : (cupDiagram a : Diagram S).dom = [] := rfl

/-- The outputs of the cup, from top to bottom: the wire `(a, 0)`, then the wire `(a, 1)`. -/
theorem cupDiagram_cod (a : S.Obj) : (cupDiagram a : Diagram S).cod = [(a, 0), (a, 1)] := rfl

/-- A straight wire with the winding number `1`: it runs from the right side to the left
side. -/
def leftWire (a : S.Obj) : Diagram S where
  left := 0
  right := 1
  bottom := -1
  top := 1
  edges := [((1, 0), (0, 0), a, 1)]
  boxes := []
  ins := [(0, a, 1)]
  outs := [(0, a, 1)]
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.src, Edge.tgt]
    norm_num
  edge_runs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.src, Edge.tgt, Edge.num,
      Runs, Forward]
    norm_num
  edge_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, or_imp, forall_and, forall_eq']
    norm_num
  box_mem := by simp
  planar := by simp
  box_planar := by simp
  joint_tgt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left, Edge.src,
      Edge.tgt]
    norm_num
  joint_src := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left, Edge.src,
      Edge.tgt]
    norm_num
  tgt_inj := by simp
  src_inj := by simp
  joint_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.src, Edge.tgt]
    norm_num
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left, Edge.EndsAt,
      Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  outs_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left, Edge.EndsAt,
      Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  edge_ins := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  edge_outs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The wire running to the left has the wire `(a, 1)` as its only input and as its only
output. -/
theorem leftWire_dom_cod (a : S.Obj) :
    (leftWire a : Diagram S).dom = [(a, 1)] ∧ (leftWire a : Diagram S).cod = [(a, 1)] :=
  ⟨rfl, rfl⟩

/-- The zig-zag on the wire `(a, 0)`: the wire enters at the bottom left, turns back
counterclockwise at `(2, 0)`, runs to the left with the winding number `1`, turns back
clockwise at `(1, 1)` and leaves at the top right with the winding number `0`. -/
def zigzagDiagram (a : S.Obj) : Diagram S where
  left := 0
  right := 3
  bottom := -1
  top := 2
  edges := [((0, 0), (2, 0), a, 0), ((2, 0), (1, 1), a, 1), ((1, 1), (3, 1), a, 0)]
  boxes := []
  ins := [(0, a, 0)]
  outs := [(1, a, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  edge_runs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt, Edge.num, Runs, Forward]
    norm_num
  edge_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, or_imp, forall_and, forall_eq']
    norm_num
  box_mem := by simp
  planar := pairwise_meet_only_at_ends _ Edge.src Edge.tgt (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, orient, dotp,
      Edge.src, Edge.tgt]
    norm_num)
  box_planar := by simp
  joint_tgt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt, Edge.obj, Edge.num, Turn, cross]
    norm_num
  joint_src := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt]
    norm_num
  tgt_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.tgt]
    norm_num
  src_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src]
    norm_num
  joint_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  outs_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  edge_ins := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  edge_outs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The zig-zag has the wire `(a, 0)` as its only input and as its only output. -/
theorem zigzagDiagram_dom_cod (a : S.Obj) :
    (zigzagDiagram a : Diagram S).dom = [(a, 0)] ∧ (zigzagDiagram a : Diagram S).cod = [(a, 0)] :=
  ⟨rfl, rfl⟩

/-- A wire with a vertical edge that points up: the wire `(a, 0)` enters at the bottom left,
climbs straight up from `(1, 0)` to `(1, 1)` and leaves at the top right.  The vertical edge
counts as running to the right, so the winding number stays `0`. -/
def stepUpDiagram (a : S.Obj) : Diagram S where
  left := 0
  right := 2
  bottom := -1
  top := 2
  edges := [((0, 0), (1, 0), a, 0), ((1, 0), (1, 1), a, 0), ((1, 1), (2, 1), a, 0)]
  boxes := []
  ins := [(0, a, 0)]
  outs := [(1, a, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  edge_runs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt, Edge.num, Runs, Forward]
    norm_num
  edge_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, or_imp, forall_and, forall_eq']
    norm_num
  box_mem := by simp
  planar := pairwise_meet_only_at_ends _ Edge.src Edge.tgt (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, orient, dotp,
      Edge.src, Edge.tgt]
    norm_num)
  box_planar := by simp
  joint_tgt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt, Edge.obj, Edge.num, Turn, cross]
    norm_num
  joint_src := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt]
    norm_num
  tgt_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.tgt]
    norm_num
  src_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src]
    norm_num
  joint_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  outs_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  edge_ins := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  edge_outs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The wire with a vertical edge that points up has the wire `(a, 0)` as its only input and
as its only output. -/
theorem stepUpDiagram_dom_cod (a : S.Obj) :
    (stepUpDiagram a : Diagram S).dom = [(a, 0)] ∧ (stepUpDiagram a : Diagram S).cod = [(a, 0)] :=
  ⟨rfl, rfl⟩

/-- A wire with a vertical edge that points down: the wire `(a, 0)` enters at the top left,
drops straight down from `(1, 1)` to `(1, 0)` and leaves at the bottom right.  The vertical
edge counts as running to the left: the winding number goes down to `-1` at the clockwise turn
and back up to `0` at the counterclockwise turn. -/
def stepDownDiagram (a : S.Obj) : Diagram S where
  left := 0
  right := 2
  bottom := -1
  top := 2
  edges := [((0, 1), (1, 1), a, 0), ((1, 1), (1, 0), a, -1), ((1, 0), (2, 0), a, 0)]
  boxes := []
  ins := [(1, a, 0)]
  outs := [(0, a, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  edge_runs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt, Edge.num, Runs, Forward]
    norm_num
  edge_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, or_imp, forall_and, forall_eq']
    norm_num
  box_mem := by simp
  planar := pairwise_meet_only_at_ends _ Edge.src Edge.tgt (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, orient, dotp,
      Edge.src, Edge.tgt]
    norm_num)
  box_planar := by simp
  joint_tgt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt, Edge.obj, Edge.num, Turn, cross]
    norm_num
  joint_src := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt]
    norm_num
  tgt_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.tgt]
    norm_num
  src_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src]
    norm_num
  joint_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  outs_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  edge_ins := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  edge_outs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The wire with a vertical edge that points down has the wire `(a, 0)` as its only input and
as its only output. -/
theorem stepDownDiagram_dom_cod (a : S.Obj) :
    (stepDownDiagram a : Diagram S).dom = [(a, 0)] ∧
      (stepDownDiagram a : Diagram S).cod = [(a, 0)] :=
  ⟨rfl, rfl⟩

/-- A signature with two object variables, `true` and `false`, and one morphism variable `f`
from `true* ⊗ false` to `true`. -/
def boxSig : Signature.{0} where
  Obj := Bool
  Mor := Unit
  dom := fun _ => .tensor (.rightDual (.var true)) (.var false)
  cod := fun _ => .var true

/-- The wires of the domain of `f`, the dual of `true` with the winding number `1` and then
`false`, and the wire of its codomain. -/
theorem boxSig_wires :
    (boxSig.dom ()).wires = [(true, 1), (false, 0)] ∧ (boxSig.cod ()).wires = [(true, 0)] :=
  ⟨rfl, rfl⟩

/-- The box `f` at the point `(1, 0)` with straight legs.  On its left the upper leg, for
`true*`, leaves the box and runs to the left side, and the lower leg, for `false`, arrives from
the left side; on its right the leg for `true` runs to the right side. -/
def boxDiagram : Diagram boxSig where
  left := 0
  right := 2
  bottom := -2
  top := 2
  edges := [((1, 0), (0, 1), true, 1), ((0, -1), (1, 0), false, 0), ((1, 0), (2, 0), true, 0)]
  boxes := [((1, 0), ())]
  ins := [(1, true, 1), (-1, false, 0)]
  outs := [(0, true, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  edge_runs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt, Edge.num, Runs, Forward]
    norm_num
  edge_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, or_imp, forall_and, forall_eq']
    norm_num
  box_mem := by norm_num
  planar := pairwise_meet_only_at_ends _ Edge.src Edge.tgt (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, orient, dotp,
      Edge.src, Edge.tgt]
    norm_num)
  box_planar := by norm_num [Edge.EndsAt, Edge.src, Edge.tgt]
  joint_tgt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt, Edge.obj, Edge.num, Turn, cross]
    norm_num
  joint_src := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt]
    norm_num
  tgt_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.tgt]
    norm_num
  src_inj := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src]
    norm_num
  joint_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  ins_sorted := by norm_num
  outs_sorted := by norm_num
  ins_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj,
      Edge.num]
    norm_num
  outs_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  edge_ins := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  edge_outs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  box_side := by norm_num [Edge.EndsAt, Edge.src, Edge.tgt]
  box_dom := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    refine ⟨[((0, 1), true, 1), ((0, -1), false, 0)], rfl, ?_, ?_, ?_⟩
    · norm_num [cross]
    · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp,
        forall_and]
  box_cod := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    refine ⟨[((2, 0), true, 0)], rfl, ?_, ?_, ?_⟩
    · norm_num
    · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp,
        forall_and]

/-- The inputs of the diagram of the box `f` carry, from top to bottom, the labels of the wires
of the domain of `f`, and its output carries the label of the wire of the codomain of `f`. -/
theorem boxDiagram_dom_cod :
    boxDiagram.dom = (boxSig.dom ()).wires ∧ boxDiagram.cod = (boxSig.cod ()).wires :=
  ⟨rfl, rfl⟩

/-- Every edge of the diagram of the box `f` joins the box to a point on the left or on the
right side of the rectangle: `dom_eq_wires_of_star` and `cod_eq_wires_of_star` apply to it. -/
theorem boxDiagram_star : ∀ e ∈ boxDiagram.edges, ∃ q, e.Joins ((1, 0) : ℝ × ℝ) q ∧
    (q.1 = boxDiagram.left ∨ q.1 = boxDiagram.right) := by
  intro e he
  simp only [boxDiagram, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨(0, 1), Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  · exact ⟨(0, -1), Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩
  · exact ⟨(2, 0), Or.inl ⟨rfl, rfl⟩, Or.inr rfl⟩

/-- The signature of a monoid: one object variable `A`, a unit `I ⟶ A`, the morphism variable
`false`, and a multiplication `A ⊗ A ⟶ A`, the morphism variable `true`. -/
def monoidSig : Signature.{0} where
  Obj := Unit
  Mor := Bool
  dom := fun f => bif f then .tensor (.var ()) (.var ()) else .unit
  cod := fun _ => .var ()

/-- **Several wires may arrive at a box, and a wire may begin at one**: there is a diagram from `A`
to `A` in which the wire `A` is multiplied with the unit. -/
theorem exists_monoidDiagram :
    ∃ D : Diagram monoidSig, D.dom = [((), 0)] ∧ D.cod = [((), 0)] ∧
      D.boxes.map Prod.snd = [false, true] := by
  refine ⟨{
    left := 0
    right := 3
    bottom := -2
    top := 2
    edges := [((0, 1), (2, 0), (), 0), ((1, -1), (2, 0), (), 0), ((2, 0), (3, 0), (), 0)]
    boxes := [((1, -1), false), ((2, 0), true)]
    ins := [(1, (), 0)]
    outs := [(0, (), 0)]
    left_lt_right := by norm_num
    bottom_lt_top := by norm_num
    edges_nodup := by simp
    boxes_nodup := by simp
    edge_ne := ?_
    edge_runs := ?_
    edge_mem := ?_
    box_mem := by norm_num
    planar := ?_
    box_planar := ?_
    joint_tgt := ?_
    joint_src := ?_
    tgt_inj := ?_
    src_inj := ?_
    joint_mem := ?_
    ins_sorted := by norm_num
    outs_sorted := by norm_num
    ins_edge := ?_
    outs_edge := ?_
    edge_ins := ?_
    edge_outs := ?_
    box_side := ?_
    box_dom := ?_
    box_cod := ?_ }, rfl, rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt, Edge.num, Runs, Forward]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, or_imp, forall_and, forall_eq']
    norm_num
  · exact pairwise_meet_only_at_ends _ Edge.src Edge.tgt (by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, orient, dotp,
        Edge.src, Edge.tgt]
      norm_num)
  · intro b hb e he h
    obtain ⟨t, h0, h1, hx, hy⟩ := mem_segment_iff_exists.1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb he
    rcases hb with rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
      simp only [Edge.EndsAt, Edge.src, Edge.tgt] at hx hy ⊢ <;> norm_num
    all_goals (norm_num at hx hy <;> linarith)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt, Edge.obj, Edge.num, Turn, cross]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.src, Edge.tgt]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.tgt]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Edge.src,
      Edge.tgt]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      exists_eq_or_imp, exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj,
      Edge.num]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_or_imp,
      exists_eq_left, Edge.EndsAt, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  · norm_num [Edge.EndsAt, Edge.src, Edge.tgt]
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · refine ⟨[], rfl, ?_, ?_, ?_⟩
      · norm_num
      · norm_num
      · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp,
          forall_and]
    · refine ⟨[((0, 1), (), 0), ((1, -1), (), 0)], rfl, ?_, ?_, ?_⟩
      · norm_num [cross]
      · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
      · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp,
          forall_and]
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · refine ⟨[((2, 0), (), 0)], rfl, ?_, ?_, ?_⟩
      · norm_num
      · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
      · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp,
          forall_and]
    · refine ⟨[((3, 0), (), 0)], rfl, ?_, ?_, ?_⟩
      · norm_num
      · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
      · norm_num [Edge.Joins, Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp,
          forall_and]

/-! ### Boxes and edges are not drawn twice, and no wire passes through a box -/

/-- No wire passes through a box: a box at the point `(1, 0)`, an interior point of the edge
from `(0, 0)` to `(2, 0)`, is never a box of a diagram with this edge, whatever its morphism
variable, even one without inputs and outputs. -/
theorem not_box_on_edge (D : Diagram S) (a : S.Obj) (n : ℤ) (f : S.Mor) :
    ¬ (((0, 0), (2, 0), a, n) ∈ D.edges ∧ ((1, 0), f) ∈ D.boxes) := by
  rintro ⟨h1, h2⟩
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ)) :=
    mem_segment_iff_exists.2 ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rcases D.box_planar _ h2 _ h1 hp with h | h <;> norm_num [Edge.src, Edge.tgt] at h

/-- Two boxes never lie at the same point: a box of a diagram is determined by its point. -/
theorem box_eq_of_fst_eq (D : Diagram S) {b b' : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes)
    (hb' : b' ∈ D.boxes) (h : b.1 = b'.1) : b = b' :=
  List.inj_on_of_nodup_map D.boxes_nodup hb hb' h

/-- The lists of edges and of boxes of a diagram have no repetition: a diagram all of whose
edges are equal has one edge at most, and likewise for its boxes. -/
theorem length_le_one_of_forall_eq (D : Diagram S) :
    (∀ e : Edge S.Obj, (∀ e' ∈ D.edges, e' = e) → D.edges.length ≤ 1) ∧
      ∀ b : (ℝ × ℝ) × S.Mor, (∀ b' ∈ D.boxes, b' = b) → D.boxes.length ≤ 1 := by
  have key : ∀ {β : Type u} (l : List β), l.Nodup → ∀ x, (∀ y ∈ l, y = x) → l.length ≤ 1 := by
    intro β l hl x hx
    match l, hl, hx with
    | [], _, _ => simp
    | [_], _, _ => simp
    | y :: z :: l, hl, hx =>
      have h1 := hx y (by simp)
      have h2 := hx z (by simp)
      rw [List.nodup_cons] at hl
      exact absurd (by rw [h1, h2]; simp) hl.1
  exact ⟨key _ D.edges_nodup, key _ (D.boxes_nodup.of_map _)⟩

/-! ### The rectangle contains the diagram -/

/-- Every point of an edge of a diagram lies in its rectangle, strictly between the lower and
the upper side. -/
theorem mem_frame_of_mem_segment (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ e.src e.tgt) :
    D.left ≤ p.1 ∧ p.1 ≤ D.right ∧ D.bottom < p.2 ∧ p.2 < D.top := by
  obtain ⟨a1, a2, a3, a4⟩ := D.edge_mem e he e.src (Or.inl rfl)
  obtain ⟨b1, b2, b3, b4⟩ := D.edge_mem e he e.tgt (Or.inr rfl)
  have h1 := affine_nonpos_of_mem_segment hp (-1) 0 D.left (by linarith) (by linarith)
  have h2 := affine_nonpos_of_mem_segment hp 1 0 (-D.right) (by linarith) (by linarith)
  have h3 := affine_pos_of_mem_segment hp 0 1 (-D.bottom) (by linarith) (by linarith)
  have h4 := affine_pos_of_mem_segment hp 0 (-1) D.top (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A diagram has no box on the boundary of its rectangle, and no edge of a diagram ends on the
upper or on the lower side. -/
theorem not_mem_boundary (D : Diagram S) (x y : ℝ) (f : S.Mor) :
    ((x, D.top), f) ∉ D.boxes ∧ ((x, D.bottom), f) ∉ D.boxes ∧ ((D.left, y), f) ∉ D.boxes ∧
      ((D.right, y), f) ∉ D.boxes ∧
      ∀ e ∈ D.edges, ¬ e.EndsAt (x, D.top) ∧ ¬ e.EndsAt (x, D.bottom) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact lt_irrefl _ (D.box_mem _ h).2.2.2
  · exact lt_irrefl _ (D.box_mem _ h).2.2.1
  · exact lt_irrefl _ (D.box_mem _ h).1
  · exact lt_irrefl _ (D.box_mem _ h).2.1
  · exact lt_irrefl _ (D.edge_mem e he _ h).2.2.2
  · exact lt_irrefl _ (D.edge_mem e he _ h).2.2.1

/-- Diagrams drawn one above the other do not meet: when the upper side of `E` is not above the
lower side of `D`, an edge of `D` and an edge of `E` have no common point, and no box of one
diagram lies on an edge of the other. -/
theorem disjoint_of_top_le_bottom (D E : Diagram S) (h : E.top ≤ D.bottom) :
    (∀ e ∈ D.edges, ∀ e' ∈ E.edges, ∀ p ∈ segment ℝ e.src e.tgt,
      p ∉ segment ℝ e'.src e'.tgt) ∧
    (∀ b ∈ D.boxes, ∀ e' ∈ E.edges, b.1 ∉ segment ℝ e'.src e'.tgt) ∧
    ∀ b ∈ E.boxes, ∀ e ∈ D.edges, b.1 ∉ segment ℝ e.src e.tgt := by
  refine ⟨fun e he e' he' p hp hp' => ?_, fun b hb e' he' hp => ?_, fun b hb e he hp => ?_⟩
  · have h1 := (mem_frame_of_mem_segment D he hp).2.2.1
    have h2 := (mem_frame_of_mem_segment E he' hp').2.2.2
    linarith
  · have h1 := (D.box_mem b hb).2.2.1
    have h2 := (mem_frame_of_mem_segment E he' hp).2.2.2
    linarith
  · have h1 := (E.box_mem b hb).2.2.2
    have h2 := (mem_frame_of_mem_segment D he hp).2.2.1
    linarith

/-! ### Wires do not close up -/

/-- Where a wire goes on running to the left, its winding number does not change. -/
theorem num_eq_of_left_left (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) (h : e.tgt = e'.src) (hb : e.tgt ∉ D.boxes.map Prod.fst)
    (hl : e.tgt.1 < e.src.1) (hl' : e'.tgt.1 < e'.src.1) : e'.num = e.num := by
  have h1 := odd_of_lt D he hl
  have h2 := odd_of_lt D he' hl'
  rcases (turn_of_consecutive D he he' h hb).2 with h3 | ⟨h3, -⟩ | ⟨h3, -⟩
  · exact h3
  · rw [h3] at h2
    exact absurd h2 (Int.not_odd_iff_even.2 h1.add_one)
  · rw [h3] at h2
    exact absurd h2 (Int.not_odd_iff_even.2 (h1.sub_odd odd_one))

/-- No wire of a diagram closes up to a loop, and none runs on for ever: there is no infinite
sequence of edges of a diagram in which every edge ends, away from the boxes, where the next
one starts.  A closed wire would give such a sequence, running round and round. -/
theorem not_exists_closed_wire (D : Diagram S) :
    ¬ ∃ c : ℕ → Edge S.Obj, ∀ k, c k ∈ D.edges ∧ (c k).tgt = (c (k + 1)).src ∧
      (c k).tgt ∉ D.boxes.map Prod.fst :=
  D.not_exists_chain

/-- Closed wires alone do not make a diagram: a diagram without boxes, inputs and outputs has
no edges. -/
theorem edges_eq_nil_of_closed (D : Diagram S) (hb : D.boxes = []) (hi : D.ins = [])
    (ho : D.outs = []) : D.edges = [] :=
  D.edges_eq_nil_of_boxes_eq_nil hb hi ho

/-! ### Inputs, outputs and the double dual -/

/-- The domain and the codomain of a diagram list the wires of its inputs and of its outputs,
from top to bottom, without their heights. -/
theorem dom_cod_eq_map (D : Diagram S) :
    D.dom = D.ins.map Prod.snd ∧ D.cod = D.outs.map Prod.snd :=
  ⟨rfl, rfl⟩

/-- The inputs of the cap with their heights: the wire comes back on the left side at the
height `2`, above the point at the height `0` where it enters. -/
theorem capDiagram_ins (a : S.Obj) :
    (capDiagram a : Diagram S).ins = [(2, a, 1), (0, a, 0)] ∧
      (capDiagram a : Diagram S).outs = [] :=
  ⟨rfl, rfl⟩

/-- The outputs of the cup with their heights: the wire leaves on the right side at the
height `2`, above the point at the height `0` where it enters running to the left. -/
theorem cupDiagram_outs (a : S.Obj) :
    (cupDiagram a : Diagram S).outs = [(2, a, 0), (0, a, 1)] ∧
      (cupDiagram a : Diagram S).ins = [] :=
  ⟨rfl, rfl⟩

/-- A straight wire with the winding number `2`: it runs from the left side to the right side,
as a wire with the winding number `0` does, and stands for the double dual. -/
def doubleDualWire (a : S.Obj) : Diagram S where
  left := 0
  right := 1
  bottom := -1
  top := 1
  edges := [((0, 0), (1, 0), a, 2)]
  boxes := []
  ins := [(0, a, 2)]
  outs := [(0, a, 2)]
  left_lt_right := by norm_num
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.src, Edge.tgt]
    norm_num
  edge_runs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.src, Edge.tgt, Edge.num,
      Runs, Forward]
    norm_num
  edge_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, or_imp, forall_and, forall_eq']
    norm_num
  box_mem := by simp
  planar := by simp
  box_planar := by simp
  joint_tgt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left, Edge.src,
      Edge.tgt]
    norm_num
  joint_src := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left, Edge.src,
      Edge.tgt]
    norm_num
  tgt_inj := by simp
  src_inj := by simp
  joint_mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.src, Edge.tgt]
    norm_num
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left, Edge.EndsAt,
      Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  outs_edge := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left, Edge.EndsAt,
      Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    norm_num
  edge_ins := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  edge_outs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Edge.EndsAt, Edge.src,
      Edge.tgt, Edge.label, Edge.obj, Edge.num, or_imp, forall_and, forall_eq']
    norm_num
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The wire with the winding number `2` has the wire `(a, 2)`, the double dual of `(a, 0)`, as
its only input and as its only output. -/
theorem doubleDualWire_dom_cod (a : S.Obj) :
    (doubleDualWire a : Diagram S).dom = [(a, 2)] ∧ (doubleDualWire a : Diagram S).cod = [(a, 2)] :=
  ⟨rfl, rfl⟩

/-- A diagram without boxes with one input and one output has the same wire at both: along a
wire from the left side to the right side the turns cancel. -/
theorem eq_of_boxes_eq_nil (D : Diagram S) (hb : D.boxes = []) {x y : S.Obj × ℤ}
    (hx : D.dom = [x]) (hy : D.cod = [y]) : x = y :=
  D.eq_of_dom_cod_singleton hb hx hy

/-- An object is not its double dual: no diagram without boxes has the wire `(a, 0)` as its
only input and the wire `(a, 2)` as its only output. -/
theorem not_exists_doubleDual (a : S.Obj) :
    ¬ ∃ D : Diagram S, D.boxes = [] ∧ D.dom = [(a, 0)] ∧ D.cod = [(a, 2)] := by
  rintro ⟨D, hb, hx, hy⟩
  have h := congrArg Prod.snd (D.eq_of_dom_cod_singleton hb hx hy)
  norm_num at h

end Autonomous.DiagramSanity
