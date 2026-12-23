/-
Tests for winding-number labellings.
-/
import Canon.Autonomous.WindingLabelling
import Canon.Autonomous.Diagram.Sanity
import Canon.Autonomous.Signature.Sanity

/-!
# Tests for winding-number labellings

* The rules: an edge that runs to the right has an even winding number and one that runs to the
  left an odd one; the number is kept where a wire keeps its direction, goes up by one at a
  counterclockwise half-turn and down by one at a clockwise half-turn; the legs of a box carry
  labels of its domain and codomain; the labels on a side are determined by the edges.
* The link with the diagrams of the library: the labels of a diagram are a winding-number
  labelling exactly for the terms whose wires are its domain and its codomain; and the planar
  string diagrams with a winding-number labelling are exactly the diagrams of the library.
* Examples: the straight wire of `n` right duals of `A`, with the winding number `n`, and of
  `n` left duals, with the winding number `-n`; the cap, the cup, the zig-zag, a box and the
  empty diagram; a wire with an edge that points straight up, which keeps the winding number
  `0`, and a wire with an edge that points straight down, which carries `-1` on that edge.
* What fails: a wire that runs to the right with an odd number, an edge that points straight
  down with an even number, a change of the object variable along a wire, a counterclockwise
  half-turn at which the number goes down or jumps by three, and the cap read from bottom to
  top.
* What is not a planar string diagram: two edges that meet head to head, a wire that ends in
  the interior, two edges that cross, and a rectangle of no width or of no height.
-/

namespace Autonomous.WindingLabellingSanity

universe u

open ObjTerm DiagramSanity

variable {S : Signature.{u}}

/-! ### Directions -/

/-- A vector and its opposite do not both run forward. -/
theorem not_forward_neg {v : ℝ × ℝ} (h : Forward v) : ¬ Forward (-v) := by
  rintro (h' | ⟨h1, h2⟩) <;> rcases h with h | ⟨h3, h4⟩ <;>
    simp only [Prod.fst_neg, Prod.snd_neg] at * <;> linarith

/-- A piece of wire runs forward exactly when its winding number is even. -/
theorem forward_iff_even {v : ℝ × ℝ} {n : ℤ} (h : Runs v n) : Forward v ↔ Even n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1, fun _ => h2⟩
  · refine ⟨fun h => absurd h2 (not_forward_neg h), fun h => absurd h ?_⟩
    exact Int.not_even_iff_odd.2 h1

/-- For two pieces of wire that run as their winding numbers say, the turning rule of the
diagrams of the library is the rule of the winding-number labellings. -/
theorem turn_iff {u v : ℝ × ℝ} {n m : ℤ} (hu : Runs u n) (hv : Runs v m) :
    Turn u n v m ↔ ((Forward u ↔ Forward v) ∧ m = n) ∨
      (¬ (Forward u ↔ Forward v) ∧
        ((0 < cross u v ∧ m = n + 1) ∨ (cross u v < 0 ∧ m = n - 1))) := by
  rw [forward_iff_even hu, forward_iff_even hv]
  constructor
  · rintro (rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨Iff.rfl, rfl⟩
    · exact Or.inr ⟨fun h' => iff_not_self (by rwa [Int.even_add_one] at h'), Or.inl ⟨h, rfl⟩⟩
    · exact Or.inr ⟨fun h' => iff_not_self (by rwa [Int.even_sub_one] at h'), Or.inr ⟨h, rfl⟩⟩
  · rintro (⟨-, h⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)

/-! ### The rules of a labelling -/

section Rules

variable {edges : List (Edge S.Obj)} {boxes : List ((ℝ × ℝ) × S.Mor)}
  {left right bottom top : ℝ} {X Y : ObjTerm S.Obj}

/-- An edge that runs from left to right carries an even winding number. -/
theorem even_of_lt (h : IsWindingLabelling edges boxes left right bottom top X Y) {e : Edge S.Obj}
    (he : e ∈ edges) (hlt : e.src.1 < e.tgt.1) : Even e.num :=
  (forward_iff_even (h.runs e he)).1 (Or.inl (by simpa using hlt))

/-- An edge that runs from right to left carries an odd winding number. -/
theorem odd_of_lt (h : IsWindingLabelling edges boxes left right bottom top X Y) {e : Edge S.Obj}
    (he : e ∈ edges) (hlt : e.tgt.1 < e.src.1) : Odd e.num := by
  rw [← Int.not_even_iff_odd, ← forward_iff_even (h.runs e he)]
  rintro (h' | ⟨h', -⟩) <;> simp only [Prod.fst_sub] at h' <;> linarith

/-- Where a wire keeps its direction, to the right or to the left, its winding number does not
change. -/
theorem num_eq_of_same_direction (h : IsWindingLabelling edges boxes left right bottom top X Y)
    {e e' : Edge S.Obj} (he : e ∈ edges) (he' : e' ∈ edges) (hj : e.tgt = e'.src)
    (hb : e.tgt ∉ boxes.map Prod.fst)
    (hd : (e.src.1 < e.tgt.1 ∧ e'.src.1 < e'.tgt.1) ∨ (e.tgt.1 < e.src.1 ∧ e'.tgt.1 < e'.src.1)) :
    e'.num = e.num := by
  rcases h.num_eq e he e' he' hj hb with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1
  · rw [forward_iff_even (h.runs e he), forward_iff_even (h.runs e' he')] at h1
    rcases hd with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact absurd ⟨fun _ => even_of_lt h he' h3, fun _ => even_of_lt h he h2⟩ h1
    · have := odd_of_lt h he h2
      have := odd_of_lt h he' h3
      exact absurd ⟨fun h4 => absurd h4 (Int.not_even_iff_odd.2 ‹Odd e.num›),
        fun h4 => absurd h4 (Int.not_even_iff_odd.2 ‹Odd e'.num›)⟩ h1

/-- Where a wire turns back, from the right to the left or from the left to the right, and the
turn is counterclockwise, its winding number goes up by one. -/
theorem num_eq_add_one_of_counterclockwise (h : IsWindingLabelling edges boxes left right bottom top X Y)
    {e e' : Edge S.Obj} (he : e ∈ edges) (he' : e' ∈ edges) (hj : e.tgt = e'.src)
    (hb : e.tgt ∉ boxes.map Prod.fst)
    (hd : (e.src.1 < e.tgt.1 ∧ e'.tgt.1 < e'.src.1) ∨ (e.tgt.1 < e.src.1 ∧ e'.src.1 < e'.tgt.1))
    (hc : 0 < cross (e.tgt - e.src) (e'.tgt - e'.src)) : e'.num = e.num + 1 := by
  rcases h.num_eq e he e' he' hj hb with ⟨h1, -⟩ | ⟨-, ⟨-, h1⟩ | ⟨h1, -⟩⟩
  · rw [forward_iff_even (h.runs e he), forward_iff_even (h.runs e' he')] at h1
    rcases hd with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact absurd (h1.1 (even_of_lt h he h2)) (Int.not_even_iff_odd.2 (odd_of_lt h he' h3))
    · exact absurd (h1.2 (even_of_lt h he' h3)) (Int.not_even_iff_odd.2 (odd_of_lt h he h2))
  · exact h1
  · exact absurd hc (not_lt.2 h1.le)

/-- Where a wire turns back and the turn is clockwise, its winding number goes down by one. -/
theorem num_eq_sub_one_of_clockwise (h : IsWindingLabelling edges boxes left right bottom top X Y)
    {e e' : Edge S.Obj} (he : e ∈ edges) (he' : e' ∈ edges) (hj : e.tgt = e'.src)
    (hb : e.tgt ∉ boxes.map Prod.fst)
    (hd : (e.src.1 < e.tgt.1 ∧ e'.tgt.1 < e'.src.1) ∨ (e.tgt.1 < e.src.1 ∧ e'.src.1 < e'.tgt.1))
    (hc : cross (e.tgt - e.src) (e'.tgt - e'.src) < 0) : e'.num = e.num - 1 := by
  rcases h.num_eq e he e' he' hj hb with ⟨h1, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h1⟩⟩
  · rw [forward_iff_even (h.runs e he), forward_iff_even (h.runs e' he')] at h1
    rcases hd with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact absurd (h1.1 (even_of_lt h he h2)) (Int.not_even_iff_odd.2 (odd_of_lt h he' h3))
    · exact absurd (h1.2 (even_of_lt h he' h3)) (Int.not_even_iff_odd.2 (odd_of_lt h he h2))
  · exact absurd hc (not_lt.2 h1.le)
  · exact h1

/-- A box is not rotated: an edge that joins a box to a point on its left carries the label of
one of the wires of the domain of its morphism variable. -/
theorem label_mem_wires_dom (h : IsWindingLabelling edges boxes left right bottom top X Y)
    {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ boxes) {e : Edge S.Obj} (he : e ∈ edges) {q : ℝ × ℝ}
    (hj : e.Joins b.1 q) (hq : q.1 < b.1.1) : e.label ∈ (S.dom b.2).wires := by
  obtain ⟨l, hl, -, -, h4⟩ := h.box_dom b hb
  rw [← hl]
  exact List.mem_map.2 ⟨_, h4 e he q hj (by linarith), rfl⟩

/-- An edge that joins a box to a point on its right carries the label of one of the wires of
the codomain of its morphism variable. -/
theorem label_mem_wires_cod (h : IsWindingLabelling edges boxes left right bottom top X Y)
    {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ boxes) {e : Edge S.Obj} (he : e ∈ edges) {q : ℝ × ℝ}
    (hj : e.Joins b.1 q) (hq : b.1.1 < q.1) : e.label ∈ (S.cod b.2).wires := by
  obtain ⟨l, hl, -, -, h4⟩ := h.box_cod b hb
  rw [← hl]
  exact List.mem_map.2 ⟨_, h4 e he q hj (by linarith), rfl⟩

end Rules

/-! ### The two sides -/

/-- The labels on a vertical line, read from top to bottom, are determined by the edges. -/
theorem isSide_unique {α : Type u} {edges : List (Edge α)} {x : ℝ} {ws ws' : List (α × ℤ)}
    (h : IsSide edges x ws) (h' : IsSide edges x ws') : ws = ws' := by
  obtain ⟨l, rfl, hs, h1, h2⟩ := h
  obtain ⟨l', rfl, hs', h1', h2'⟩ := h'
  have hmem : ∀ a, a ∈ l ↔ a ∈ l' := by
    rintro ⟨y, w⟩
    constructor
    · intro ha
      obtain ⟨e, he, h3, rfl⟩ := h1 _ ha
      exact h2' e he _ h3 rfl
    · intro ha
      obtain ⟨e, he, h3, rfl⟩ := h1' _ ha
      exact h2 e he _ h3 rfl
  have hnd : ∀ {l : List (ℝ × α × ℤ)}, l.Pairwise (fun a b => b.1 < a.1) → l.Nodup := fun hl =>
    hl.imp fun {a b} hab hab' => by rw [hab'] at hab; exact lt_irrefl _ hab
  rw [((List.perm_ext_iff_of_nodup (hnd hs) (hnd hs')).2 hmem).eq_of_pairwise
    (fun a b _ _ h3 h4 => absurd h3 (lt_asymm h4)) hs hs']

/-- The domain and the codomain of a labelling are determined up to the wires of the terms:
two domain terms of one labelling have the same wires, and so have two codomain terms. -/
theorem wires_eq_of_isWindingLabelling {edges : List (Edge S.Obj)}
    {boxes : List ((ℝ × ℝ) × S.Mor)} {left right bottom top : ℝ} {X Y X' Y' : ObjTerm S.Obj}
    (h : IsWindingLabelling edges boxes left right bottom top X Y)
    (h' : IsWindingLabelling edges boxes left right bottom top X' Y') :
    X.wires = X'.wires ∧ Y.wires = Y'.wires :=
  ⟨isSide_unique h.dom h'.dom, isSide_unique h.cod h'.cod⟩

/-! ### The diagrams of the library -/

/-- The inputs of a diagram are the labels on its left side. -/
theorem isSide_left (D : Diagram S) : IsSide D.edges D.left D.dom :=
  ⟨D.ins, rfl, D.ins_sorted, D.ins_edge, fun e he p hp h => (D.edge_ins e he p hp h).1⟩

/-- The outputs of a diagram are the labels on its right side. -/
theorem isSide_right (D : Diagram S) : IsSide D.edges D.right D.cod :=
  ⟨D.outs, rfl, D.outs_sorted, D.outs_edge, fun e he p hp h => (D.edge_outs e he p hp h).1⟩

/-- The edges and the boxes of a diagram of the library make up a planar string diagram, and
the labels of its edges are a winding-number labelling of it, with domain term `X` and codomain
term `Y`, exactly when the domain of the diagram is the list of wires of `X` and its codomain
the list of wires of `Y`. -/
theorem isWindingLabelling_iff (D : Diagram S) (X Y : ObjTerm S.Obj) :
    IsWindingLabelling D.edges D.boxes D.left D.right D.bottom D.top X Y ↔
      D.dom = X.wires ∧ D.cod = Y.wires := by
  constructor
  · intro h
    exact ⟨isSide_unique (isSide_left D) h.dom, isSide_unique (isSide_right D) h.cod⟩
  · rintro ⟨h1, h2⟩
    exact
      { left_lt_right := D.left_lt_right
        bottom_lt_top := D.bottom_lt_top
        edges_nodup := D.edges_nodup
        boxes_nodup := D.boxes_nodup
        edge_ne := D.edge_ne
        edge_mem := D.edge_mem
        box_mem := D.box_mem
        planar := D.planar
        box_planar := D.box_planar
        next := fun e he h3 h4 hb => by
          obtain ⟨e', he', hs, -⟩ := D.joint_tgt e he h3 h4 hb
          exact ⟨e', he', hs⟩
        prev := D.joint_src
        tgt_inj := D.tgt_inj
        src_inj := D.src_inj
        joint_mem := D.joint_mem
        side := fun e he p hp h => by
          rcases h with h | h
          · exact (D.edge_ins e he p hp h).2
          · exact (D.edge_outs e he p hp h).2
        box_side := D.box_side
        runs := D.edge_runs
        obj_eq := fun e he e' he' hj hb => (turn_of_consecutive D he he' hj hb).1
        num_eq := fun e he e' he' hj hb =>
          (turn_iff (D.edge_runs e he) (D.edge_runs e' he')).1
            (turn_of_consecutive D he he' hj hb).2
        box_dom := D.box_dom
        box_cod := D.box_cod
        dom := h1 ▸ isSide_left D
        cod := h2 ▸ isSide_right D }

/-- The labels of every diagram of the library are a winding-number labelling of it, for some
domain and codomain terms. -/
theorem exists_isWindingLabelling (D : Diagram S) :
    ∃ X Y : ObjTerm S.Obj,
      IsWindingLabelling D.edges D.boxes D.left D.right D.bottom D.top X Y := by
  obtain ⟨X, hX⟩ := SignatureSanity.exists_wires_eq S.Obj D.dom
  obtain ⟨Y, hY⟩ := SignatureSanity.exists_wires_eq S.Obj D.cod
  exact ⟨X, Y, (isWindingLabelling_iff D X Y).2 ⟨hX.symm, hY.symm⟩⟩

/-- The notion of the source.  Labelled edges and boxes in a rectangle are a planar string
diagram with a winding-number labelling, with domain term `X` and codomain term `Y`, exactly
when they are the edges and the boxes of a diagram of the library in this rectangle whose
domain is the list of wires of `X` and whose codomain is the list of wires of `Y`. -/
theorem isWindingLabelling_iff_exists_diagram {edges : List (Edge S.Obj)}
    {boxes : List ((ℝ × ℝ) × S.Mor)} {left right bottom top : ℝ} (X Y : ObjTerm S.Obj) :
    IsWindingLabelling edges boxes left right bottom top X Y ↔
      ∃ D : Diagram S, D.edges = edges ∧ D.boxes = boxes ∧ D.left = left ∧ D.right = right ∧
        D.bottom = bottom ∧ D.top = top ∧ D.dom = X.wires ∧ D.cod = Y.wires := by
  constructor
  · intro h
    obtain ⟨li, hli, hsi, hi1, hi2⟩ := h.dom
    obtain ⟨lo, hlo, hso, ho1, ho2⟩ := h.cod
    let D : Diagram S :=
      { left := left
        right := right
        bottom := bottom
        top := top
        edges := edges
        boxes := boxes
        ins := li
        outs := lo
        left_lt_right := h.left_lt_right
        bottom_lt_top := h.bottom_lt_top
        edges_nodup := h.edges_nodup
        boxes_nodup := h.boxes_nodup
        edge_ne := h.edge_ne
        edge_runs := h.runs
        edge_mem := h.edge_mem
        box_mem := h.box_mem
        planar := h.planar
        box_planar := h.box_planar
        joint_tgt := fun e he h1 h2 hb => by
          obtain ⟨e', he', hs⟩ := h.next e he h1 h2 hb
          exact ⟨e', he', hs, h.obj_eq e he e' he' hs.symm hb,
            (turn_iff (h.runs e he) (h.runs e' he')).2 (h.num_eq e he e' he' hs.symm hb)⟩
        joint_src := h.prev
        tgt_inj := h.tgt_inj
        src_inj := h.src_inj
        joint_mem := h.joint_mem
        ins_sorted := hsi
        outs_sorted := hso
        ins_edge := hi1
        outs_edge := ho1
        edge_ins := fun e he p hpe hpl => ⟨hi2 e he p hpe hpl, h.side e he p hpe (Or.inl hpl)⟩
        edge_outs := fun e he p hpe hpr => ⟨ho2 e he p hpe hpr, h.side e he p hpe (Or.inr hpr)⟩
        box_side := h.box_side
        box_dom := h.box_dom
        box_cod := h.box_cod }
    exact ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, hli, hlo⟩
  · rintro ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2⟩
    exact (isWindingLabelling_iff D X Y).2 ⟨h1, h2⟩

/-! ### Examples -/

/-- A single straight edge with the winding number `m`, on the object variable `a`, is a
winding-number labelling from `X` to `X` for every term `X` whose only wire is `(a, m)`.  The
edge runs from `(0, 0)` to `(1, 0)` when `m` is even and from `(1, 0)` to `(0, 0)` when `m` is
odd. -/
theorem isWindingLabelling_wire (a : S.Obj) (m : ℤ) (X : ObjTerm S.Obj)
    (hX : X.wires = [(a, m)]) :
    IsWindingLabelling [(if Even m then ((0, 0), (1, 0), a, m) else ((1, 0), (0, 0), a, m) :
      Edge S.Obj)] ([] : List ((ℝ × ℝ) × S.Mor)) 0 1 (-1) 1 X X := by
  generalize he : (if Even m then ((0, 0), (1, 0), a, m) else ((1, 0), (0, 0), a, m) :
    Edge S.Obj) = e
  have hlab : e.label = (a, m) := by
    rw [← he]; split_ifs <;> rfl
  have hends : (e.src = (0, 0) ∧ e.tgt = (1, 0)) ∨ (e.src = (1, 0) ∧ e.tgt = (0, 0)) := by
    rw [← he]; split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hruns : Runs (e.tgt - e.src) e.num := by
    rw [← he]; split_ifs with hm
    · exact Or.inl ⟨hm, Or.inl (by norm_num [Edge.src, Edge.tgt])⟩
    · exact Or.inr ⟨Int.not_even_iff_odd.1 hm, Or.inl (by norm_num [Edge.src, Edge.tgt])⟩
  have hne : e.src ≠ e.tgt := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  have hp : ∀ p, e.EndsAt p → p = (0, 0) ∨ p = (1, 0) := by
    intro p hp
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp with h | h
    · exact Or.inl (h.symm.trans h1)
    · exact Or.inr (h.symm.trans h2)
    · exact Or.inr (h.symm.trans h1)
    · exact Or.inl (h.symm.trans h2)
  have h0 : e.EndsAt (0, 0) := by
    rcases hends with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have h1 : e.EndsAt (1, 0) := by
    rcases hends with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Or.inr h2
    · exact Or.inl h1
  have hmem : ∀ {e' : Edge S.Obj}, e' ∈ [e] → e' = e := fun h => List.mem_singleton.1 h
  exact
    { left_lt_right := by norm_num
      bottom_lt_top := by norm_num
      edges_nodup := List.nodup_singleton e
      boxes_nodup := by simp
      edge_ne := fun e' he' => by rw [hmem he']; exact hne
      edge_mem := fun e' he' p hpe => by
        rw [hmem he'] at hpe
        rcases hp p hpe with rfl | rfl <;> norm_num
      box_mem := by simp
      planar := fun e₁ h₁ e₂ h₂ h => absurd ((hmem h₁).trans (hmem h₂).symm) h
      box_planar := by simp
      next := fun e' he' h2 h3 _ => by
        rw [hmem he'] at h2 h3
        rcases hp _ (Or.inr rfl) with h | h
        · rw [h] at h2
          norm_num at h2
        · rw [h] at h3
          norm_num at h3
      prev := fun e' he' h2 h3 _ => by
        rw [hmem he'] at h2 h3
        rcases hp _ (Or.inl rfl) with h | h
        · rw [h] at h2
          norm_num at h2
        · rw [h] at h3
          norm_num at h3
      tgt_inj := fun e₁ h₁ e₂ h₂ _ _ => (hmem h₁).trans (hmem h₂).symm
      src_inj := fun e₁ h₁ e₂ h₂ _ _ => (hmem h₁).trans (hmem h₂).symm
      joint_mem := fun e₁ h₁ e₂ h₂ hj => by
        rw [hmem h₁, hmem h₂] at hj
        exact absurd hj.symm hne
      side := fun e' he' p _ _ => by
        rw [hmem he']
        rcases hends with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> norm_num
      box_side := by simp
      runs := fun e' he' => by rw [hmem he']; exact hruns
      obj_eq := fun e₁ h₁ e₂ h₂ _ _ => by rw [hmem h₁, hmem h₂]
      num_eq := fun e₁ h₁ e₂ h₂ _ _ => by
        rw [hmem h₁, hmem h₂]
        exact Or.inl ⟨Iff.rfl, rfl⟩
      box_dom := by simp
      box_cod := by simp
      dom := ⟨[(0, a, m)], hX.symm, List.pairwise_singleton _ _,
        fun x hx => by
          rw [List.mem_singleton.1 hx]
          exact ⟨e, List.mem_singleton.2 rfl, h0, hlab⟩,
        fun e' he' p hpe hp0 => by
          rw [hmem he'] at hpe ⊢
          rcases hp p hpe with rfl | rfl
          · rw [hlab]; exact List.mem_singleton.2 rfl
          · norm_num at hp0⟩
      cod := ⟨[(0, a, m)], hX.symm, List.pairwise_singleton _ _,
        fun x hx => by
          rw [List.mem_singleton.1 hx]
          exact ⟨e, List.mem_singleton.2 rfl, h1, hlab⟩,
        fun e' he' p hpe hp1 => by
          rw [hmem he'] at hpe ⊢
          rcases hp p hpe with rfl | rfl
          · norm_num at hp1
          · rw [hlab]; exact List.mem_singleton.2 rfl⟩ }

/-- The wire of `n` right duals of `A` carries the winding number `n`. -/
theorem isWindingLabelling_wire_rightDual (a : S.Obj) (n : ℕ) :
    IsWindingLabelling [(if Even (n : ℤ) then ((0, 0), (1, 0), a, (n : ℤ))
      else ((1, 0), (0, 0), a, (n : ℤ)) : Edge S.Obj)] ([] : List ((ℝ × ℝ) × S.Mor)) 0 1 (-1) 1
      (rightDual^[n] (var a)) (rightDual^[n] (var a)) :=
  isWindingLabelling_wire a n _ (SignatureSanity.wires_iterate_rightDual S.Obj a n)

/-- The wire of `n` left duals of `A` carries the winding number `-n`. -/
theorem isWindingLabelling_wire_leftDual (a : S.Obj) (n : ℕ) :
    IsWindingLabelling [(if Even (-(n : ℤ)) then ((0, 0), (1, 0), a, -(n : ℤ))
      else ((1, 0), (0, 0), a, -(n : ℤ)) : Edge S.Obj)] ([] : List ((ℝ × ℝ) × S.Mor)) 0 1 (-1) 1
      (leftDual^[n] (var a)) (leftDual^[n] (var a)) :=
  isWindingLabelling_wire a (-n) _ (SignatureSanity.wires_iterate_leftDual S.Obj a n)

/-- The wire of `A**` runs to the right with the winding number `2`. -/
theorem isWindingLabelling_wire_two (a : S.Obj) :
    IsWindingLabelling [(((0, 0), (1, 0), a, 2) : Edge S.Obj)] ([] : List ((ℝ × ℝ) × S.Mor)) 0 1
      (-1) 1 (rightDual (rightDual (var a))) (rightDual (rightDual (var a))) := by
  simpa using isWindingLabelling_wire a 2 (rightDual (rightDual (var a))) rfl

/-- The wire of `***B` runs to the left with the winding number `-3`. -/
theorem isWindingLabelling_wire_neg_three (b : S.Obj) :
    IsWindingLabelling [(((1, 0), (0, 0), b, -3) : Edge S.Obj)] ([] : List ((ℝ × ℝ) × S.Mor)) 0 1
      (-1) 1 (leftDual (leftDual (leftDual (var b)))) (leftDual (leftDual (leftDual (var b)))) := by
  have h := isWindingLabelling_wire b (-3) (leftDual (leftDual (leftDual (var b)))) rfl
  rwa [if_neg (by decide)] at h

/-- The cap.  A wire enters at the bottom left with the winding number `0`, turns back
counterclockwise and leaves at the top left with the winding number `1`: a labelling from
`A* ⊗ A` to the unit. -/
theorem isWindingLabelling_cap (a : S.Obj) :
    IsWindingLabelling [(((0, 0), (1, 1), a, 0) : Edge S.Obj), ((1, 1), (0, 2), a, 1)]
      ([] : List ((ℝ × ℝ) × S.Mor)) 0 2 (-1) 3 (tensor (rightDual (var a)) (var a)) unit :=
  (isWindingLabelling_iff (capDiagram a) _ _).2 ⟨rfl, rfl⟩

/-- The cup.  A wire enters at the bottom right with the winding number `1`, turns back
clockwise and leaves at the top right with the winding number `0`: a labelling from the unit
to `A ⊗ A*`. -/
theorem isWindingLabelling_cup (a : S.Obj) :
    IsWindingLabelling [(((2, 0), (1, 1), a, 1) : Edge S.Obj), ((1, 1), (2, 2), a, 0)]
      ([] : List ((ℝ × ℝ) × S.Mor)) 0 2 (-1) 3 unit (tensor (var a) (rightDual (var a))) :=
  (isWindingLabelling_iff (cupDiagram a) _ _).2 ⟨rfl, rfl⟩

/-- The zig-zag.  A wire with the winding number `0` turns back counterclockwise, runs to the
left with the winding number `1`, turns back clockwise and goes on with the winding number `0`:
a labelling from `A` to `A`. -/
theorem isWindingLabelling_zigzag (a : S.Obj) :
    IsWindingLabelling
      [(((0, 0), (2, 0), a, 0) : Edge S.Obj), ((2, 0), (1, 1), a, 1), ((1, 1), (3, 1), a, 0)]
      ([] : List ((ℝ × ℝ) × S.Mor)) 0 3 (-1) 2 (var a) (var a) :=
  (isWindingLabelling_iff (zigzagDiagram a) _ _).2 ⟨rfl, rfl⟩

/-- An edge that points straight up counts as running to the right: a wire that climbs straight
up between two edges that run to the right keeps the winding number `0`. -/
theorem isWindingLabelling_stepUp (a : S.Obj) :
    IsWindingLabelling
      [(((0, 0), (1, 0), a, 0) : Edge S.Obj), ((1, 0), (1, 1), a, 0), ((1, 1), (2, 1), a, 0)]
      ([] : List ((ℝ × ℝ) × S.Mor)) 0 2 (-1) 2 (var a) (var a) :=
  (isWindingLabelling_iff (stepUpDiagram a) _ _).2 ⟨rfl, rfl⟩

/-- An edge that points straight down counts as running to the left: a wire that drops straight
down between two edges that run to the right carries the winding number `-1` on the vertical
edge, after a clockwise turn and before a counterclockwise one. -/
theorem isWindingLabelling_stepDown (a : S.Obj) :
    IsWindingLabelling
      [(((0, 1), (1, 1), a, 0) : Edge S.Obj), ((1, 1), (1, 0), a, -1), ((1, 0), (2, 0), a, 0)]
      ([] : List ((ℝ × ℝ) × S.Mor)) 0 2 (-1) 2 (var a) (var a) :=
  (isWindingLabelling_iff (stepDownDiagram a) _ _).2 ⟨rfl, rfl⟩

/-- An edge that points straight down does not carry an even winding number. -/
theorem not_isWindingLabelling_stepDown_zero (a : S.Obj) (left right bottom top : ℝ)
    (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling
      [(((0, 1), (1, 1), a, 0) : Edge S.Obj), ((1, 1), (1, 0), a, 0), ((1, 0), (2, 0), a, 0)]
      ([] : List ((ℝ × ℝ) × S.Mor)) left right bottom top X Y := by
  intro h
  have := h.runs ((1, 1), (1, 0), a, 0) (by simp)
  norm_num [Runs, Forward, Edge.src, Edge.tgt, Edge.num] at this

/-- A signature with two object variables, `true` and `false`, and one morphism variable `f`
from `true* ⊗ false` to `true`. -/
def boxSignature : Signature.{0} :=
  ⟨Bool, Unit, fun _ => tensor (rightDual (var true)) (var false), fun _ => var true⟩

/-- A box.  The box `f` at the point `(1, 0)` has on its left the leg `(true, 1)`, which runs
away from the box, above the leg `(false, 0)`, and on its right the leg `(true, 0)`: a
labelling from the domain `true* ⊗ false` of `f` to its codomain `true`. -/
theorem isWindingLabelling_box :
    IsWindingLabelling (S := boxSignature)
      [((1, 0), (0, 1), true, 1), ((0, -1), (1, 0), false, 0), ((1, 0), (2, 0), true, 0)]
      [((1, 0), ())] 0 2 (-2) 2 (boxSignature.dom ()) (boxSignature.cod ()) :=
  (isWindingLabelling_iff boxDiagram _ _).2 ⟨rfl, rfl⟩

/-! ### What is not a labelling -/

/-- A wire that runs to the right with the winding number `1` is not labelled. -/
theorem not_isWindingLabelling_right_odd (a : S.Obj) (boxes : List ((ℝ × ℝ) × S.Mor))
    (left right bottom top : ℝ) (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (1, 0), a, 1) : Edge S.Obj)] boxes left right bottom top
      X Y := by
  intro h
  have h1 : Even (1 : ℤ) := even_of_lt h (e := ((0, 0), (1, 0), a, 1)) (List.mem_singleton.2 rfl)
    (by norm_num [Edge.src, Edge.tgt])
  exact absurd h1 (by decide)

/-- The object variable does not change along a wire. -/
theorem not_isWindingLabelling_of_obj_ne {a b : S.Obj} (hab : a ≠ b)
    (left right bottom top : ℝ) (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (1, 0), a, 0) : Edge S.Obj), ((1, 0), (2, 0), b, 0)]
      ([] : List ((ℝ × ℝ) × S.Mor)) left right bottom top X Y := by
  intro h
  have := h.obj_eq ((0, 0), (1, 0), a, 0) (by simp) ((1, 0), (2, 0), b, 0) (by simp) rfl (by simp)
  exact hab this.symm

/-- At a counterclockwise half-turn the winding number does not go down: the cap with the
numbers `0` and `-1` is not labelled. -/
theorem not_isWindingLabelling_cap_down (a : S.Obj) (left right bottom top : ℝ)
    (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (1, 1), a, 0) : Edge S.Obj), ((1, 1), (0, 2), a, -1)]
      ([] : List ((ℝ × ℝ) × S.Mor)) left right bottom top X Y := by
  intro h
  have := num_eq_add_one_of_counterclockwise h (e := ((0, 0), (1, 1), a, 0))
    (e' := ((1, 1), (0, 2), a, -1)) (by simp) (by simp) rfl (by simp)
    (by norm_num [Edge.src, Edge.tgt]) (by norm_num [Edge.src, Edge.tgt, cross])
  norm_num [Edge.num] at this

/-- At a half-turn the winding number changes by one only: the cap with the numbers `0` and
`3` is not labelled, although its edges run as the parities of these numbers say. -/
theorem not_isWindingLabelling_cap_three (a : S.Obj) (left right bottom top : ℝ)
    (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (1, 1), a, 0) : Edge S.Obj), ((1, 1), (0, 2), a, 3)]
      ([] : List ((ℝ × ℝ) × S.Mor)) left right bottom top X Y := by
  intro h
  have := num_eq_add_one_of_counterclockwise h (e := ((0, 0), (1, 1), a, 0))
    (e' := ((1, 1), (0, 2), a, 3)) (by simp) (by simp) rfl (by simp)
    (by norm_num [Edge.src, Edge.tgt]) (by norm_num [Edge.src, Edge.tgt, cross])
  norm_num [Edge.num] at this

/-- Wires are directed: two edges that meet head to head, away from the boxes, are not a
planar string diagram, whatever their labels. -/
theorem not_isWindingLabelling_head_to_head (a b : S.Obj) (m n : ℤ)
    (left right bottom top : ℝ) (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (1, 0), a, m) : Edge S.Obj), ((2, 0), (1, 0), b, n)]
      ([] : List ((ℝ × ℝ) × S.Mor)) left right bottom top X Y := by
  intro h
  have := h.tgt_inj ((0, 0), (1, 0), a, m) (by simp) ((2, 0), (1, 0), b, n) (by simp) rfl
    (by simp)
  norm_num [Prod.ext_iff] at this

/-- A wire does not end in the interior of the rectangle: a single edge from the left side to
the middle is not a planar string diagram. -/
theorem not_isWindingLabelling_free_end (a : S.Obj) (m : ℤ) (bottom top : ℝ)
    (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (1, 0), a, m) : Edge S.Obj)]
      ([] : List ((ℝ × ℝ) × S.Mor)) 0 2 bottom top X Y := by
  intro h
  obtain ⟨e', he', hs⟩ := h.next ((0, 0), (1, 0), a, m) (by simp) (by norm_num [Edge.tgt])
    (by norm_num [Edge.tgt]) (by simp)
  rw [List.mem_singleton.1 he'] at hs
  norm_num [Edge.src, Edge.tgt] at hs

/-- The diagram is planar: two edges that cross are not a planar string diagram. -/
theorem not_isWindingLabelling_crossing (a b : S.Obj) (m n : ℤ)
    (left right bottom top : ℝ) (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (2, 2), a, m) : Edge S.Obj), ((0, 2), (2, 0), b, n)]
      ([] : List ((ℝ × ℝ) × S.Mor)) left right bottom top X Y := by
  intro h
  have h1 : ((1, 1) : ℝ × ℝ) ∈ segment ℝ ((0, 0) : ℝ × ℝ) (2, 2) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
  have h2 : ((1, 1) : ℝ × ℝ) ∈ segment ℝ ((0, 2) : ℝ × ℝ) (2, 0) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
  have := (h.planar ((0, 0), (2, 2), a, m) (by simp) ((0, 2), (2, 0), b, n) (by simp)
    (by norm_num [Prod.ext_iff]) (1, 1) h1 h2).1
  norm_num [Edge.EndsAt, Edge.src, Edge.tgt, Prod.ext_iff] at this

/-- The rectangle has a positive width: there is no diagram, not even the empty one, between
two sides that coincide. -/
theorem not_isWindingLabelling_zero_width (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling ([] : List (Edge S.Obj)) ([] : List ((ℝ × ℝ) × S.Mor)) 0 0 (-1) 1
      X Y :=
  fun h => lt_irrefl _ h.left_lt_right

/-- The rectangle has a positive height. -/
theorem not_isWindingLabelling_zero_height (X Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling ([] : List (Edge S.Obj)) ([] : List ((ℝ × ℝ) × S.Mor)) 0 1 0 0
      X Y :=
  fun h => lt_irrefl _ h.bottom_lt_top

/-- The empty diagram is a winding-number labelling from the unit to the unit. -/
theorem isWindingLabelling_empty :
    IsWindingLabelling ([] : List (Edge S.Obj)) ([] : List ((ℝ × ℝ) × S.Mor)) 0 1 0 1
      unit unit :=
  (isWindingLabelling_iff (emptyDiagram S) _ _).2 ⟨rfl, rfl⟩

/-- The sides are read from top to bottom: the cap is a labelling from `A* ⊗ A`, not from
`A ⊗ A*`. -/
theorem not_isWindingLabelling_cap_swap (a : S.Obj) (Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (1, 1), a, 0) : Edge S.Obj), ((1, 1), (0, 2), a, 1)]
      ([] : List ((ℝ × ℝ) × S.Mor)) 0 2 (-1) 3 (tensor (var a) (rightDual (var a))) Y := by
  intro h
  have := isSide_unique h.dom (isWindingLabelling_cap a).dom
  simp [wires] at this

/-- The inputs are on the left: the cap is not a labelling from the unit to `A* ⊗ A`. -/
theorem not_isWindingLabelling_cap_unit (a : S.Obj) (Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (1, 1), a, 0) : Edge S.Obj), ((1, 1), (0, 2), a, 1)]
      ([] : List ((ℝ × ℝ) × S.Mor)) 0 2 (-1) 3 unit Y := by
  intro h
  have := isSide_unique h.dom (isWindingLabelling_cap a).dom
  simp [wires] at this

/-- Every wire that ends on a side is listed: the single straight wire is not a labelling with
domain the unit. -/
theorem not_isWindingLabelling_wire_unit (a : S.Obj) (Y : ObjTerm S.Obj) :
    ¬ IsWindingLabelling [(((0, 0), (1, 0), a, 0) : Edge S.Obj)]
      ([] : List ((ℝ × ℝ) × S.Mor)) 0 1 (-1) 1 unit Y := by
  intro h
  have := isSide_unique h.dom (isWindingLabelling_wire a 0 (var a) rfl).dom
  simp [wires] at this

end Autonomous.WindingLabellingSanity
