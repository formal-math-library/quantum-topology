/-
Tests for homotopy of walks in a graph with two-cells.
-/
import Canon.Combinatorics.WalkHomotopy
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.FinCases

/-!
# Tests for `SimpleGraph.WalkHomotopic` and `SimpleGraph.IsSimplyConnectedWith`

Examples: a single edge with no cells; the complete graph on any nonempty set of vertices with a
cell on every triangle, the two-skeleton of a simplex; a triangle with a single cell, based at one
of its vertices.

Non-examples: a triangle with no cells, or with cells only along constant walks; a triangle with
one cell that runs twice round it, as in the projective plane; a graph that is not connected; the
empty graph.

Values: without cells two walks in the triangle with the same ends are homotopic exactly when
they wind equally often round it, so its edge-path group is infinite cyclic.

Properties: homotopy is a congruence for concatenation and for reversal, a walk followed by its
reverse is null-homotopic, a cell is null-homotopic from any of its vertices and in both
directions, and adding cells preserves simple connectivity.
-/

namespace SimpleGraph.WalkHomotopySanity

open Walk

variable {V : Type*} {G : SimpleGraph V} {F F' : ∀ u, Set (G.Walk u u)}

/-! ### Properties -/

/-- A homotopy may be performed in front of a walk. -/
theorem append_left {u v w : V} (r : G.Walk u v) {p q : G.Walk v w} (h : WalkHomotopic F p q) :
    WalkHomotopic F (r.append p) (r.append q) := by
  induction h generalizing u with
  | refl p => exact .refl _
  | symm _ ih => exact (ih r).symm
  | trans _ _ ih ih' => exact (ih r).trans (ih' r)
  | backtrack p h q =>
    rw [append_assoc, append_assoc]
    exact .backtrack (r.append p) h q
  | cell p hc q =>
    rw [append_assoc r p, append_assoc r p]
    exact .cell (r.append p) hc q

/-- A homotopy may be performed behind a walk. -/
theorem append_right {u v w : V} {p q : G.Walk u v} (h : WalkHomotopic F p q) (r : G.Walk v w) :
    WalkHomotopic F (p.append r) (q.append r) := by
  induction h generalizing w with
  | refl p => exact .refl _
  | symm _ ih => exact (ih r).symm
  | trans _ _ ih ih' => exact (ih r).trans (ih' r)
  | backtrack p h q =>
    rw [← append_assoc, ← append_assoc, cons_append, cons_append]
    exact .backtrack p h (q.append r)
  | cell p hc q =>
    rw [← append_assoc, ← append_assoc, ← append_assoc]
    exact .cell p hc (q.append r)

/-- Concatenation respects homotopy. -/
theorem append_congr {u v w : V} {p p' : G.Walk u v} {q q' : G.Walk v w}
    (h : WalkHomotopic F p p') (h' : WalkHomotopic F q q') :
    WalkHomotopic F (p.append q) (p'.append q') :=
  (append_right h q).trans (append_left p' h')

/-- A walk followed by the same walk backwards is null-homotopic. -/
theorem append_reverse_nil {u v : V} (p : G.Walk u v) :
    WalkHomotopic F (p.append p.reverse) .nil := by
  induction p with
  | nil => exact .refl _
  | cons h p ih =>
    have h1 := append_left (cons h .nil) (append_right ih (cons h.symm .nil))
    simp only [cons_append, nil_append, ← append_assoc] at h1
    rw [cons_append, reverse_cons]
    exact h1.trans (.backtrack .nil h .nil)

/-- The boundary of a cell is null-homotopic. -/
theorem cell_nil {a : V} {c : G.Walk a a} (hc : c ∈ F a) : WalkHomotopic F c .nil := by
  simpa using WalkHomotopic.cell (.nil) hc (.nil)

/-- The boundary of a cell run backwards is null-homotopic. -/
theorem cell_reverse_nil {a : V} {c : G.Walk a a} (hc : c ∈ F a) :
    WalkHomotopic F c.reverse .nil := by
  have h := append_right (cell_nil hc) c.reverse
  rw [nil_append] at h
  exact h.symm.trans (append_reverse_nil c)

/-- The boundary of a cell read from another of its vertices is null-homotopic: if `p` followed
by `q` is a cell then so, up to homotopy, is `q` followed by `p`. -/
theorem cell_rotate_nil {a b : V} {p : G.Walk a b} {q : G.Walk b a} (hc : p.append q ∈ F a) :
    WalkHomotopic F (q.append p) .nil := by
  have h1 : WalkHomotopic F ((p.reverse.append p).append (q.append p)) (q.append p) := by
    have := append_right (F := F) (append_reverse_nil p.reverse) (q.append p)
    rwa [reverse_reverse, nil_append] at this
  have h2 : WalkHomotopic F (p.reverse.append ((p.append q).append p)) (p.reverse.append p) := by
    simpa using append_left p.reverse (append_right (cell_nil hc) p)
  have h3 : WalkHomotopic F (p.reverse.append p) .nil := by
    simpa using append_reverse_nil (F := F) p.reverse
  refine h1.symm.trans ?_
  have e : (p.reverse.append p).append (q.append p) =
      p.reverse.append ((p.append q).append p) := by simp only [← append_assoc]
  rw [e]
  exact h2.trans h3

/-- Reversal respects homotopy. -/
theorem reverse_congr {u v : V} {p q : G.Walk u v} (h : WalkHomotopic F p q) :
    WalkHomotopic F p.reverse q.reverse := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q =>
    simp only [reverse_append, reverse_cons, ← append_assoc, cons_append, nil_append]
    exact .backtrack _ h _
  | cell p hc q =>
    simp only [reverse_append, ← append_assoc]
    refine append_left _ ?_
    have := append_right (cell_reverse_nil hc) p.reverse
    rwa [nil_append] at this

/-- More cells identify more walks. -/
theorem mono (hF : ∀ u, F u ⊆ F' u) {u v : V} {p q : G.Walk u v} (h : WalkHomotopic F p q) :
    WalkHomotopic F' p q := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q => exact .backtrack p h q
  | cell p hc q => exact .cell p (hF _ hc) q

/-- A simply connected complex stays so when cells are added, and is connected. -/
theorem isSimplyConnectedWith_mono (hF : ∀ u, F u ⊆ F' u) (h : G.IsSimplyConnectedWith F) :
    G.Connected ∧ G.IsSimplyConnectedWith F' :=
  ⟨h.1, h.1, fun u p => mono hF (h.2 u p)⟩

/-- Two walks with the same ends are homotopic in a simply connected complex. -/
theorem homotopic_of_isSimplyConnectedWith (h : G.IsSimplyConnectedWith F) {u v : V}
    (p q : G.Walk u v) : WalkHomotopic F p q := by
  have h1 : WalkHomotopic F (p.append (q.reverse.append q)) p := by
    simpa using append_left p (append_reverse_nil (F := F) q.reverse)
  have h2 : WalkHomotopic F ((p.append q.reverse).append q) q := by
    simpa using append_right (h.2 u (p.append q.reverse)) q
  rw [← append_assoc] at h2
  exact h1.symm.trans h2

/-! ### Examples -/

/-- A graph on two vertices, a single edge, is simply connected with no cells. -/
theorem isSimplyConnectedWith_edge :
    (⊤ : SimpleGraph (Fin 2)).IsSimplyConnectedWith fun _ => ∅ := by
  refine ⟨connected_top, fun u p => ?_⟩
  suffices H : ∀ n, ∀ (u : Fin 2) (p : (⊤ : SimpleGraph (Fin 2)).Walk u u), p.length ≤ n →
      WalkHomotopic (fun _ => ∅) p .nil from H p.length u p le_rfl
  intro n
  induction n with
  | zero =>
    intro u p hp
    cases p with
    | nil => exact .refl _
    | cons h q => simp at hp
  | succ n ih =>
    intro u p hp
    cases p with
    | nil => exact .refl _
    | @cons _ w _ h q =>
      cases q with
      | nil => exact absurd h ((⊤ : SimpleGraph (Fin 2)).irrefl)
      | @cons _ x _ h' r =>
        have hx : x = u := by
          have h1 : u ≠ w := h.ne
          have h2 : w ≠ x := h'.ne
          omega
        subst hx
        simp only [length_cons] at hp
        exact (WalkHomotopic.backtrack .nil h r).trans (ih x r (by omega))

/-- All triangles of the complete graph, as cells. -/
def triangles (V : Type*) (u : V) : Set ((⊤ : SimpleGraph V).Walk u u) :=
  {c | c.length = 3}

/-- A complete graph in which every triangle is null-homotopic is simply connected. -/
theorem isSimplyConnectedWith_of_triangle_nil {V : Type*} [Nonempty V]
    {F : ∀ u, Set ((⊤ : SimpleGraph V).Walk u u)}
    (hF : ∀ a b c (h : (⊤ : SimpleGraph V).Adj a b) (h' : (⊤ : SimpleGraph V).Adj b c)
      (h'' : (⊤ : SimpleGraph V).Adj c a), WalkHomotopic F (cons h (cons h' (cons h'' .nil))) .nil) :
    (⊤ : SimpleGraph V).IsSimplyConnectedWith F := by
  classical
  have short : ∀ {u v : V} (p : (⊤ : SimpleGraph V).Walk u v), ∃ q : (⊤ : SimpleGraph V).Walk u v,
      WalkHomotopic F p q ∧ q.length ≤ 1 := by
    intro u v p
    induction p with
    | nil => exact ⟨.nil, .refl _, Nat.zero_le _⟩
    | @cons a b c h p ih =>
      obtain ⟨q, hq, hq1⟩ := ih
      have hh : WalkHomotopic F (cons h p) (cons h q) := append_left (cons h .nil) hq
      cases q with
      | nil => exact ⟨cons h .nil, hh, le_rfl⟩
      | @cons _ d _ h' r =>
        cases r with
        | cons _ _ => simp at hq1
        | nil =>
          by_cases hac : a = c
          · subst hac
            exact ⟨.nil, hh.trans (.backtrack .nil h .nil), Nat.zero_le _⟩
          · have hadj : (⊤ : SimpleGraph V).Adj a c := hac
            refine ⟨cons hadj .nil, hh.trans ?_, le_rfl⟩
            exact (WalkHomotopic.backtrack (cons h (cons h' .nil)) hadj.symm .nil).symm.trans
              (append_right (hF a b c h h' hadj.symm) (cons hadj .nil))
  refine ⟨connected_top, fun u p => ?_⟩
  obtain ⟨q, hq, hq1⟩ := short p
  cases q with
  | nil => exact hq
  | cons h r =>
    cases r with
    | cons _ _ => simp at hq1
    | nil => exact absurd h ((⊤ : SimpleGraph V).irrefl)

/-- The complete graph with a cell on every triangle, the two-skeleton of a simplex, is simply
connected. -/
theorem isSimplyConnectedWith_simplex (V : Type*) [Nonempty V] :
    (⊤ : SimpleGraph V).IsSimplyConnectedWith (triangles V) :=
  isSimplyConnectedWith_of_triangle_nil fun _ _ _ _ _ _ => cell_nil rfl

/-- The weight of a step of the triangle: `1` forwards, `-1` backwards. -/
def step (a b : Fin 3) : ℤ :=
  if b = a + 1 then 1 else if a = b + 1 then -1 else 0

/-- The winding of a walk round the triangle. -/
def winding : {u v : Fin 3} → (⊤ : SimpleGraph (Fin 3)).Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, @Walk.cons _ _ _ w _ _ p => step u w + winding p

theorem winding_append {u v w : Fin 3} (p : (⊤ : SimpleGraph (Fin 3)).Walk u v)
    (q : (⊤ : SimpleGraph (Fin 3)).Walk v w) :
    winding (p.append q) = winding p + winding q := by
  induction p with
  | nil => simp [winding]
  | cons h p ih => simp [winding, ih, add_assoc]

theorem winding_eq_of_homotopic {F : ∀ u, Set ((⊤ : SimpleGraph (Fin 3)).Walk u u)}
    (hF : ∀ u, ∀ c ∈ F u, winding c = 0) {u v : Fin 3}
    {p q : (⊤ : SimpleGraph (Fin 3)).Walk u v} (h : WalkHomotopic F p q) :
    winding p = winding q := by
  induction h with
  | refl p => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @backtrack a b _ p h q =>
    simp only [winding_append, winding]
    have hab : ∀ a b : Fin 3, a ≠ b → step a b + step b a = 0 := by decide
    have := hab _ _ h.ne
    omega
  | cell p hc q => simp [winding_append, hF _ _ hc]

/-- Once round the triangle. -/
def loop : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) .nil))

/-- A triangle with no cells is not simply connected: going once round it is no trivial loop. -/
theorem not_isSimplyConnectedWith_triangle :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSimplyConnectedWith fun _ => ∅ := fun h => by
  have := winding_eq_of_homotopic (fun u c hc => hc.elim) (h.2 0 loop)
  simp [winding, loop, step] at this

/-- Cells along constant walks do not fill the triangle. -/
theorem not_isSimplyConnectedWith_constant_cells :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSimplyConnectedWith fun _ => {.nil} := fun h => by
  have := winding_eq_of_homotopic (fun u c hc => by rw [hc]; rfl) (h.2 0 loop)
  simp [winding, loop, step] at this

/-- One cell fills the triangle: the loop is then null-homotopic. -/
theorem loop_nil_of_cell {F : ∀ u, Set ((⊤ : SimpleGraph (Fin 3)).Walk u u)} (h : loop ∈ F 0) :
    WalkHomotopic F loop .nil :=
  cell_nil h

/-- The empty walk and the triangle are not homotopic without cells. -/
theorem not_walkHomotopic_loop :
    ¬ WalkHomotopic (fun _ => ∅) loop .nil := fun h => by
  have := winding_eq_of_homotopic (fun u c hc => hc.elim) h
  simp [winding, loop, step] at this

/-- A single cell, attached along the loop at the vertex `0`. -/
def oneCell (u : Fin 3) : Set ((⊤ : SimpleGraph (Fin 3)).Walk u u) :=
  {c | c.support = loop.support}

/-- Example. The triangle with a single cell is simply connected: the cell may be used from every
vertex, at every place of a walk and in both directions. -/
theorem isSimplyConnectedWith_oneCell :
    (⊤ : SimpleGraph (Fin 3)).IsSimplyConnectedWith oneCell := by
  refine isSimplyConnectedWith_of_triangle_nil fun a b c h h' h'' => ?_
  have hloop : WalkHomotopic oneCell loop .nil := cell_nil rfl
  have h1 : ∀ (g : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) (g' : (⊤ : SimpleGraph (Fin 3)).Adj 2 0)
      (g'' : (⊤ : SimpleGraph (Fin 3)).Adj 0 1),
      WalkHomotopic oneCell (cons g (cons g' (cons g'' .nil))) .nil := fun g g' g'' =>
    cell_rotate_nil (F := oneCell) (p := cons g'' .nil) (q := cons g (cons g' .nil)) rfl
  have h2 : ∀ (g : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) (g' : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (g'' : (⊤ : SimpleGraph (Fin 3)).Adj 1 2),
      WalkHomotopic oneCell (cons g (cons g' (cons g'' .nil))) .nil := fun g g' g'' =>
    cell_rotate_nil (F := oneCell) (p := cons g' (cons g'' .nil)) (q := cons g .nil) rfl
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
      | exact absurd h (by decide)
      | exact absurd h' (by decide)
      | exact absurd h'' (by decide)
      | exact hloop
      | exact h1 h h' h''
      | exact h2 h h' h''
      | exact reverse_congr hloop
      | exact reverse_congr (h1 h''.symm h'.symm h.symm)
      | exact reverse_congr (h2 h''.symm h'.symm h.symm)

/-- Without a cell of winding prime to `n`, homotopic walks wind equally often modulo `n`. -/
theorem dvd_winding_sub_of_homotopic {F : ∀ u, Set ((⊤ : SimpleGraph (Fin 3)).Walk u u)} {n : ℤ}
    (hF : ∀ u, ∀ c ∈ F u, n ∣ winding c) {u v : Fin 3}
    {p q : (⊤ : SimpleGraph (Fin 3)).Walk u v} (h : WalkHomotopic F p q) :
    n ∣ winding p - winding q := by
  induction h with
  | refl p => simp
  | symm _ ih => simpa using dvd_neg.2 ih
  | trans _ _ ih ih' => simpa using dvd_add ih ih'
  | @backtrack a b _ p h q =>
    have hab : ∀ a b : Fin 3, a ≠ b → step a b + step b a = 0 := by decide
    simp [winding_append, winding, ← add_assoc, hab _ _ h.ne]
  | cell p hc q => simpa [winding_append, sub_eq_add_neg, add_assoc] using hF _ _ hc

/-- The loop run twice, as the boundary of a single cell. -/
def doubleCell (u : Fin 3) : Set ((⊤ : SimpleGraph (Fin 3)).Walk u u) :=
  {c | c.support = (loop.append loop).support}

/-- Non-example. With a cell that runs twice round it the triangle is not simply connected: the
loop has order two. -/
theorem not_isSimplyConnectedWith_doubleCell :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSimplyConnectedWith doubleCell ∧
      WalkHomotopic doubleCell (loop.append loop) .nil := by
  refine ⟨fun h => ?_, cell_nil rfl⟩
  have hF : ∀ u, ∀ c ∈ doubleCell u, (6 : ℤ) ∣ winding c := by
    intro u c (hc : c.support = _)
    have hu : u = 0 := by
      exact (List.cons.inj ((cons_tail_support c).trans
        (hc.trans (cons_tail_support _).symm))).1
    subst hu
    rw [ext_support hc]
    simp [winding, loop, step, Walk.cons_append]
  have := dvd_winding_sub_of_homotopic hF (h.2 0 loop)
  simp [winding, loop, step] at this

/-- Without cells every walk in the triangle is homotopic to one that never turns back. -/
theorem exists_homotopic_straight {u v : Fin 3} (p : (⊤ : SimpleGraph (Fin 3)).Walk u v) :
    ∃ q : (⊤ : SimpleGraph (Fin 3)).Walk u v,
      WalkHomotopic (fun _ => ∅) p q ∧ (winding q).natAbs = q.length := by
  induction p with
  | nil => exact ⟨.nil, .refl _, rfl⟩
  | @cons a b c h p ih =>
    obtain ⟨q, hq, hlen⟩ := ih
    have hh := append_left (cons h .nil) hq
    have h1 : ∀ a b : Fin 3, a ≠ b → (step a b).natAbs = 1 := by decide
    by_cases hs : (step a b + winding q).natAbs = q.length + 1
    · exact ⟨cons h q, hh, hs⟩
    cases q with
    | nil => exact absurd (by simp [winding, h1 _ _ h.ne]) hs
    | @cons _ d _ h' r =>
      simp only [winding, length_cons] at hlen hs
      have hle : ∀ {x y : Fin 3} (w : (⊤ : SimpleGraph (Fin 3)).Walk x y),
          (winding w).natAbs ≤ w.length := by
        intro x y w
        induction w with
        | nil => simp [winding]
        | @cons x y _ g w ihw =>
          have := h1 _ _ g.ne
          simp only [winding, length_cons]
          omega
      have := hle r
      have e1 := h1 _ _ h.ne
      have e2 := h1 _ _ h'.ne
      have hneg : step b d = -step a b := by omega
      have hd : ∀ a b d : Fin 3, a ≠ b → b ≠ d → step b d = -step a b → d = a := by decide
      obtain rfl := hd a b d h.ne h'.ne hneg
      exact ⟨r, hh.trans (.backtrack .nil h r), by omega⟩

/-- Two walks in the triangle that never turn back and wind equally often are equal. -/
theorem support_eq_of_straight {u v v' : Fin 3} (p : (⊤ : SimpleGraph (Fin 3)).Walk u v)
    (q : (⊤ : SimpleGraph (Fin 3)).Walk u v') (hp : (winding p).natAbs = p.length)
    (hq : (winding q).natAbs = q.length) (h : winding p = winding q) : p.support = q.support := by
  have h1 : ∀ a b : Fin 3, a ≠ b → (step a b).natAbs = 1 := by decide
  have hle : ∀ {x y : Fin 3} (w : (⊤ : SimpleGraph (Fin 3)).Walk x y),
      (winding w).natAbs ≤ w.length := by
    intro x y w
    induction w with
    | nil => simp [winding]
    | @cons x y _ g w ihw =>
      have := h1 _ _ g.ne
      simp only [winding, length_cons]
      omega
  induction p generalizing v' with
  | @nil x =>
    cases q with
    | nil => rfl
    | cons g r => simp only [winding, length_cons, length_nil] at *; omega
  | @cons a b c g p ih =>
    cases q with
    | nil => simp only [winding, length_cons, length_nil] at *; omega
    | @cons _ d _ g' r =>
      simp only [winding, length_cons] at *
      have e1 := h1 _ _ g.ne
      have e2 := h1 _ _ g'.ne
      have := hle p
      have := hle r
      have hs : step a b = step a d := by omega
      have hb : ∀ a b d : Fin 3, a ≠ b → a ≠ d → step a b = step a d → b = d := by decide
      obtain rfl := hb a b d g.ne g'.ne hs
      rw [support_cons, support_cons, ih r (by omega) (by omega) (by omega)]

/-- Value. Without cells two walks in the triangle with the same ends are homotopic exactly when
they wind equally often: the fundamental group of a triangle is infinite cyclic. -/
theorem walkHomotopic_empty_iff {u v : Fin 3} (p q : (⊤ : SimpleGraph (Fin 3)).Walk u v) :
    WalkHomotopic (fun _ => ∅) p q ↔ winding p = winding q := by
  refine ⟨winding_eq_of_homotopic (fun u c hc => hc.elim), fun h => ?_⟩
  obtain ⟨p', hp, hp'⟩ := exists_homotopic_straight p
  obtain ⟨q', hq, hq'⟩ := exists_homotopic_straight q
  have e1 := winding_eq_of_homotopic (fun u c hc => hc.elim) hp
  have e2 := winding_eq_of_homotopic (fun u c hc => hc.elim) hq
  obtain rfl := ext_support (support_eq_of_straight p' q' hp' hq' (by omega))
  exact hp.trans hq.symm

/-- A retraced step may be inserted, as well as removed. -/
theorem backtrack_insert {a b v : V} (h : G.Adj a b) (q : G.Walk a v) :
    WalkHomotopic F q (cons h (cons h.symm q)) :=
  (WalkHomotopic.backtrack .nil h q).symm

/-- A graph that is not connected, two vertices and no edge, is not simply connected. -/
theorem not_isSimplyConnectedWith_disconnected (F : ∀ u, Set ((⊥ : SimpleGraph (Fin 2)).Walk u u)) :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsSimplyConnectedWith F := fun h => by
  obtain ⟨p⟩ := h.1.preconnected 0 1
  cases p with
  | cons h _ => exact h

/-- The empty graph is not simply connected. -/
theorem not_isSimplyConnectedWith_empty (F : ∀ u, Set ((⊥ : SimpleGraph Empty).Walk u u)) :
    ¬ (⊥ : SimpleGraph Empty).IsSimplyConnectedWith F := fun h =>
  h.1.nonempty.elim (fun x => x.elim)

end SimpleGraph.WalkHomotopySanity
