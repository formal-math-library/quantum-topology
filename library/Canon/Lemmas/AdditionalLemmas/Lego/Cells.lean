/-
The complex of the elementary moves and their relations, for standard pants decompositions with seams.
-/
import Canon.Combinatorics.WalkHomotopy
import Canon.Surface.LegoGraph
import Canon.Surface.MarkingComplex

/-!
# The complex of moves and relations

The vertices are the standard markings of a surface up to isotopy and the edges are the twist,
braiding, fusion and S-moves.  Two-cells are attached along squares of moves in disjoint pieces and
along closed walks in a small piece which spell one of finitely many words in the moves.  A move
which does not change the class is a constant step.

## Main definitions

* `AdditionalLemmas.Lego.StandardMarking X`, `AdditionalLemmas.Lego.cls`: standard markings and their classes.
* `AdditionalLemmas.Lego.IsRelator`: the words.
* `AdditionalLemmas.Lego.relatorCells X`: the cells.

## Main results

* `AdditionalLemmas.Lego.homotopic_of_relator`, `AdditionalLemmas.Lego.homotopic_of_square`: what the cells give.
-/

open scoped Manifold ContDiff
open Surface SimpleGraph

noncomputable section

namespace AdditionalLemmas.Lego

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- The walk passes through the vertices of the list in order, with at most one edge between
neighbours of the list, which may be equal. -/
inductive RunsThrough : ∀ {a b : V}, List V → G.Walk a b → Prop
  | nil (a : V) : RunsThrough [a] (.nil : G.Walk a a)
  | cons {a b c : V} {L : List V} {p : G.Walk a b} {q : G.Walk b c} (hp : p.length ≤ 1)
    (hq : RunsThrough (b :: L) q) : RunsThrough (a :: b :: L) (p.append q)

/-- Two walks with at most one edge and the same ends are equal. -/
theorem eq_of_length_le_one {a b : V} {p q : G.Walk a b} (hp : p.length ≤ 1) (hq : q.length ≤ 1) :
    p = q := by
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons h q =>
      cases q with
      | nil => exact absurd h G.irrefl
      | cons _ _ => simp at hq
  | cons h p =>
    cases p with
    | cons _ _ => simp at hp
    | nil =>
      cases q with
      | nil => exact absurd h G.irrefl
      | cons h' q =>
        cases q with
        | nil => rfl
        | cons _ _ => simp at hq

/-- The list determines the walk. -/
theorem RunsThrough.eq {a b : V} {L : List V} {p q : G.Walk a b} (hp : RunsThrough L p)
    (hq : RunsThrough L q) : p = q := by
  induction hp with
  | nil a =>
    cases hq with
    | nil => rfl
  | cons h _ ih =>
    cases hq with
    | cons h' hq => rw [eq_of_length_le_one h h', ih hq]

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

/-! ### Moves -/

/-- The four kinds of moves. -/
inductive MoveKind
  | twist
  | braiding
  | fusion
  | sMove

/-- The second marking comes from the first one by a move of the given kind. -/
def MoveKind.Rel : MoveKind → Marking X → Marking X → Prop
  | .twist => Marking.IsTwistMove
  | .braiding => Marking.IsBraidingMove
  | .fusion => Marking.IsFusionMove
  | .sMove => Marking.IsSMove

/-- A letter is a kind of moves, read forwards or backwards. -/
inductive Letter
  | fwd (k : MoveKind)
  | bwd (k : MoveKind)

/-- The second marking comes from the first one by a move read as the letter says. -/
def Letter.Rel : Letter → Marking X → Marking X → Prop
  | .fwd k, M, N => k.Rel M N
  | .bwd k, M, N => k.Rel N M

/-- The second class comes from the first one by a move read as the letter says. -/
def Letter.Leads (l : Letter) (a b : StandardMarkingClass X) : Prop :=
  ∃ M N : Marking X, M.toClass = a.1 ∧ N.toClass = b.1 ∧ l.Rel M N

/-- The word leads through the classes of the list. -/
def Spells : List Letter → List (StandardMarkingClass X) → Prop
  | [], [_] => True
  | l :: w, a :: b :: L => l.Leads a b ∧ Spells w (b :: L)
  | _, _ => False

open Letter MoveKind in
/-- The **relators** for pieces of genus `g` with `b` ends: words in the moves which lead back to the
first marking. -/
inductive IsRelator : ℕ → ℕ → List Letter → Prop
  | pants : IsRelator 0 3 [fwd braiding, fwd braiding, fwd twist]
  | hexagon : IsRelator 0 4
      [fwd fusion, fwd braiding, fwd fusion, fwd braiding, fwd fusion, bwd braiding]
  | pentagon : IsRelator 0 5 [fwd fusion, fwd fusion, fwd fusion, fwd fusion, fwd fusion]
  | torus_square : IsRelator 1 1 [fwd sMove, fwd sMove, bwd braiding]
  | torus_cube : IsRelator 1 1 [fwd twist, fwd sMove, fwd twist, fwd sMove, fwd twist, bwd sMove]
  | torus_two_holes : IsRelator 1 2 [bwd sMove, fwd fusion, bwd twist, fwd twist, fwd fusion,
      fwd sMove, fwd fusion, fwd fusion, bwd braiding]
  | twist {g b : ℕ} (h : (g = 0 ∧ b = 3) ∨ (g = 0 ∧ b = 4) ∨ (g = 1 ∧ b = 1)) (k : MoveKind) :
      IsRelator g b [fwd k, fwd .twist, bwd k, bwd .twist]

/-! ### Standard markings and cells -/

omit [FiniteDimensional ℝ E] [T2Space S] in
variable (X) in
/-- The standard markings. -/
abbrev StandardMarking : Type _ :=
  {M : Marking X // M.IsStandard}

/-- The class of a standard marking. -/
def cls (M : StandardMarking X) : StandardMarkingClass X :=
  ⟨M.1.toClass, M.1, rfl, M.2⟩

variable (X) in
/-- The **cells** of the complex of moves: the closed walks through

* the corners of a square of changes in two disjoint pieces;
* the classes of markings which pairwise agree outside one piece, if a relator for this piece leads
  through them. -/
def relatorCells (a : StandardMarkingClass X) : Set ((Surface.legoGraph X).Walk a a) :=
  {p | (∃ (M M₁ M₁₂ M₂ : StandardMarking X) (U₁ U₂ : Set S), Disjoint U₁ U₂ ∧
      Marking.AgreeOutside U₁ M.1 M₁.1 ∧ Marking.AgreeOutside U₁ M₂.1 M₁₂.1 ∧
      Marking.AgreeOutside U₂ M.1 M₂.1 ∧ Marking.AgreeOutside U₂ M₁.1 M₁₂.1 ∧
      RunsThrough [cls M, cls M₁, cls M₁₂, cls M₂, cls M] p) ∨
    ∃ (U : Set S) (g b : ℕ) (w : List Letter) (L : List (StandardMarking X)), IsOfType U g 0 b ∧
      IsRelator g b w ∧ (∀ M ∈ L, ∀ N ∈ L, Marking.AgreeOutside U M.1 N.1) ∧
      Spells w (L.map cls) ∧ RunsThrough (L.map cls) p}

/-- A cell is null. -/
theorem homotopic_nil_of_mem {V : Type*} {G : SimpleGraph V} {F : ∀ u, Set (G.Walk u u)} {a : V}
    {p : G.Walk a a} (hp : p ∈ F a) : WalkHomotopic F p .nil := by
  simpa using WalkHomotopic.cell (F := F) .nil hp .nil

/-- **Relators.**  A closed walk through markings which pairwise agree outside one piece is null if a
relator for this piece leads through them. -/
theorem homotopic_of_relator {U : Set S} {g b : ℕ} {w : List Letter} {L : List (StandardMarking X)}
    (hU : IsOfType U g 0 b) (hw : IsRelator g b w)
    (hL : ∀ M ∈ L, ∀ N ∈ L, Marking.AgreeOutside U M.1 N.1) (hs : Spells w (L.map cls))
    {a : StandardMarkingClass X} {p : (Surface.legoGraph X).Walk a a}
    (hp : RunsThrough (L.map cls) p) : WalkHomotopic (relatorCells X) p .nil :=
  homotopic_nil_of_mem (.inr ⟨U, g, b, w, L, hU, hw, hL, hs, hp⟩)

/-- **Squares.**  Moves in disjoint pieces commute. -/
theorem homotopic_of_square {M M₁ M₁₂ M₂ : StandardMarking X} {U₁ U₂ : Set S}
    (hd : Disjoint U₁ U₂) (h₁ : Marking.AgreeOutside U₁ M.1 M₁.1)
    (h₁' : Marking.AgreeOutside U₁ M₂.1 M₁₂.1) (h₂ : Marking.AgreeOutside U₂ M.1 M₂.1)
    (h₂' : Marking.AgreeOutside U₂ M₁.1 M₁₂.1) {a : StandardMarkingClass X}
    {p : (Surface.legoGraph X).Walk a a}
    (hp : RunsThrough [cls M, cls M₁, cls M₁₂, cls M₂, cls M] p) :
    WalkHomotopic (relatorCells X) p .nil :=
  homotopic_nil_of_mem (.inl ⟨M, M₁, M₁₂, M₂, U₁, U₂, hd, h₁, h₁', h₂, h₂', hp⟩)

end AdditionalLemmas.Lego
