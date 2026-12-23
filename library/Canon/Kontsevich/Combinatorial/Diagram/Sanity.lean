/-
Tests for decomposed parenthesised diagrams.
-/
import Canon.Knot.Standard
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnLinking
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Numbers
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Steps
import Canon.Lemmas.Kontsevich.Combinatorial.Stack
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.NonAssocWordSubst
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# Tests for decomposed parenthesised diagrams

The cuts and pieces of the levels; a circle, the two kinks, the Hopf link, the two
trefoils and the hump as diagrams, with their walks, self-writhes and words of slabs; the levels
and the numbering determine a diagram; q-tangle diagrams with points on their outer lines, their
products, and the cutting of a diagram into two; lists of levels that are no diagram,
no levels only for the empty link, and one component for the round circle;
the round circle in a box is drawn by the circle directed anticlockwise, and only with that
direction; that diagram presents the unknot with framing `0` and with no other framing.
-/

namespace Kontsevich.ParenthesizedDiagramSanity

open scoped Manifold ContDiff
open Autonomous.WordCat (Slab IsPath)

open ParenthesizedDiagram

noncomputable section

/-- One point on a cut. -/
def x : FreeMagma Unit := .of ()

/-- A move with `A (B C)` above has `(A B) C` below, and the reverse move has them exchanged. -/
theorem brackets_move :
    (Level.Shape.move false x 0 x x x (hi := by decide)).above =
        (((x * (x * x) : FreeMagma Unit)) : WithOne _) ∧
      (Level.Shape.move false x 0 x x x (hi := by decide)).below =
        (((x * x * x : FreeMagma Unit)) : WithOne _) ∧
      (Level.Shape.move true x 0 x x x (hi := by decide)).above =
        (((x * x * x : FreeMagma Unit)) : WithOne _) ∧
      (Level.Shape.move true x 0 x x x (hi := by decide)).below =
        (((x * (x * x) : FreeMagma Unit)) : WithOne _) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A move of longer words at an inner place keeps the other brackets. -/
theorem brackets_move_inner :
    (Level.Shape.move false (x * x) 1 (x * x) x x (hi := by decide)).above =
        (((x * ((x * x) * (x * x)) : FreeMagma Unit)) : WithOne _) ∧
      (Level.Shape.move false (x * x) 1 (x * x) x x (hi := by decide)).below =
        (((x * ((x * x) * x * x) : FreeMagma Unit)) : WithOne _) :=
  ⟨rfl, rfl⟩

/-- The two points of a crossing, a maximum or a minimum are an innermost pair, which is absent
above a maximum and below a minimum. -/
theorem brackets_pieces (b : Bool) :
    (Level.Shape.crossing b (x * x) 1 (hi := by decide)).above =
        (((x * (x * x) : FreeMagma Unit)) : WithOne _) ∧
      (Level.Shape.crossing b (x * x) 1 (hi := by decide)).below =
        (Level.Shape.crossing b (x * x) 1 (hi := by decide)).above ∧
      (Level.Shape.cap (x * x) 1 (hi := by decide)).above = ((x : FreeMagma Unit) : WithOne _) ∧
      (Level.Shape.cap (x * x) 1 (hi := by decide)).below =
        (((x * (x * x) : FreeMagma Unit)) : WithOne _) ∧
      (Level.Shape.cup (x * x) 1 (hi := by decide)).above =
        (Level.Shape.cap (x * x) 1 (hi := by decide)).below ∧
      (Level.Shape.cup (x * x) 1 (hi := by decide)).below =
        (Level.Shape.cap (x * x) 1 (hi := by decide)).above :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- At a level of positive type the strand from the bottom left to the top right is over. -/
theorem over_crossing :
    (Level.Shape.crossing true (x * x) 1 (hi := by decide)).row = [.id, .crossPos] ∧
      (Level.Shape.crossing false (x * x) 1 (hi := by decide)).row = [.id, .crossNeg] ∧
      Diagram.Elementary.crossPos.over (false, 0) = true ∧
      Diagram.Elementary.crossPos.over (true, 1) = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- The pieces of a maximum and of a minimum between vertical strands. -/
theorem row_extrema :
    (Level.Shape.cap (x * x * x) 1 (hi := by decide)).row = [.id, .max, .id] ∧
      (Level.Shape.cup (x * x * x) 1 (hi := by decide)).row = [.id, .min, .id] :=
  ⟨rfl, rfl⟩

/-- A lone crossing of two strands is a level. -/
theorem exists_row_crossing : ∃ l : Level.Shape, l.row = [Diagram.Elementary.crossPos] :=
  ⟨.crossing true x 0 (hi := by decide), rfl⟩

/-- The word `(- +)` of a strand directed upwards on the left of one directed downwards. -/
def upDown : NonAssocWord Bool := .of true * .of false

/-- The word `(+ -)`. -/
def downUp : NonAssocWord Bool := .of false * .of true

/-- The circle, directed anticlockwise. -/
def circle : ParenthesizedDiagram 1 where
  slices := [⟨.cap x 0 (hi := by decide), 1, downUp, rfl, rfl, by decide⟩,
    ⟨.cup x 0 (hi := by decide), downUp, 1, rfl, rfl, by decide⟩]
  walk := fun _ => [(1, 0), (1, 1)]
  joins := rfl
  walk_follows := fun _ => ⟨(1, true, 0), by decide, by decide⟩
  exhausts := by decide
  walk_ne_nil := by decide
  walk_start := by decide

/-- The circle, directed clockwise. -/
def circle' : ParenthesizedDiagram 1 where
  slices := [⟨.cap x 0 (hi := by decide), 1, upDown, rfl, rfl, by decide⟩,
    ⟨.cup x 0 (hi := by decide), upDown, 1, rfl, rfl, by decide⟩]
  walk := fun _ => [(1, 1), (1, 0)]
  joins := rfl
  walk_follows := fun _ => ⟨(1, true, 1), by decide, by decide⟩
  exhausts := by decide
  walk_ne_nil := by decide
  walk_start := by decide

/-- The levels of the unknot with one crossing of the given type. -/
def kinkSlices (b : Bool) : List Level :=
  [⟨.cap x 0 (hi := by decide), 1, upDown, rfl, rfl, by decide⟩,
    ⟨.crossing b x 0 (hi := by decide), upDown, downUp, rfl, rfl, by revert b; decide⟩,
    ⟨.cup x 0 (hi := by decide), downUp, 1, rfl, rfl, by decide⟩]

/-- The unknot with one crossing of the given type. -/
def kink (b : Bool) : ParenthesizedDiagram 1 where
  slices := kinkSlices b
  walk := fun _ => [(1, 1), (2, 0), (2, 1), (1, 0)]
  joins := rfl
  walk_follows := fun _ => ⟨(1, true, 1), by revert b; decide, by revert b; decide⟩
  exhausts := by revert b; decide
  walk_ne_nil := by decide
  walk_start := by revert b; decide

/-- The Hopf link, with two equal crossings. -/
def hopf (b : Bool) : ParenthesizedDiagram 2 where
  slices :=
    let w : NonAssocWord Bool := upDown * .of true * .of false
    let m : NonAssocWord Bool := .of true * downUp * .of false
    let c : NonAssocWord Bool := .of true * upDown * .of false
    [⟨.cap x 0 (hi := by decide), 1, upDown, rfl, rfl, by decide⟩,
      ⟨.cap (x * x * x) 2 (hi := by decide), upDown, upDown * upDown, rfl, rfl, by decide⟩,
      ⟨.move false x 0 (x * x) x x (hi := by decide), upDown * upDown, w, rfl, rfl, by decide⟩,
      ⟨.move true (x * x) 0 x x x (hi := by decide), w, m, rfl, rfl, by decide⟩,
      ⟨.crossing b (x * x * x) 1 (hi := by decide), m, c, rfl, rfl, by revert b; decide⟩,
      ⟨.crossing b (x * x * x) 1 (hi := by decide), c, m, rfl, rfl, by revert b; decide⟩,
      ⟨.move false (x * x) 0 x x x (hi := by decide), m, w, rfl, rfl, by decide⟩,
      ⟨.move true x 0 (x * x) x x (hi := by decide), w, upDown * upDown, rfl, rfl, by decide⟩,
      ⟨.cup (x * x * x) 2 (hi := by decide), upDown * upDown, upDown, rfl, rfl, by decide⟩,
      ⟨.cup x 0 (hi := by decide), upDown, 1, rfl, rfl, by decide⟩]
  walk :=
    ![[(1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (9, 1), (9, 0), (8, 0),
        (7, 0), (6, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)],
      [(2, 3), (3, 3), (4, 3), (5, 3), (6, 3), (7, 3), (8, 3), (8, 2), (7, 2), (6, 2), (5, 1),
        (4, 2), (3, 2), (2, 2)]]
  joins := rfl
  walk_follows := Fin.forall_fin_two.2
    ⟨⟨(1, true, 1), by revert b; decide, by revert b; decide⟩,
      ⟨(2, true, 3), by revert b; decide, by revert b; decide⟩⟩
  exhausts := by revert b; decide
  walk_ne_nil := by decide
  walk_start := Fin.forall_fin_two.2 ⟨by revert b; decide, by revert b; decide⟩

/-- A trefoil as the plat of three equal crossings between two maxima and two minima, the two
strands that cross directed downwards. -/
def trefoil (b : Bool) : ParenthesizedDiagram 1 where
  slices :=
    let w : NonAssocWord Bool := upDown * .of false * .of true
    let m : NonAssocWord Bool := .of true * (.of false * .of false) * .of true
    [⟨.cap x 0 (hi := by decide), 1, upDown, rfl, rfl, by decide⟩,
      ⟨.cap (x * x * x) 2 (hi := by decide), upDown, upDown * downUp, rfl, rfl, by decide⟩,
      ⟨.move false x 0 (x * x) x x (hi := by decide), upDown * downUp, w, rfl, rfl, by decide⟩,
      ⟨.move true (x * x) 0 x x x (hi := by decide), w, m, rfl, rfl, by decide⟩,
      ⟨.crossing b (x * x * x) 1 (hi := by decide), m, m, rfl, rfl, by revert b; decide⟩,
      ⟨.crossing b (x * x * x) 1 (hi := by decide), m, m, rfl, rfl, by revert b; decide⟩,
      ⟨.crossing b (x * x * x) 1 (hi := by decide), m, m, rfl, rfl, by revert b; decide⟩,
      ⟨.move false (x * x) 0 x x x (hi := by decide), m, w, rfl, rfl, by decide⟩,
      ⟨.move true x 0 (x * x) x x (hi := by decide), w, upDown * downUp, rfl, rfl, by decide⟩,
      ⟨.cup (x * x * x) 2 (hi := by decide), upDown * downUp, upDown, rfl, rfl, by decide⟩,
      ⟨.cup x 0 (hi := by decide), upDown, 1, rfl, rfl, by decide⟩]
  walk := fun _ => [(1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (8, 2), (9, 2), (9, 3),
    (8, 3), (7, 3), (6, 3), (5, 3), (4, 3), (3, 3), (2, 3), (2, 2), (3, 2), (4, 2), (5, 1), (6, 2),
    (7, 1), (8, 1), (9, 1), (10, 1), (10, 0), (9, 0), (8, 0), (7, 0), (6, 0), (5, 0), (4, 0),
    (3, 0), (2, 0), (1, 0)]
  joins := rfl
  walk_follows := fun _ => ⟨(1, true, 1), by revert b; decide, by revert b; decide +kernel⟩
  exhausts := by revert b; decide +kernel
  walk_ne_nil := by decide
  walk_start := fun _ => by revert b; decide +kernel

/-- Three crossings of one sign and one component: the self-writhe of the trefoil of negative
type is `-3`, that of its mirror image `3`. -/
theorem selfWrithe_trefoil :
    (trefoil false).selfWrithe 0 = -3 ∧ (trefoil true).selfWrithe 0 = 3 := by
  constructor <;> decide +kernel

/-- The hump has two maxima, two minima and one move of brackets, from `x (x (x x))` to
`x ((x x) x)`, and its one component runs through every point of every cut. -/
theorem hump_shape :
    ParenthesizedDiagram.hump.rows = [[.max], [.id, .id, .max], [.id, .id, .id, .id],
        [.id, .min, .id], [.min]] ∧
      ParenthesizedDiagram.hump.levels.map Level.Shape.above =
        1 :: [x * x, x * (x * (x * x)), x * (x * x * x), x * x].map
          (fun t : FreeMagma Unit => (t : WithOne (FreeMagma Unit))) ∧
      (ParenthesizedDiagram.hump.walk 0).length = 12 := by
  refine ⟨rfl, ?_, by decide⟩
  rfl

/-- The component of a circle runs once through the two points of the middle cut, in its
direction. -/
theorem walk_circle :
    circle.walk 0 = [(1, 0), (1, 1)] ∧ circle'.walk 0 = [(1, 1), (1, 0)] := by
  constructor <;> decide

/-- The two components of the Hopf link have no point in common. -/
theorem walk_hopf : ∀ p ∈ (hopf true).walk 0, p ∉ (hopf true).walk 1 := by decide

/-- No point of a cut lies on two components. -/
theorem notMem_walk_of_ne {k : ℕ} (D : ParenthesizedDiagram k) {c c' : Fin k} (hc : c ≠ c')
    {p : ℕ × ℕ} (hp : p ∈ D.walk c) : p ∉ D.walk c' := by
  intro hp'
  have hs : p ∈ Level.cutPoints D.dirs D.levels.length :=
    D.covers.subset (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨c, rfl⟩, hp⟩)
  exact hc (((D.componentOf_eq_iff ⟨p, hs⟩ c).2 hp).symm.trans
    ((D.componentOf_eq_iff ⟨p, hs⟩ c').2 hp'))

/-- The levels of a kink fix its walk up to the point where it starts: the component is followed
in its direction. -/
theorem walk_kink_isRotated (D : ParenthesizedDiagram 1) (b : Bool)
    (h : D.slices = (kink b).slices) : (D.walk 0).IsRotated [(1, 1), (2, 0), (2, 1), (1, 0)] := by
  obtain ⟨⟨j, top, i⟩, ha, hg⟩ := D.walk_follows 0
  rw [h] at ha hg
  have hmem : ∀ p ∈ D.walk 0,
      p ∈ Level.cutPoints (Level.dirsOf (kink b).slices) (Level.shapes (kink b).slices).length := by
    intro p hp
    rw [← h]
    exact D.exhausts.subset (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨0, rfl⟩, hp⟩)
  rw [← hg] at hmem ⊢
  have hfirst := hmem (Level.cutPoint (j, top, i)) (List.mem_map.2 ⟨_, by
    rw [Diagram.Sliced.orbit, show Diagram.Sliced.numEnds
      ((Level.shapes (kink b).slices).map Level.Shape.row) = 8 from by cases b <;> rfl,
      Diagram.Sliced.orbitAux]
    exact List.mem_cons_self .., rfl⟩)
  rw [show Level.cutPoints (Level.dirsOf (kink b).slices) (Level.shapes (kink b).slices).length =
    [(1, 0), (1, 1), (2, 0), (2, 1)] from by cases b <;> rfl] at hfirst
  obtain ⟨hj, hi⟩ : j < 3 ∧ i < 2 := by
    cases top <;> simp [Level.cutPoint] at hfirst <;> omega
  clear hg hmem h
  revert ha hfirst
  revert top b
  interval_cases j <;> interval_cases i <;> decide

/-- No base point is chosen: with the levels of a kink the walk begins at its highest downward
point and nowhere else. -/
theorem walk_kink_eq (D : ParenthesizedDiagram 1) (b : Bool) (h : D.slices = kinkSlices b) :
    D.walk 0 = [(1, 1), (2, 0), (2, 1), (1, 0)] := by
  have hs := D.walk_start 0
  have hr := walk_kink_isRotated D b h
  rw [h] at hs
  obtain ⟨n, hn⟩ := hr.symm
  rw [← List.rotate_mod] at hn
  rw [← hn] at hs ⊢
  clear hr hn h
  have hlt : n % [((1 : ℕ), (1 : ℕ)), (2, 0), (2, 1), (1, 0)].length < 4 :=
    Nat.mod_lt _ (by decide)
  generalize n % [((1 : ℕ), (1 : ℕ)), (2, 0), (2, 1), (1, 0)].length = r at hs hlt ⊢
  revert hs b
  interval_cases r <;> decide

/-- Of two downward points of one cut the left one comes first. -/
theorem startsFirst_leftmost :
    Level.StartsFirst [[false, false]] [(0, 0), (0, 1)] ∧
      ¬ Level.StartsFirst [[false, false]] [(0, 1), (0, 0)] := by
  decide

/-- The levels and the numbering of the components determine a diagram. -/
theorem eq_of_slices_eq {k : ℕ} (D D' : ParenthesizedDiagram k) (h : D.slices = D'.slices)
    (hc : ∀ c x, x ∈ D.walk c ↔ x ∈ D'.walk c) : D = D' := by
  suffices hw : D.walk = D'.walk by
    cases D
    cases D'
    cases h
    cases hw
    rfl
  funext c
  have hd : D'.dirs = D.dirs := congrArg Level.dirsOf h.symm
  obtain ⟨g, hg, hw⟩ := D.walk_eq c
  obtain ⟨g', hg', hw'⟩ := D'.walk_eq c
  -- the first points are the same
  have head : ∀ (E : ParenthesizedDiagram k) e,
      (Diagram.Sliced.orbit E.rows e).map Level.cutPoint = E.walk c →
        ∀ y, (E.walk c).headD y = Level.cutPoint e ∧ Level.cutPoint e ∈ E.walk c := by
    intro E e he y
    obtain ⟨m, -, -, hm, -⟩ := Diagram.Sliced.exists_orbitAux_eq_iterate E.rows e
      (Diagram.Sliced.numEnds E.rows) e
    change Diagram.Sliced.orbit E.rows e = _ at hm
    rw [hm] at he
    cases m with
    | zero => exact absurd he.symm (E.walk_ne_nil c)
    | succ m => rw [← he]; simp [List.iterate]
  obtain ⟨⟨y, hy⟩, hyc, hyu⟩ := D.exists_isUp_eq_false c
  have hyw := (D.componentOf_eq_iff _ _).1 hyc
  obtain ⟨h1, -⟩ := D.walk_start c y hyw hyu
  obtain ⟨h1', -⟩ := D'.walk_start c y ((hc c y).1 hyw) (by rw [show Level.dirsOf D'.slices =
    Level.dirsOf D.slices from congrArg Level.dirsOf h.symm]; exact hyu)
  rw [(head D g hw y).1] at h1
  rw [(head D' g' hw' y).1] at h1'
  obtain ⟨-, h2⟩ := D.walk_start c _ ((hc c _).2 (head D' g' hw' y).2)
    (by rw [show Level.dirsOf D.slices = Level.dirsOf D'.slices from congrArg Level.dirsOf h];
        exact h1')
  obtain ⟨-, h2'⟩ := D'.walk_start c _ ((hc c _).1 (head D g hw y).2)
    (by rw [show Level.dirsOf D'.slices = Level.dirsOf D.slices from congrArg Level.dirsOf h.symm];
        exact h1)
  rw [(head D g hw _).1] at h2
  rw [(head D' g' hw' _).1] at h2'
  have hp : Level.cutPoint g' = Level.cutPoint g := Prod.ext (by omega) (by omega)
  have hgg : g' = g := by
    rw [← D'.entrance_cutPoint hg', ← D.entrance_cutPoint hg, hp, hd]
  rw [← hw, ← hw', hgg, show D'.levels = D.levels from congrArg Level.shapes h.symm]

/-- The kink's walk run backwards, against the directions, is the walk of no diagram from any
point. -/
theorem walk_kink_ne_backwards (D : ParenthesizedDiagram 1) (b : Bool)
    (h : D.slices = (kink b).slices) :
    ¬ (D.walk 0).IsRotated [(1, 0), (2, 1), (2, 0), (1, 1)] := by
  rw [walk_kink_eq D b h]
  decide

/-- A crossing of positive type of one component with itself, its strands directed opposite
ways, is negative; the mirror image is positive. -/
theorem selfWrithe_kink : (kink true).selfWrithe 0 = -1 ∧ (kink false).selfWrithe 0 = 1 := by
  constructor <;> decide

/-- The self-writhe of a knot diagram is the writhe of its picture. -/
theorem selfWrithe_eq_writhe :
    (∀ b, (kink b).selfWrithe 0 = Diagram.Sliced.writhe (kink b).rows (kink b).dirs) ∧
      ParenthesizedDiagram.hump.selfWrithe 0 = Diagram.Sliced.writhe ParenthesizedDiagram.hump.rows ParenthesizedDiagram.hump.dirs := by
  constructor <;> decide

/-- Crossings of different components do not count for the self-writhe, though the writhe of
the Hopf link diagram is not zero. -/
theorem selfWrithe_hopf :
    (hopf true).selfWrithe 0 = 0 ∧ (hopf true).selfWrithe 1 = 0 ∧
      Diagram.Sliced.writhe (hopf true).rows (hopf true).dirs = -2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The tree and the marked place of a level. -/
def place : Level.Shape → FreeMagma Unit × ℕ
  | .crossing _ t i => (t, i)
  | .cap t i => (t, i)
  | .cup t i => (t, i)
  | .move _ t i _ _ _ => (t, i)

/-- The marked place of every level is a leaf of its tree. -/
theorem place_lt (l : Level.Shape) : (place l).2 < (place l).1.length := by
  cases l <;> assumption

/-- Every leaf of every tree is the marked place of a maximum, of a minimum, of a crossing of
either type and of every move of brackets. -/
theorem exists_place {t : FreeMagma Unit} {i : ℕ} (hi : i < t.length) (b : Bool)
    (A B C : FreeMagma Unit) :
    place (.cap t i (hi := hi)) = (t, i) ∧ place (.cup t i (hi := hi)) = (t, i) ∧
      place (.crossing b t i (hi := hi)) = (t, i) ∧
      place (.move b t i A B C (hi := hi)) = (t, i) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A tree with one leaf has the one place `0`. -/
theorem place_one_leaf (l : Level.Shape) (h : (place l).1 = x) : (place l).2 = 0 := by
  have := place_lt l
  rw [h] at this
  simpa [x] using this

/-- The two points of a crossing, a maximum or a minimum form a sub-word `(x x)` of the brackets
of their cuts, and the three sub-words of a move form `A (B C)` on one cut and `(A B) C` on the
other, both at the marked place. -/
theorem pieces_are_subwords (l : Level) :
    match l.shape with
    | .crossing _ _ _ => NonAssocWord.Subword Level.Shape.pair (Level.unsigned l.top) ∧
        NonAssocWord.Subword Level.Shape.pair (Level.unsigned l.bottom)
    | .cap _ _ => NonAssocWord.Subword Level.Shape.pair (Level.unsigned l.bottom)
    | .cup _ _ => NonAssocWord.Subword Level.Shape.pair (Level.unsigned l.top)
    | .move rev _ _ A B C =>
      NonAssocWord.Subword (if rev then Level.Shape.leftWord A B C else Level.Shape.rightWord A B C)
          (Level.unsigned l.top) ∧
        NonAssocWord.Subword (if rev then Level.Shape.rightWord A B C else Level.Shape.leftWord A B C)
          (Level.unsigned l.bottom) := by
  obtain ⟨s, top, bottom, ht, hb, -⟩ := l
  cases s with
  | crossing b t i => exact ⟨⟨t, i, by assumption, ht.symm⟩, ⟨t, i, by assumption, hb.symm⟩⟩
  | cap t i => exact ⟨t, i, by assumption, hb.symm⟩
  | cup t i => exact ⟨t, i, by assumption, ht.symm⟩
  | move rev t i A B C => exact ⟨⟨t, i, by assumption, ht.symm⟩, ⟨t, i, by assumption, hb.symm⟩⟩

/-- The piece stands at its place among the letters of the cuts: the pair of a crossing is
preceded by `i` letters of the tree and followed by the rest, so it needs `i + 1` to be a point of
both cuts. -/
theorem crossing_pair_place (l : Level) (b : Bool) (t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) (h : l.shape = .crossing b t i (hi := hi)) :
    (Level.signList l.top).length = t.length + 1 ∧
      i + 1 < (Level.signList l.top).length := by
  have hu : ∀ w : NonAssocWord Bool, (Level.signList w).length =
      (FreeMonoid.toList (NonAssocWord.toFreeMonoid (Level.unsigned w))).length := by
    intro w
    refine WithOne.cases_on w rfl fun a => ?_
    show (FreeMonoid.toList (NonAssocWord.toFreeMonoid
        ((a : WithOne (FreeMagma Bool)) : NonAssocWord Bool))).length =
      (FreeMonoid.toList (NonAssocWord.toFreeMonoid
        ((FreeMagma.map (fun _ => ()) a : FreeMagma Unit) : WithOne (FreeMagma Unit)))).length
    erw [NonAssocWord.length_toList_toFreeMonoid_coe, NonAssocWord.length_toList_toFreeMonoid_coe]
    induction a with
    | ih1 a => rfl
    | ih2 x y hx hy => show x.length + y.length = _ + _; rw [hx, hy]; rfl
  rw [hu, l.unsigned_top, h]
  show (FreeMonoid.toList (NonAssocWord.toFreeMonoid
    (NonAssocWord.substAt Level.Shape.pair t i))).length = _ ∧ i + 1 < (FreeMonoid.toList
    (NonAssocWord.toFreeMonoid (NonAssocWord.substAt Level.Shape.pair t i))).length
  rw [NonAssocWord.toList_toFreeMonoid_substAt _ _ hi]
  simp only [List.length_append, List.length_take, List.length_drop,
    NonAssocWord.length_toList_toFreeMonoid_coe,
    show (FreeMonoid.toList (NonAssocWord.toFreeMonoid Level.Shape.pair)).length = 2 from rfl]
  omega

/-- In the Hopf link the signs of the two strands at a crossing are read on the cut below the
crossing. -/
theorem slab_hopf :
    (hopf true).slab 4 (.crossing true (x * x * x) 1 (hi := by decide)) =
        some ⟨[false], .box (true, false, true), [true]⟩ ∧
      (hopf true).slab 5 (.crossing true (x * x * x) 1 (hi := by decide)) =
        some ⟨[false], .box (true, true, false), [true]⟩ :=
  ⟨rfl, rfl⟩

/-- The elementary pieces with every reversal of their strands: a crossing of either type with
any two signs above, which change places below; a maximum and a minimum with either pair of
opposite signs. -/
theorem exists_level_pieces (b u v : Bool) :
    (∃ l : Level, l.shape = .crossing b x 0 (hi := by decide) ∧
        l.top = .of u * .of v ∧ l.bottom = .of v * .of u) ∧
      (∃ l : Level, l.shape = .cap x 0 (hi := by decide) ∧ l.top = 1 ∧
        l.bottom = .of u * .of (!u)) ∧
      ∃ l : Level, l.shape = .cup x 0 (hi := by decide) ∧ l.top = .of u * .of (!u) ∧
        l.bottom = 1 :=
  ⟨⟨⟨.crossing b x 0 (hi := by decide), .of u * .of v, .of v * .of u, rfl, rfl,
      by revert b u v; decide⟩, rfl, rfl, rfl⟩,
    ⟨⟨.cap x 0 (hi := by decide), 1, .of u * .of (!u), rfl, rfl, by revert u; decide⟩,
      rfl, rfl, rfl⟩,
    ⟨⟨.cup x 0 (hi := by decide), .of u * .of (!u), 1, rfl, rfl, by revert u; decide⟩,
      rfl, rfl, rfl⟩⟩

/-- Two strands cross on the left of a third one, which goes straight down. -/
theorem exists_level_crossing_left (b u v w : Bool) :
    ∃ l : Level, l.shape = .crossing b (x * x) 0 (hi := by decide) ∧
      l.top = .of u * .of v * .of w ∧ l.bottom = .of v * .of u * .of w :=
  ⟨⟨.crossing b (x * x) 0 (hi := by decide), .of u * .of v * .of w, .of v * .of u * .of w, rfl, rfl,
    by revert b u v w; decide⟩, rfl, rfl, rfl⟩

/-- A move carries `a (b c)` above and `(a b) c` below, for any three signs, and the reverse move
the other way. -/
theorem exists_level_move (a b c : Bool) :
    (∃ l : Level, l.shape = .move false x 0 x x x (hi := by decide) ∧
        l.top = .of a * (.of b * .of c) ∧ l.bottom = .of a * .of b * .of c) ∧
      ∃ l : Level, l.shape = .move true x 0 x x x (hi := by decide) ∧
        l.top = .of a * .of b * .of c ∧ l.bottom = .of a * (.of b * .of c) :=
  ⟨⟨⟨.move false x 0 x x x (hi := by decide), .of a * (.of b * .of c), .of a * .of b * .of c,
      rfl, rfl, by revert a b c; decide⟩, rfl, rfl, rfl⟩,
    ⟨⟨.move true x 0 x x x (hi := by decide), .of a * .of b * .of c, .of a * (.of b * .of c),
      rfl, rfl, by revert a b c; decide⟩, rfl, rfl, rfl⟩⟩

/-- No level runs a maximum or a minimum the same way at both its ends. -/
theorem no_level_extremum_equal (l : Level) (a : Bool) :
    (l.shape = .cap x 0 (hi := by decide) → l.bottom ≠ .of a * .of a) ∧
      (l.shape = .cup x 0 (hi := by decide) → l.top ≠ .of a * .of a) := by
  constructor <;> intro hs he
  · have ht : l.top = 1 := by
      have h := l.unsigned_top
      rw [hs] at h
      revert h
      exact WithOne.cases_on l.top (fun _ => rfl) fun t h => absurd h WithOne.coe_ne_one
    have := l.oriented
    rw [hs, he, ht] at this
    revert this
    cases a <;> decide
  · have ht : l.bottom = 1 := by
      have h := l.unsigned_bottom
      rw [hs] at h
      revert h
      exact WithOne.cases_on l.bottom (fun _ => rfl) fun t h => absurd h WithOne.coe_ne_one
    have := l.oriented
    rw [hs, he, ht] at this
    revert this
    cases a <;> decide

/-- A crossing does not keep two different signs in their places, and a move changes neither the
signs nor the kind of its brackets. -/
theorem no_level_wrong_words (l : Level) (b : Bool) :
    (l.shape = .crossing b x 0 (hi := by decide) →
        ¬ (l.top = .of true * .of false ∧ l.bottom = .of true * .of false)) ∧
      (l.shape = .move false x 0 x x x (hi := by decide) →
        l.top ≠ .of true * .of true * .of true ∧
          ¬ (l.top = .of true * (.of true * .of true) ∧
            l.bottom = .of false * .of true * .of true)) := by
  refine ⟨fun hs he => ?_, fun hs => ⟨fun he => ?_, fun he => ?_⟩⟩
  · have := l.oriented
    rw [hs, he.1, he.2] at this
    revert this
    cases b <;> decide
  · have := l.unsigned_top
    rw [hs, he] at this
    change ((x * x * x : FreeMagma Unit) : WithOne (FreeMagma Unit)) =
      ((x * (x * x) : FreeMagma Unit) : WithOne (FreeMagma Unit)) at this
    cases WithOne.coe_injective this
  · have := l.oriented
    rw [hs, he.1, he.2] at this
    exact absurd this (by decide)

/-- The word of slabs of a diagram, read upwards. -/
def word {k : ℕ} (D : ParenthesizedDiagram k) : List (Slab TangleB.RibbonCat.sig) :=
  ((List.finRange D.levels.length).reverse.map
    fun (j : Fin D.levels.length) => (D.slab j D.levels[j]).toList).flatten

/-- The slabs of the anticlockwise circle: a minimum run through from left to right, then a
maximum run through from right to left. -/
theorem word_circle : word circle = [⟨[], .cup true, []⟩, ⟨[], .cap false, []⟩] := rfl

/-- The slab of a crossing carries its type and the two downward signs. -/
theorem word_kink :
    word (kink true) =
      [⟨[], .cup true, []⟩, ⟨[], .box (true, true, false), []⟩, ⟨[], .cap true, []⟩] := rfl

/-- The slabs of every diagram fit together from the empty word to itself. -/
theorem isPath_word {k : ℕ} (D : ParenthesizedDiagram k) :
    IsPath (S := TangleB.RibbonCat.sig) [] (word D) [] := by
  have h : word D = D.slabWord := by
    rw [word, slabWord, ← List.map_coe_finRange_eq_range, List.map_map, ← List.map_reverse]
    congr 2
    funext j
    simp [window]
  exact h ▸ D.isPath_slabWord

/-- A single maximum is not the list of levels of a diagram: the last cut is not empty. -/
theorem levels_ne_cap {k : ℕ} (D : ParenthesizedDiagram k) :
    D.levels ≠ [.cap x 0 (hi := by decide)] := by
  intro h
  have hb := D.brackets
  rw [h] at hb
  have := congrArg (fun l => l.map NonAssocWord.length) hb
  revert this
  decide

/-- Two levels with different brackets on their common cut are not a diagram. -/
theorem levels_ne_mismatch {k : ℕ} (D : ParenthesizedDiagram k) :
    D.levels ≠ [.cap x 0 (hi := by decide), .cap (x * x * x) 2 (hi := by decide),
      .cup (x * x * x) 1 (hi := by decide), .cup x 0 (hi := by decide)] := by
  intro h
  have hb := D.brackets
  rw [h] at hb
  simp [x, Level.Shape.above, Level.Shape.below, Level.Shape.pair, NonAssocWord.substAt, NonAssocWord.of,
    FreeMagma.length] at hb
  have h4 : (x * (x * x) * x : FreeMagma Unit) = x * x * (x * x) := WithOne.coe_inj.1 hb
  rw [show ∀ a b : FreeMagma Unit, a * b = FreeMagma.mul a b from fun _ _ => rfl] at h4
  injection h4 with h5 h6
  injection h6

/-- The product of two q-tangle diagrams: with `v` at the bottom of the upper one and at the top of
the lower one their levels make up a diagram with the outer words, and every product arises so at
every cut. -/
theorem isProduct_append (u w : NonAssocWord Bool) (a b : List Level) :
    Level.IsProduct u (a ++ b) w ↔ ∃ v, Level.IsProduct u a v ∧ Level.IsProduct v b w := by
  induction a generalizing u with
  | nil =>
    exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨v, h, h'⟩ => by
      simp [Level.IsProduct] at h; subst h; exact h'⟩
  | cons l r ih =>
    have step : ∀ s y, Level.IsProduct u (l :: s) y ↔ l.top = u ∧ Level.IsProduct l.bottom s y :=
      fun s y => by simp [Level.IsProduct]
    simp only [List.cons_append, step, ih, exists_and_left, and_assoc]

/-- A product has its two words determined by its levels, so two q-tangle diagrams have a product
only if the bottom word of the upper one is the top word of the lower one, brackets included. -/
theorem isProduct_words {u u' v v' : NonAssocWord Bool} {l : Level} {ls : List Level}
    (h : Level.IsProduct u (l :: ls) v) (h' : Level.IsProduct u' (l :: ls) v') :
    u = u' ∧ v = v' := by
  simp only [Level.IsProduct, List.map_cons, List.cons_append, List.cons.injEq] at h h'
  refine ⟨h.1.symm.trans h'.1, ?_⟩
  exact (List.append_inj' (t₁ := [v]) (t₂ := [v']) (h.2.trans h'.2.symm) rfl).2 |> fun e =>
    (List.cons.inj e).1

/-- Cutting a diagram of a link between two levels leaves two q-tangle diagrams, an upper one with
empty top word and a lower one with empty bottom word, whose words on the cut agree. -/
theorem exists_isProduct_of_split {k : ℕ} (D : ParenthesizedDiagram k) (a b : List Level)
    (h : D.slices = a ++ b) :
    ∃ v, Level.IsProduct 1 a v ∧ Level.IsProduct v b 1 :=
  (isProduct_append 1 1 a b).1 (h ▸ D.joins)

/-- A q-tangle diagram with three points on each line: the move of brackets from `a (b c)` to
`(a b) c` followed by the crossing of the first two strands. -/
theorem exists_isProduct_open (a b c p : Bool) :
    ∃ l m : Level, Level.IsProduct (.of a * (.of b * .of c)) [l, m] (.of b * .of a * .of c) :=
  ⟨⟨.move false x 0 x x x (hi := by decide), .of a * (.of b * .of c), .of a * .of b * .of c,
      rfl, rfl, by revert a b c; decide⟩,
    ⟨.crossing p (x * x) 0 (hi := by decide), .of a * .of b * .of c, .of b * .of a * .of c,
      rfl, rfl, by revert a b c p; decide⟩, rfl⟩

/-- Equal signs do not suffice for a product: a crossing of the last two of three strands bracketed
`a (b c)` does not follow a crossing of the first two, bracketed `(a b) c`. -/
theorem not_isProduct_brackets (l m : Level) (u v : NonAssocWord Bool) (a b c : Bool)
    (hl : l.bottom = .of a * .of b * .of c) (hm : m.top = .of a * (.of b * .of c)) :
    ¬ Level.IsProduct u [l, m] v := by
  intro h
  simp only [Level.IsProduct, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq] at h
  have h' : (.of a * (.of b * .of c) : NonAssocWord Bool) = .of a * .of b * .of c :=
    hm.symm.trans (h.2.1.trans hl)
  have h4 : (.of a * (.of b * .of c) : FreeMagma Bool) = .of a * .of b * .of c :=
    WithOne.coe_inj.1 h'
  rw [show ∀ a b : FreeMagma Bool, a * b = FreeMagma.mul a b from fun _ _ => rfl] at h4
  injection h4 with h5 h6
  injection h5

/-- Any two diagrams of links have a product, the first put above the second: it has the levels of
both, the components of the first and then those of the second, and their self-writhes. -/
theorem exists_product_of_links {k k' : ℕ} (D : ParenthesizedDiagram k)
    (D' : ParenthesizedDiagram k') :
    ∃ E : ParenthesizedDiagram (k + k'), E.slices = D.slices ++ D'.slices ∧
      (∀ c, E.selfWrithe (Fin.castAdd k' c) = D.selfWrithe c) ∧
      ∀ c, E.selfWrithe (Fin.natAdd k c) = D'.selfWrithe c :=
  let ⟨E, hs, hl, hr⟩ := D.exists_product D'
  ⟨E, hs, D.selfWrithe_product D' hs hl hr⟩

/-- The empty list of levels is a diagram of the empty link only. -/
theorem k_eq_zero_of_levels_nil {k : ℕ} (D : ParenthesizedDiagram k) (h : D.levels = []) :
    k = 0 := by
  refine Nat.eq_zero_of_not_pos fun hk => D.walk_ne_nil ⟨0, hk⟩ ?_
  refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
  have := D.covers.subset (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨0, hk⟩, rfl⟩, hx⟩)
  simp [h, Level.cutPoints] at this

/-- The directions on the two cuts of two circles one above the other: on each cut two opposite
ones, and none on the empty cuts. -/
theorem exists_dirs_two_circles {k : ℕ} (D : ParenthesizedDiagram k)
    (h : D.levels = [.cap x 0 (hi := by decide), .cup x 0 (hi := by decide),
      .cap x 0 (hi := by decide), .cup x 0 (hi := by decide)]) :
    ∃ a b, D.dirs = [[], [a, !a], [], [b, !b], []] := by
  have ho := D.isOrientation
  rw [h] at ho
  change Diagram.Sliced.IsOrientation [[Diagram.Elementary.max], [Diagram.Elementary.min],
    [Diagram.Elementary.max], [Diagram.Elementary.min]] D.dirs at ho
  obtain ⟨o₀, o₁, o₂, o₃, o₄, ho'⟩ : ∃ o₀ o₁ o₂ o₃ o₄, D.dirs = [o₀, o₁, o₂, o₃, o₄] := by
    rcases hd : D.dirs with _ | ⟨o₀, _ | ⟨o₁, _ | ⟨o₂, _ | ⟨o₃, _ | ⟨o₄, _ | ⟨o₅, o⟩⟩⟩⟩⟩⟩ <;>
      simp [hd, Diagram.Sliced.IsOrientation] at ho ⊢
  rw [ho'] at ho ⊢
  obtain ⟨h1, h2, h3, h4, -⟩ := ho
  rcases o₁ with _ | ⟨a, _ | ⟨a', _ | ⟨a'', l⟩⟩⟩ <;> rcases o₀ with _ | ⟨_, _⟩ <;>
    rcases o₂ with _ | ⟨_, _⟩ <;> rcases o₃ with _ | ⟨b, _ | ⟨b', _ | ⟨b'', l'⟩⟩⟩ <;>
    rcases o₄ with _ | ⟨_, _⟩ <;>
    simp [Diagram.Sliced.orientedRow] at h1 h2 h3 h4 ⊢
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp at h1 h2 h3 h4 ⊢

/-- A circle cannot be directed the same way on both sides. -/
theorem dirs_ne_constant {k : ℕ} (D : ParenthesizedDiagram k) (b : Bool)
    (h : D.levels = [.cap x 0 (hi := by decide), .cup x 0 (hi := by decide)]) :
    D.dirs ≠ [[], [b, b], []] := by
  intro hd
  have ho := D.isOrientation
  rw [h, hd] at ho
  revert ho
  cases b <;> decide

/-- One component does not make a diagram of two circles: the components exhaust the points of
the cuts, and each follows the pieces. -/
theorem levels_ne_two_circles (D : ParenthesizedDiagram 1) :
    D.levels ≠ [.cap x 0 (hi := by decide), .cup x 0 (hi := by decide),
      .cap x 0 (hi := by decide), .cup x 0 (hi := by decide)] := by
  intro h
  obtain ⟨a, b, hd⟩ := exists_dirs_two_circles D h
  obtain ⟨g, -, hg⟩ := D.walk_eq 0
  have hw : (D.walk 0).Perm [(1, 0), (1, 1), (3, 0), (3, 1)] := by
    have := D.covers
    rw [List.ofFn_succ, List.ofFn_zero] at this
    simpa [hd, h, Level.cutPoints, List.range_succ] using this
  rw [h] at hg
  change (Diagram.Sliced.orbit [[Diagram.Elementary.max], [Diagram.Elementary.min],
    [Diagram.Elementary.max], [Diagram.Elementary.min]] g).map Level.cutPoint = D.walk 0 at hg
  obtain ⟨j, top, i⟩ := g
  have hmem : ∀ p, p ∈ D.walk 0 → p ∈ [((1 : ℕ), (0 : ℕ)), (1, 1), (3, 0), (3, 1)] :=
    fun p hp => hw.subset hp
  have hall : ∀ p ∈ [((1 : ℕ), (0 : ℕ)), (1, 1), (3, 0), (3, 1)], p ∈ D.walk 0 :=
    fun p hp => hw.symm.subset hp
  rw [← hg] at hmem hall
  have hfirst : Level.cutPoint (j, top, i) ∈ [((1 : ℕ), (0 : ℕ)), (1, 1), (3, 0), (3, 1)] :=
    hmem _ (List.mem_map.2 ⟨_, by
      rw [Diagram.Sliced.orbit, show Diagram.Sliced.numEnds [[Diagram.Elementary.max],
        [Diagram.Elementary.min], [Diagram.Elementary.max], [Diagram.Elementary.min]] = 8
        from by decide, Diagram.Sliced.orbitAux]
      exact List.mem_cons_self .., rfl⟩)
  obtain ⟨hj, hi⟩ : j < 4 ∧ i < 2 := by
    cases top <;> simp [Level.cutPoint] at hfirst <;> omega
  clear hg hmem hfirst
  revert hall
  revert top
  interval_cases j <;> interval_cases i <;> decide

/-- The round circle has one component. -/
theorem k_eq_one_of_levels_circle {k : ℕ} (D : ParenthesizedDiagram k)
    (h : D.levels = [.cap x 0 (hi := by decide), .cup x 0 (hi := by decide)]) : k = 1 := by
  obtain ⟨a, b, hd⟩ : ∃ a b, D.dirs = [[], [a, b], []] := by
    have ho := D.isOrientation
    rw [h] at ho
    change Diagram.Sliced.IsOrientation [[Diagram.Elementary.max], [Diagram.Elementary.min]]
      D.dirs at ho
    rcases hd : D.dirs with _ | ⟨_ | ⟨_, _⟩, _ | ⟨_ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩,
      _ | ⟨_ | ⟨_, _⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp [hd, Diagram.Sliced.IsOrientation, Diagram.Sliced.orientedRow] at ho ⊢
  have hcut : Level.cutPoints D.dirs D.levels.length = [(1, 0), (1, 1)] := by rw [hd, h]; rfl
  have key : ∀ c, ((1 : ℕ), (0 : ℕ)) ∈ D.walk c := by
    intro c
    obtain ⟨⟨j, top, i⟩, -, hg⟩ := D.walk_eq c
    rw [h] at hg
    change (Diagram.Sliced.orbit [[Diagram.Elementary.max], [Diagram.Elementary.min]]
      (j, top, i)).map Level.cutPoint = D.walk c at hg
    have hfirst : Level.cutPoint (j, top, i) ∈ [((1 : ℕ), (0 : ℕ)), (1, 1)] := by
      rw [← hcut]
      refine D.covers.subset (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨c, rfl⟩, ?_⟩)
      rw [← hg]
      exact List.mem_map.2 ⟨_, by
        rw [Diagram.Sliced.orbit, show Diagram.Sliced.numEnds
          [[Diagram.Elementary.max], [Diagram.Elementary.min]] = 4 from by decide,
          Diagram.Sliced.orbitAux]
        exact List.mem_cons_self .., rfl⟩
    obtain ⟨hj, hi⟩ : j < 2 ∧ i < 2 := by
      cases top <;> simp [Level.cutPoint] at hfirst <;> omega
    rw [← hg]
    clear hg
    revert hfirst
    revert top
    interval_cases j <;> interval_cases i <;> decide
  have hs : ((1 : ℕ), (0 : ℕ)) ∈ Level.cutPoints D.dirs D.levels.length := by simp [hcut]
  have hu : ∀ c, c = D.componentOf ⟨_, hs⟩ := fun c =>
    ((D.componentOf_eq_iff ⟨_, hs⟩ c).2 (key c)).symm
  exact (Fintype.card_fin k).symm.trans (Fintype.card_eq_one_iff.2 ⟨_, hu⟩)

/-- The empty link has the diagram without levels. -/
theorem exists_levels_nil : ∃ D : ParenthesizedDiagram 0, D.levels = [] :=
  ⟨{ slices := []
     walk := Fin.elim0
     joins := rfl
     walk_follows := fun c => c.elim0
     exhausts := by decide
     walk_ne_nil := fun c => c.elim0
     walk_start := fun c => c.elim0 }, rfl⟩

/-! ### The round circle -/

/-- The circle of radius `1/2` about the middle of a square box of side `2`. -/
def ring : TangleB 0 1 :=
  TangleB.roundCircle 2 2 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The points of the round circle with their velocities. -/
theorem jet_ring {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ ring.jets) :
    ∃ θ : ℝ, j = ((1 + 1 / 2 * Real.cos θ, 0, 1 + 1 / 2 * Real.sin θ),
      (-(Real.pi * Real.sin θ), 0, Real.pi * Real.cos θ)) := by
  rcases hj with ⟨i, -⟩ | ⟨c, t, rfl⟩
  · exact i.elim0
  · refine ⟨2 * Real.pi * t, ?_⟩
    refine Prod.ext rfl ?_
    show deriv (TangleB.Curve.circle 1 1 (1 / 2)) t = _
    rw [TangleB.Curve.deriv_circle]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> · simp only; ring

/-- Every angle gives a point of the round circle with its velocity. -/
theorem mem_jets_ring (t : ℝ) :
    (ring.circle 0 t, deriv (ring.circle 0) t) ∈ ring.jets :=
  Or.inr ⟨0, t, rfl⟩

/-- Away from the heights of its two extrema the circle is regular. -/
theorem regular_ring {z : ℝ} (h1 : z ≠ 1 / 2) (h2 : z ≠ 3 / 2) :
    ∃ l, ring.IsLevelWord 0 ring.width z l := by
  refine ring.exists_isLevelWord_of_alone fun j hj hz => ?_
  obtain ⟨θ, rfl⟩ := jet_ring hj
  refine ⟨fun h0 => ?_, fun j' hj' hp => ?_⟩
  · simp only [mul_eq_zero, Real.pi_ne_zero, false_or] at h0
    have hsq : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rcases sq_eq_one_iff.1 hsq with h | h
    · exact h2 (by simp only at hz; rw [h] at hz; linarith)
    · exact h1 (by simp only at hz; rw [h] at hz; linarith)
  · obtain ⟨φ, rfl⟩ := jet_ring hj'
    simp only [TangleB.proj, Prod.mk.injEq] at hp ⊢
    exact ⟨hp.1, trivial, hp.2⟩

/-- The two points at the middle height. -/
theorem middle_ring :
    ring.IsLevelWord 0 ring.width 1 [true, false] := by
  refine ⟨ring.isClearLevel_zero_width 1,
    [((1 / 2, 0, 1), (0, 0, -Real.pi)), ((3 / 2, 0, 1), (0, 0, Real.pi))], fun j => ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hj
      rcases List.mem_pair.1 hj with rfl | rfl
      · refine ⟨?_, rfl, by norm_num, by show (1 / 2 : ℝ) < 2; norm_num⟩
        convert mem_jets_ring (1 / 2) using 1
        show _ = (TangleB.Curve.circle 1 1 (1 / 2) (1 / 2), deriv (TangleB.Curve.circle 1 1 (1 / 2)) _)
        rw [TangleB.Curve.deriv_circle]
        norm_num [TangleB.Curve.circle, show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]
      · refine ⟨?_, rfl, by norm_num, by show (3 / 2 : ℝ) < 2; norm_num⟩
        convert mem_jets_ring 0 using 1
        show _ = (TangleB.Curve.circle 1 1 (1 / 2) 0, deriv (TangleB.Curve.circle 1 1 (1 / 2)) _)
        rw [TangleB.Curve.deriv_circle]
        norm_num [TangleB.Curve.circle]
        ring_nf
    · rintro ⟨hj, hz, -, -⟩
      obtain ⟨θ, rfl⟩ := jet_ring hj
      have hs : Real.sin θ = 0 := by simp only at hz; linarith
      rcases Real.sin_eq_zero_iff_cos_eq.1 hs with h | h <;>
        simp [hs, h, List.mem_pair] <;> norm_num
  · simp
    norm_num
  · intro j hj
    rcases List.mem_pair.1 hj with rfl | rfl <;> simp [Real.pi_ne_zero]
  · simp [TangleB.jetSigns, Real.pi_pos, Real.pi_nonneg]

/-- The point of the round circle at a given height over `1` on the side of `cos`. -/
theorem middle_left : (1 / 2, 0, 1) ∈ Set.range (ring.circle 0) ∧
    (3 / 2, 0, 1) ∈ Set.range (ring.circle 0) := by
  refine ⟨⟨1 / 2, ?_⟩, ⟨0, ?_⟩⟩ <;>
    show TangleB.Curve.circle 1 1 (1 / 2) _ = _ <;>
    norm_num [TangleB.Curve.circle, show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]

/-- The points of the carrier of the round circle. -/
theorem carrier_ring {p : ℝ × ℝ × ℝ} (hp : p ∈ ring.carrier) :
    ∃ θ : ℝ, p = (1 + 1 / 2 * Real.cos θ, 0, 1 + 1 / 2 * Real.sin θ) := by
  rcases hp with hp | hp
  · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
    exact i.elim0
  · obtain ⟨c, t, rfl⟩ := Set.mem_iUnion.1 hp
    exact ⟨2 * Real.pi * t, rfl⟩

/-- The window around an extremum reads as one slab. -/
theorem window_ring (top : Bool) :
    ring.IsWordIn 0 ring.width (if top then 1 else 0) (if top then 2 else 1) []
      [⟨[], if top then .cap false else .cup true, []⟩] := by
  refine ⟨[if top then 3 / 2 else 1 / 2], [[⟨[], if top then .cap false else .cup true, []⟩]],
    List.pairwise_singleton _ _, fun z hz => ?_, List.Forall₂.cons ?_ List.Forall₂.nil, rfl,
    fun z hz hz' => ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩⟩
  · rw [List.mem_singleton.1 hz]
    cases top <;> norm_num
  · refine TangleB.isItemAt_nil_iff.2
      ⟨_, ⟨ring.isClearLevel_zero_width _, 1, one_pos, one_lt_two, ?_, ?_, ?_⟩, rfl⟩
    · have e1 : (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 := by ring
      have e2 : (2 : ℝ) * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi := by ring
      have hsecond : ∀ t : ℝ, iteratedDeriv 2
          (fun τ => (TangleB.Curve.circle 1 1 (1 / 2) τ).2.2) t =
            -(2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * t)) := by
        intro t
        have h1 : deriv (fun τ => (TangleB.Curve.circle 1 1 (1 / 2) τ).2.2) =
            fun τ => Real.pi * Real.cos (2 * Real.pi * τ) := by
          funext τ
          have hd := ((((hasDerivAt_id τ).const_mul (2 * Real.pi)).sin.const_mul
            (1 / 2 : ℝ)).const_add (1 : ℝ)).deriv
          simp only [id, mul_one] at hd
          exact hd.trans (by ring)
        rw [iteratedDeriv_succ', iteratedDeriv_one, h1]
        have hd := (((hasDerivAt_id t).const_mul (2 * Real.pi)).cos.const_mul Real.pi).deriv
        simp only [id, mul_one] at hd
        exact hd.trans (by ring)
      cases top
      · refine ⟨Sum.inr 0, 3 / 4, Set.mem_univ _, ?_, ?_, ?_, ?_, ?_, fun j hj hq => ?_⟩
        · show TangleB.proj (TangleB.Curve.circle 1 1 (1 / 2) (3 / 4)) = _
          norm_num [TangleB.proj, TangleB.Curve.circle, e2, Real.cos_add_pi, Real.sin_add_pi]
        · show (deriv (TangleB.Curve.circle 1 1 (1 / 2)) (3 / 4)).2.2 = 0
          rw [TangleB.Curve.deriv_circle, e2]
          simp [e2, Real.cos_add_pi]
        · show 0 < iteratedDeriv 2 (fun τ => (TangleB.Curve.circle 1 1 (1 / 2) τ).2.2) _
          rw [hsecond, e2, Real.sin_add_pi]
          simp only [Real.sin_pi_div_two]
          nlinarith [Real.pi_pos]
        · show (deriv (TangleB.Curve.circle 1 1 (1 / 2)) (3 / 4)).1 ≠ 0
          rw [TangleB.Curve.deriv_circle, e2]
          simp [e2, Real.sin_add_pi, Real.pi_ne_zero]
        · show _ ↔ 0 < (deriv (TangleB.Curve.circle 1 1 (1 / 2)) (3 / 4)).1
          rw [TangleB.Curve.deriv_circle, e2]
          simp [e2, Real.sin_add_pi, Real.pi_pos]
        · obtain ⟨θ, rfl⟩ := jet_ring hj
          simp only [TangleB.proj, Prod.mk.injEq] at hq
          show _ = TangleB.Curve.circle 1 1 (1 / 2) (3 / 4)
          norm_num [TangleB.Curve.circle, e2, Real.cos_add_pi, Real.sin_add_pi] at hq ⊢
          exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
      · refine ⟨Sum.inr 0, 1 / 4, Set.mem_univ _, ?_, ?_, ?_, ?_, ?_, fun j hj hq => ?_⟩
        · show TangleB.proj (TangleB.Curve.circle 1 1 (1 / 2) (1 / 4)) = _
          norm_num [TangleB.proj, TangleB.Curve.circle, e1]
        · show (deriv (TangleB.Curve.circle 1 1 (1 / 2)) (1 / 4)).2.2 = 0
          rw [TangleB.Curve.deriv_circle, e1]
          simp [e1]
        · show iteratedDeriv 2 (fun τ => (TangleB.Curve.circle 1 1 (1 / 2) τ).2.2) _ < 0
          rw [hsecond, e1, Real.sin_pi_div_two]
          nlinarith [Real.pi_pos]
        · show (deriv (TangleB.Curve.circle 1 1 (1 / 2)) (1 / 4)).1 ≠ 0
          rw [TangleB.Curve.deriv_circle, e1]
          simp [e1, Real.pi_ne_zero]
        · show _ ↔ 0 < (deriv (TangleB.Curve.circle 1 1 (1 / 2)) (1 / 4)).1
          rw [TangleB.Curve.deriv_circle, e1]
          simp [e1, Real.pi_nonneg]
        · obtain ⟨θ, rfl⟩ := jet_ring hj
          simp only [TangleB.proj, Prod.mk.injEq] at hq
          show _ = TangleB.Curve.circle 1 1 (1 / 2) (1 / 4)
          norm_num [TangleB.Curve.circle, e1] at hq ⊢
          exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    all_goals
      refine ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun hj => ?_⟩, List.Pairwise.nil,
        fun _ hj => absurd hj List.not_mem_nil, rfl⟩
      obtain ⟨hj, hz, hl, hr⟩ := hj
      obtain ⟨θ, rfl⟩ := jet_ring hj
      have hs : Real.sin θ = 1 ∨ Real.sin θ = -1 := by
        cases top
        · right; simp only at hz; norm_num at hz; linarith
        · left; simp only at hz; norm_num at hz; linarith
      have hc : Real.cos θ = 0 := by
        rcases hs with h | h <;> nlinarith [Real.sin_sq_add_cos_sq θ]
      simp only [hc, mul_zero, add_zero] at hl hr
      linarith
  · rw [List.mem_singleton] at hz'
    cases top
    · exact regular_ring hz' (by have := hz.2; norm_num at this; intro e; linarith)
    · exact regular_ring (by have := hz.1; norm_num at this; intro e; linarith) hz'

/-- The anticlockwise circle draws the round circle. -/
theorem draws_circle : circle.Draws ring := by
  refine ⟨fun j => 2 - j, fun j _ => by push_cast; linarith, fun p hp => ?_, fun j => ?_⟩
  · obtain ⟨θ, rfl⟩ := carrier_ring hp
    have := Real.neg_one_le_sin θ
    have := Real.sin_le_one θ
    show (2 : ℝ) - (2 : ℕ) < _ ∧ _
    constructor <;> push_cast <;> linarith
  · have hwalk : ∀ c : Fin 1, ∀ p ∈ circle.walk c, p = (1, 0) ∨ p = (1, 1) := by decide
    fin_cases j
    · refine ⟨?_, ?_, ?_⟩
      · refine ⟨ring.isClearLevel_zero_width _, [], fun q => ⟨fun h => absurd h List.not_mem_nil,
          fun h => ?_⟩, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, rfl⟩
        obtain ⟨θ, rfl⟩ := jet_ring h.1
        have hz := h.2.1
        norm_num at hz
        linarith [Real.sin_le_one θ]
      · have := window_ring true
        norm_num at this ⊢
        exact this
      · intro c i hi
        rcases hwalk c _ hi with h | h <;> simp at h
    · refine ⟨?_, ?_, ?_⟩
      · have := middle_ring
        norm_num at this ⊢
        exact this
      · have := window_ring false
        norm_num at this ⊢
        exact this
      · intro c i hi
        rw [Subsingleton.elim c 0]
        rcases hwalk c _ hi with h | h
        · obtain rfl : i = 0 := (Prod.ext_iff.1 h).2
          refine ⟨(1 / 2, 0, 1), middle_left.1, by norm_num, ?_⟩
          rw [Set.ncard_eq_zero ?_]
          · refine Set.eq_empty_of_forall_notMem fun q ⟨hq, hz, hl⟩ => ?_
            obtain ⟨θ, rfl⟩ := carrier_ring hq
            have := Real.neg_one_le_cos θ
            simp only at hl
            linarith
          · refine Set.Finite.subset (Set.finite_empty) fun q ⟨hq, hz, hl⟩ => ?_
            obtain ⟨θ, rfl⟩ := carrier_ring hq
            have := Real.neg_one_le_cos θ
            simp only at hl
            linarith
        · obtain rfl : i = 1 := (Prod.ext_iff.1 h).2
          refine ⟨(3 / 2, 0, 1), middle_left.2, by norm_num, ?_⟩
          rw [Set.ncard_eq_one]
          refine ⟨(1 / 2, 0, 1), Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun q ⟨hq, hz, hl⟩ => ?_⟩⟩
          · refine ⟨Or.inr (Set.mem_iUnion.2 ⟨0, middle_left.1⟩), by norm_num, by norm_num⟩
          · obtain ⟨θ, rfl⟩ := carrier_ring hq
            norm_num at hz hl ⊢
            rcases Real.sin_eq_zero_iff_cos_eq.1 (by linarith) with h | h
            · linarith
            · rw [h]; constructor <;> linarith

/-- The clockwise circle does not draw it: at every height the left point goes down. -/
theorem not_draws_circle' : ¬ circle'.Draws ring := by
  rintro ⟨z, -, -, h⟩
  obtain ⟨⟨-, js, hm, hp, hne, hl⟩, -, -⟩ := h ⟨1, by decide⟩
  have hs : (circle'.signs 1) = [false, true] := rfl
  rw [hs] at hl
  obtain ⟨j₀, j₁, rfl⟩ : ∃ a b, js = [a, b] := by
    have := congrArg List.length hl
    simp [TangleB.jetSigns] at this
    exact List.length_eq_two.1 this.symm
  obtain ⟨θ, h0⟩ := jet_ring ((hm j₀).1 List.mem_cons_self).1
  obtain ⟨φ, h1⟩ := jet_ring ((hm j₁).1 (List.mem_cons_of_mem _ List.mem_cons_self)).1
  have hx := (List.pairwise_cons.1 hp).1 j₁ List.mem_cons_self
  subst h0 h1
  simp [TangleB.jetSigns] at hl hx
  nlinarith [hl.1, hl.2, Real.pi_pos]

/-- The closed curves of a tangle without arcs, in space. -/
theorem exists_link {k : ℕ} (T : TangleB 0 k) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k, ∀ c t,
      L c t = !₂[(T.circleLink c t).1, (T.circleLink c t).2.1, (T.circleLink c t).2.2] := by
  let f : (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p.1, p.2.1, p.2.2]
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun a p => by ext i; fin_cases i <;> rfl }
  let F := LinearMap.toContinuousLinearMap f
  have hinj : Function.Injective F := fun p q h => by
    have h0 := congrArg (fun v => v 0) h
    have h1 := congrArg (fun v => v 1) h
    have h2 := congrArg (fun v => v 2) h
    exact Prod.ext h0 (Prod.ext h1 h2)
  refine ⟨Knot.Link.ofContDiff (fun c t => F (T.circleLink c t))
    (fun c => F.contDiff.comp (T.circleLink.contDiff c))
    (fun c t => by simp only [T.circleLink.periodic c t]) (fun c t => ?_)
    (fun c c' s t h => T.circleLink.injective (hinj h)), fun c t => rfl⟩
  rw [show (fun t => F (T.circleLink c t)) = F ∘ T.circleLink c from rfl,
    (F.hasFDerivAt.comp_hasDerivAt t
      (((T.circleLink.contDiff c).differentiable (by simp)) t).hasDerivAt).deriv]
  exact fun h => T.circleLink.deriv_ne_zero c t (hinj (h.trans (map_zero F).symm))

/-- The anticlockwise circle presents an unknot with framing `0`, and with no other framing. -/
theorem presents_circle :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      circle.Presents ⟨L, fun _ => 0⟩ ∧ ∀ n : ℤ, n ≠ 0 → ¬ circle.Presents ⟨L, fun _ => n⟩ := by
  obtain ⟨L, hL⟩ := exists_link ring
  refine ⟨L, ⟨fun c => ?_, ring, L, draws_circle, hL, Knot.Link.IsotopicB.refl L⟩,
    fun n hn h => hn ?_⟩
  · rw [Subsingleton.elim c 0]; rfl
  · exact h.1 0

/-- What is presented is a link up to isotopy: with one link the diagram presents every isotopic
one with the same framings. -/
theorem presents_of_isotopicB {k : ℕ} (D : ParenthesizedDiagram k)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (h : D.Presents L)
    (hM : L.toLink.IsotopicB M) : D.Presents ⟨M, L.framing⟩ := by
  obtain ⟨hf, T, L', hT, hL', hiso⟩ := h
  exact ⟨hf, T, L', hT, hL', hM.symm.trans hiso⟩

/-- A circle and its translate by `5` away from the viewer, which leaves every box, are presented
by one diagram. -/
theorem presents_translate :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      circle.Presents ⟨L, fun _ => 0⟩ ∧ circle.Presents ⟨L.translate !₂[0, 5, 0], fun _ => 0⟩ := by
  obtain ⟨L, h, -⟩ := presents_circle
  exact ⟨L, h, presents_of_isotopicB circle _ _ h (Knot.Link.translate_isotopic L _).symm⟩

/-- The crossings of two components, read with the plane seen from negative `y`, give twice their
linking number, in every presented link. -/
theorem mixedWrithe_of_presents {k : ℕ} (D : ParenthesizedDiagram k)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (h : D.Presents L) {c c' : Fin k}
    (hcc : c ≠ c') : D.mixedWrithe c c' = 2 * L.toLink.linkingNumber c c' :=
  h.mixedWrithe_eq_two_mul_linkingNumber hcc

/-- The Hopf link of linking number `-1` has a diagram, and there the two components cross with
sign sum `-2`, as at the two crossings of `hopf true`; its mirror image has `2`. -/
theorem exists_presents_hopfLink :
    (∃ D : ParenthesizedDiagram 2, D.Presents ⟨Knot.hopfLink, fun _ => 0⟩ ∧
        D.mixedWrithe 0 1 = -2) ∧
      (∀ D : ParenthesizedDiagram 2, D.Presents ⟨Knot.hopfLink.mirror, fun _ => 0⟩ →
        D.mixedWrithe 0 1 = 2) ∧
      (hopf true).mixedWrithe 0 1 = -2 ∧ (hopf false).mixedWrithe 0 1 = 2 := by
  refine ⟨?_, fun D hD => ?_, by decide, by decide⟩
  · obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_presents
      (⟨Knot.hopfLink, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    refine ⟨D, hD, ?_⟩
    rw [mixedWrithe_of_presents D _ hD (by decide : (0 : Fin 2) ≠ 1)]
    show 2 * Knot.hopfLink.linkingNumber 0 1 = -2
    rw [Knot.Link.linkingNumber_hopfLink (by decide)]
    norm_num
  · rw [mixedWrithe_of_presents D _ hD (by decide : (0 : Fin 2) ≠ 1)]
    show 2 * Knot.hopfLink.mirror.linkingNumber 0 1 = 2
    rw [Knot.Link.linkingNumber_mirror_hopfLink (by decide)]
    norm_num

/-- Framing is part of what is presented: a kink presents no framed link with framing `0`. -/
theorem not_presents_kink (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : L.framing 0 = 0) (b : Bool) : ¬ (kink b).Presents L := by
  intro hp
  exact (by decide : ∀ b, (kink b).selfWrithe 0 ≠ 0) b ((hp.1 0).symm.trans h)

/-- The framing is the self-writhe, with its sign: the unknot with framing `-1` has a diagram,
whose self-writhe is `-1`, and no diagram presents one link with two different framings. -/
theorem exists_presents_framing_neg_one :
    (∃ D : ParenthesizedDiagram 1,
        D.Presents ⟨Knot.unknot, fun _ => -1⟩ ∧ D.selfWrithe 0 = -1) ∧
      ∀ {k : ℕ} (D : ParenthesizedDiagram k)
        (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (n n' : Fin k → ℤ),
        D.Presents ⟨L, n⟩ → D.Presents ⟨L, n'⟩ → n = n' := by
  obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_presents
    (⟨Knot.unknot, fun _ => -1⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
  exact ⟨⟨D, hD, (hD.1 0).symm⟩, fun D L n n' h h' => funext fun c => (h.1 c).trans (h'.1 c).symm⟩

/-- The framing of a component is the writhe of that component alone: the Hopf link with the
different framings `1` and `0` has a diagram, and its components have these self-writhes. -/
theorem exists_presents_two_framings :
    ∃ D : ParenthesizedDiagram 2, D.Presents ⟨Knot.hopfLink, ![1, 0]⟩ ∧
      D.selfWrithe 0 = 1 ∧ D.selfWrithe 1 = 0 := by
  obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_presents
    (⟨Knot.hopfLink, ![1, 0]⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
  exact ⟨D, hD, (hD.1 0).symm, (hD.1 1).symm⟩

end

end Kontsevich.ParenthesizedDiagramSanity
