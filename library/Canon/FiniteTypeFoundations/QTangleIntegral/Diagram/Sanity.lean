import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram
import Canon.FiniteTypeFoundations.QTangleIntegral.Zigzag
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Examples
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Walks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.OfLink

/-!
# Tests for q-tangle diagrams

The strand with a minimum and a maximum, the numbers of minima, and the link with parenthesised
diagrams of links; what is no diagram: a walk against the direction, a walk that goes straight
through a crossing, one component for two strands, an arc among the levels of a circle, a circle
walked from a rising point, levels whose words do not match; an arc is determined by the levels
and the end at which it enters.  Any levels whose neighbours share their words are the levels of a
diagram, and of one only up to naming the components.  Every framed tangle with bracketed
boundary words has such a decomposition.
-/

namespace FiniteTypeFoundations.QTangleDecompositionSanity

open QTangleExamples Kontsevich

/-- The strand with a minimum and a maximum runs from `(+)` to `(+)` through a maximum on its
right, a move and a minimum on its left, first down, then up, then down. -/
theorem zigzag_shape :
    QTangleDecomposition.zigzag.top = .of false ∧ QTangleDecomposition.zigzag.bottom = .of false ∧
      (QTangle.rows QTangleDecomposition.zigzag.levels) = [[.id, .max], [.id, .id, .id], [.min, .id]] ∧
      (QTangleDecomposition.zigzag.walk 0).map QTangleDecomposition.zigzag.isUp =
        [false, false, false, true, true, false, false, false] := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide

/-- Minima are counted, maxima are not. -/
theorem numMinima_examples :
    cupArc.numMinima 0 = 1 ∧ capArc.numMinima 0 = 0 ∧ circle.numMinima 0 = 1 ∧
      QTangleDecomposition.zigzag.numMinima 0 = 1 ∧ straight.numMinima 0 = 0 := by
  decide

/-- The strand with a minimum and a maximum has one minimum. -/
theorem numMinima_zigzag : QTangleDecomposition.zigzag.numMinima 0 = 1 := by decide

/-- The hump of links is a q-tangle diagram between empty words, with the same levels and walk. -/
def hump : QTangleDecomposition (Fin 1) where
  levels := ParenthesizedDiagram.hump.slices
  top := 1
  bottom := 1
  joins := ParenthesizedDiagram.hump.joins
  closed := fun _ => true
  walk := ParenthesizedDiagram.hump.walk
  walk_nodup := by decide +kernel
  covers := by unfold ExistsUnique; decide +kernel
  walk_ne_nil := ParenthesizedDiagram.hump.walk_ne_nil
  walk_arc := fun _ h => absurd h (by decide)
  walk_circle := fun x _ => by revert x; decide +kernel
  walk_start := fun x _ => by revert x; decide +kernel

/-- The directions at the points are those of the diagram of the link. -/
theorem isUp_hump :
    ∀ s ∈ QTangle.points hump.top hump.levels, hump.isUp s = ParenthesizedDiagram.hump.isUp s := by
  decide +kernel

/-- **Every parenthesised diagram of a link is a q-tangle diagram**, with the same levels, the
same components and the same directions, between empty words and with circles only. -/
theorem exists_of_parenthesized {k : ℕ} (D : ParenthesizedDiagram k) :
    ∃ E : QTangleDecomposition (Fin k), E.levels = D.slices ∧ E.top = 1 ∧ E.bottom = 1 ∧
      E.walk = D.walk ∧ (∀ c, E.closed c = true) ∧ ∀ s, E.isUp s = D.isUp s :=
  exists_qTangleDecomposition_of_parenthesized D

/-- The words of neighbouring levels agree: two maxima born on the empty word are not stacked. -/
theorem levels_ne_of_joins {X : Type} (D : QTangleDecomposition X) :
    D.levels ≠ capArc.levels ++ capArc.levels := by
  intro h
  have hj := D.joins
  rw [h] at hj
  simp only [capArc, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq] at hj
  have h2 : Level.signList (1 : NonAssocWord Bool) = [false, true] :=
    congrArg Level.signList hj.2.1
  exact absurd h2 (by decide)

/-- The brackets of neighbouring levels agree: a move of brackets is not followed by the same move,
though the signs would fit. -/
theorem levels_ne_of_brackets {X : Type} (D : QTangleDecomposition X) :
    D.levels ≠ moveUp.levels ++ moveUp.levels := by
  intro h
  have hj := D.joins
  rw [h] at hj
  simp only [moveUp, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq] at hj
  exact absurd hj.2.1 nofun

/-- One crossing of two falling strands, as a stack of levels. -/
def crossingLevels : List Level :=
  [⟨.crossing true (.of ()) 0 (hi := by decide), .of false * .of false,
    .of false * .of false, rfl, rfl, by decide⟩]

/-- The strands enter a crossing of falling strands at the top, leave it diagonally at the bottom
and end there. -/
theorem crossing_traversal :
    let w : NonAssocWord Bool := .of false * .of false
    QTangle.enters w crossingLevels (0, 0) = true ∧
      QTangle.enters w crossingLevels (1, 0) = false ∧
      QTangle.next? w crossingLevels (0, 0) = some (1, 1) ∧
      QTangle.next? w crossingLevels (0, 1) = some (1, 0) ∧
      QTangle.next? w crossingLevels (1, 0) = none := by
  decide

/-- Without a level the bottom word is the top word, brackets included. -/
theorem bottom_eq_top_of_nil {X : Type} (D : QTangleDecomposition X) (h : D.levels = []) :
    D.bottom = D.top := by
  have hj := D.joins
  rw [h] at hj
  exact (List.cons.injEq _ _ _ _ ▸ hj).1

/-- The end points on the bottom line lie on components. -/
theorem exists_mem_walk_bottom {X : Type} (D : QTangleDecomposition X) {i : ℕ}
    (hi : i < (Level.signList D.bottom).length) : ∃ x, (D.levels.length, i) ∈ D.walk x := by
  suffices h : (D.levels.length, i) ∈ QTangle.points D.top D.levels from (D.covers _ h).exists
  have hdir : (QTangle.dirs D.top D.levels).getD D.levels.length [] = Level.signList D.bottom := by
    unfold QTangle.dirs
    rw [← D.joins, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_right
      (by simp)]
    simp
  simp only [QTangle.points, Level.cutPoints, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨_, Nat.lt_succ_self _, i, by rwa [hdir], rfl⟩

/-- An arc is walked in its direction: it does not enter a crossing of falling strands from
below. -/
theorem walk_ne_backwards {X : Type} (D : QTangleDecomposition X) (x : X)
    (hl : D.levels = (crossingDown true).levels) (ht : D.top = (crossingDown true).top)
    (hx : D.closed x = false) : D.walk x ≠ [(1, 1), (0, 0)] := by
  intro h
  have he := (D.walk_arc x hx).1
  rw [h, hl, ht] at he
  revert he
  decide

/-- A strand passes diagonally through a crossing. -/
theorem walk_ne_straight {X : Type} (D : QTangleDecomposition X) (x : X)
    (hl : D.levels = (crossingDown true).levels) (ht : D.top = (crossingDown true).top)
    (hx : D.closed x = false) : D.walk x ≠ [(0, 0), (1, 0)] := by
  intro h
  have he := (D.walk_arc x hx).2
  rw [h, hl, ht] at he
  revert he
  decide

/-- Two strands are two components. -/
theorem crossing_not_one_component (D : QTangleDecomposition (Fin 1))
    (hl : D.levels = (crossingDown true).levels) (ht : D.top = (crossingDown true).top)
    (hx : D.closed 0 = false) : False := by
  have hmem : ∀ s ∈ QTangle.points D.top D.levels, s ∈ D.walk 0 := fun s hs => by
    obtain ⟨y, hy, -⟩ := D.covers s hs
    rwa [Subsingleton.elim y 0] at hy
  obtain ⟨he, hnext⟩ := D.walk_arc 0 hx
  have h00 := hmem (0, 0) (by rw [hl, ht]; decide)
  have h01 := hmem (0, 1) (by rw [hl, ht]; decide)
  -- a point of the top line cannot follow another point
  have hpred : ∀ s ∈ QTangle.points D.top D.levels,
      QTangle.next? D.top D.levels s ≠ some (0, 0) ∧
        QTangle.next? D.top D.levels s ≠ some (0, 1) := by
    rw [hl, ht]; decide
  match hw : D.walk 0 with
  | [] => exact D.walk_ne_nil 0 hw
  | a :: l =>
    rw [hw] at h00 h01 hnext
    have hsub : ∀ b ∈ l, b ≠ (0, 0) ∧ b ≠ (0, 1) := by
      intro b hb
      have hb' : some b ∈ l.map some ++ [none] :=
        List.mem_append_left _ (List.mem_map_of_mem hb)
      rw [show l.map some ++ [none] = (a :: l).map (QTangle.next? D.top D.levels) from
        hnext.symm] at hb'
      obtain ⟨s, hs, hsb⟩ := List.mem_map.1 hb'
      obtain ⟨h1, h2⟩ := hpred s ((D.walk_nodup 0).2 s (hw ▸ hs))
      exact ⟨fun e => h1 (e ▸ hsb), fun e => h2 (e ▸ hsb)⟩
    rcases List.mem_cons.1 h00 with e | e
    · rcases List.mem_cons.1 h01 with e' | e'
      · exact absurd (e.trans e'.symm) (by decide)
      · exact (hsub _ e').2 rfl
    · exact (hsub _ e).1 rfl

/-- Among the levels of the round circle every component is closed. -/
theorem circle_closed {X : Type} (D : QTangleDecomposition X) (hl : D.levels = circle.levels)
    (ht : D.top = circle.top) (x : X) : D.closed x = true := by
  by_contra hx
  rw [Bool.not_eq_true] at hx
  have he := (D.walk_arc x hx).1
  obtain ⟨a, l, hw⟩ := List.exists_cons_of_ne_nil (D.walk_ne_nil x)
  have ha := (D.walk_nodup x).2 a (by rw [hw]; exact List.mem_cons_self)
  rw [hw, List.headD_cons, hl, ht] at he
  rw [hl, ht] at ha
  have key : ∀ s ∈ QTangle.points circle.top circle.levels,
      QTangle.enters circle.top circle.levels s = false := by decide
  rw [key a ha] at he
  exact Bool.false_ne_true he

/-- The walk of a circle begins at a falling point. -/
theorem circle_walk_ne {X : Type} (D : QTangleDecomposition X) (hl : D.levels = circle.levels)
    (ht : D.top = circle.top) (x : X) (hx : D.closed x = true) :
    D.walk x ≠ [(1, 1), (1, 0)] := by
  intro h
  have hs := D.walk_start x hx
  rw [h, hl, ht] at hs
  revert hs
  decide

/-- **An arc is determined by the levels and the end at which it enters.** -/
theorem walk_eq_of_start {X Y : Type} (D : QTangleDecomposition X) (E : QTangleDecomposition Y) (x : X) (y : Y)
    (hl : D.levels = E.levels) (ht : D.top = E.top) (hx : D.closed x = false)
    (hy : E.closed y = false) (h : (D.walk x).headD (0, 0) = (E.walk y).headD (0, 0)) :
    D.walk x = E.walk y := by
  suffices key : ∀ (f : ℕ × ℕ → Option (ℕ × ℕ)) (l m : List (ℕ × ℕ)) (a : ℕ × ℕ),
      (a :: l).map f = l.map some ++ [none] → (a :: m).map f = m.map some ++ [none] → l = m by
    obtain ⟨a, l, hw⟩ := List.exists_cons_of_ne_nil (D.walk_ne_nil x)
    obtain ⟨b, m, hv⟩ := List.exists_cons_of_ne_nil (E.walk_ne_nil y)
    rw [hw, hv, List.headD_cons, List.headD_cons] at h
    have h1 := (D.walk_arc x hx).2
    have h2 := (E.walk_arc y hy).2
    rw [hw, hl, ht, List.tail_cons] at h1
    rw [hv, List.tail_cons, ← h] at h2
    rw [hw, hv, h, key _ l m a h1 h2]
  intro f l
  induction l with
  | nil =>
    intro m a h1 h2
    rcases m with _ | ⟨c, m⟩
    · rfl
    · simp_all
  | cons b l ih =>
    intro m a h1 h2
    rcases m with _ | ⟨c, m⟩
    · simp_all
    · simp only [List.map_cons, List.cons_append, List.cons.injEq] at h1 h2
      obtain rfl : b = c := Option.some.inj (h1.1.symm.trans h2.1)
      rw [ih m b (by simpa using h1.2) (by simpa using h2.2)]

/-- **The names and walks of the components add no data**: two diagrams with the same levels and
the same top word differ by a renaming of their components alone. -/
theorem levels_determine {X Y : Type} (D : QTangleDecomposition X) (E : QTangleDecomposition Y)
    (hl : D.levels = E.levels) (ht : D.top = E.top) :
    ∃ π : Y ≃ X, ∀ y, D.closed (π y) = E.closed y ∧ D.walk (π y) = E.walk y := by
  obtain ⟨π, hm, hw⟩ := D.exists_equiv_of_levels_eq E hl ht
  exact ⟨π, fun y => ⟨hm.closed y, hw y⟩⟩

/-- **The components add no condition**: every product of elementary q-tangle diagrams is a
diagram. -/
theorem exists_of_product (t b : NonAssocWord Bool) (ls : List Level)
    (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) :
    ∃ (n : ℕ) (D : QTangleDecomposition (Fin n)), D.levels = ls ∧ D.top = t ∧ D.bottom = b :=
  QTangleDecomposition.exists_of_levels t b ls h

/-- **Every parenthesized framed tangle has a decomposition**: for any brackets on the two
boundary words of a framed tangle there is a diagram between them that presents it. -/
theorem exists_decomposition {X : Type} {a c : ℕ} (e : X ≃ Fin a ⊕ Fin c)
    (S : FramedTangleB a c) (t b : NonAssocWord Bool)
    (ht : boundarySigns t = S.topWord)
    (hb : boundarySigns b = S.botWord) :
    ∃ D : QTangleDecomposition X, D.Presents e S ∧ D.top = t ∧ D.bottom = b :=
  QTangleDecomposition.exists_presents e S t b ht hb

end FiniteTypeFoundations.QTangleDecompositionSanity
