/-
Diagrams of oriented tangles drawn as products of simple tangles.
-/
import Canon.Lemmas.ComplementaryLemmas.OrientedTuraevMoves.Moves
import Canon.Topology.Knot.Tangle.Category

/-!
# Diagrams of oriented tangles as products of simple tangles

A crossing of strands in any directions is written with crossings of upward strands, a maximum and a
minimum.  So every diagram of an oriented tangle becomes a product of simple tangles.  Isotopic
diagrams become products that are joined by a chain of oriented Turaev moves.

## Main definitions

* `ComplementaryLemmas.OrientedTuraevMoves.Fits`: the factors of a product of simple tangles fit together.
* `ComplementaryLemmas.OrientedTuraevMoves.draw`: the simple tangles of the layers of a diagram.

## Main results

* `ComplementaryLemmas.OrientedTuraevMoves.isUpward_joined`: the chains of oriented Turaev moves between
  the products of diagrams contain the moves of upward crossings.
-/

namespace ComplementaryLemmas.OrientedTuraevMoves

open Relation Diagram.Layered TangleGenerator

attribute [local instance] decidableIsDiagram

/-- The products of simple tangles, the top factor first. -/
abbrev Word : Type := List (List (TangleGenerator × Bool))

/-- The factors of a product of simple tangles fit together, and the product has the signs `e` at
the bottom and `e'` at the top. -/
def Fits (e : List ℤˣ) : Word → List ℤˣ → Prop
  | [], e' => e = e'
  | s :: w, e' => s.flatMap topSigns = e' ∧ Fits e w (s.flatMap bottomSigns)

theorem fits_append {e e' : List ℤˣ} {w w' : Word} :
    Fits e (w ++ w') e' ↔ ∃ d, Fits e w' d ∧ Fits d w e' := by
  induction w generalizing e' with
  | nil => exact ⟨fun h => ⟨e', h, rfl⟩, fun ⟨d, h, hd⟩ => (show d = e' from hd) ▸ h⟩
  | cons s w ih =>
    refine ⟨fun h => ?_, fun ⟨d, h, h'⟩ => ⟨h'.1, ih.2 ⟨d, h, h'.2⟩⟩⟩
    obtain ⟨d, h1, h2⟩ := ih.1 h.2
    exact ⟨d, h1, h.1, h2⟩

theorem flatMap_signs_idWord (e : List ℤˣ) :
    (idWord e).flatMap topSigns = e ∧ (idWord e).flatMap bottomSigns = e := by
  induction e with
  | nil => exact ⟨rfl, rfl⟩
  | cons x e ih =>
    have hx : topSigns (id, decide (x ≠ 1)) = [x] ∧ bottomSigns (id, decide (x ≠ 1)) = [x] := by
      rcases Int.units_eq_one_or x with rfl | rfl <;> exact ⟨rfl, rfl⟩
    exact ⟨by rw [idWord, List.map_cons, List.flatMap_cons, hx.1, ← idWord, ih.1]; rfl,
      by rw [idWord, List.map_cons, List.flatMap_cons, hx.2, ← idWord, ih.2]; rfl⟩

/-- Vertical strands may be added on both sides of all factors. -/
theorem Fits.pad {e e' : List ℤˣ} {w : Word} (h : Fits e w e') (a b : List ℤˣ) :
    Fits (a ++ e ++ b) (w.map fun s => idWord a ++ s ++ idWord b) (a ++ e' ++ b) := by
  induction w generalizing e' with
  | nil => exact congrArg (a ++ · ++ b) h
  | cons s w ih =>
    have hs := ih h.2
    refine ⟨?_, ?_⟩
    · simp only [List.flatMap_append, (flatMap_signs_idWord _).1, h.1]
    · simpa only [List.flatMap_append, (flatMap_signs_idWord _).2] using hs

/-- A chain of moves may be made on some factors of a product, between vertical strands. -/
theorem joined_pad {w w' : Word} (h : EqvGen OrientedTuraevMove w w') (a b : List ℤˣ)
    (u v : Word) : EqvGen OrientedTuraevMove (u ++ w.map (fun s => idWord a ++ s ++ idWord b) ++ v)
      (u ++ w'.map (fun s => idWord a ++ s ++ idWord b) ++ v) := by
  induction h with
  | rel w w' h => exact .rel _ _ (h.pad a b u v)
  | refl w => exact .refl _
  | symm w w' _ ih => exact ih.symm
  | trans w w' w'' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A chain of moves may be made on some factors of a product. -/
theorem joined_append {w w' : Word} (h : EqvGen OrientedTuraevMove w w') (u v : Word) :
    EqvGen OrientedTuraevMove (u ++ w ++ v) (u ++ w' ++ v) := by
  simpa [idWord] using joined_pad h [] [] u v

/-- A row of vertical strands may be removed from below a simple tangle, and from above it. -/
theorem joined_row (s : List (TangleGenerator × Bool)) :
    EqvGen OrientedTuraevMove [s, idWord (s.flatMap bottomSigns)] [s] ∧
      EqvGen OrientedTuraevMove [idWord (s.flatMap topSigns), s] [s] := by
  have h : EqvGen OrientedTuraevMove [s, idWord (s.flatMap bottomSigns)] [s] := by
    simpa [idWord] using EqvGen.rel _ _ (OrientedTuraevMove.level s [])
  refine ⟨h, .trans _ _ _ (.symm _ _ ?_) h⟩
  simpa [idWord] using EqvGen.rel _ _ (OrientedTuraevMove.t0 s [])

/-- A row of vertical strands may be removed from the bottom of a product, and from its top. -/
theorem joined_ends {e e' : List ℤˣ} {w : Word} (h : Fits e w e') (hw : w ≠ []) :
    EqvGen OrientedTuraevMove (w ++ [idWord e]) w ∧
      EqvGen OrientedTuraevMove (idWord e' :: w) w := by
  constructor
  · obtain ⟨w, s, rfl⟩ := List.eq_nil_or_concat' w |>.resolve_left hw
    obtain ⟨d, hs, -⟩ := fits_append.1 h
    have hs : e = s.flatMap bottomSigns := hs.2
    simpa [hs] using joined_append (joined_row s).1 w []
  · obtain ⟨s, w, rfl⟩ := List.exists_cons_of_ne_nil hw
    rw [← h.1]
    exact joined_append (joined_row s).2 [] w

/-- A product of simple tangles passes a simple tangle on its left. -/
theorem joined_pass (s : List (TangleGenerator × Bool)) {c d : List ℤˣ} {w : Word}
    (h : Fits c w d) : EqvGen OrientedTuraevMove
      (w.map (idWord (s.flatMap topSigns) ++ ·) ++ [s ++ idWord c])
      ((s ++ idWord d) :: w.map (idWord (s.flatMap bottomSigns) ++ ·)) := by
  induction w generalizing d with
  | nil => exact (show c = d from h) ▸ .refl _
  | cons t w ih =>
    have h1 := joined_append (ih h.2) [idWord (s.flatMap topSigns) ++ t] []
    have h2 := joined_append (EqvGen.symm _ _ (.rel _ _ (OrientedTuraevMove.t0 s t))) []
      (w.map (idWord (s.flatMap bottomSigns) ++ ·))
    simp only [List.nil_append, List.append_nil, List.cons_append] at h1 h2
    rw [← h.1]
    exact h1.trans _ _ _ h2

/-- Two products of simple tangles side by side may exchange their heights. -/
theorem joined_exchange {a b c d : List ℤˣ} {w w' : Word} (h : Fits a w b) (h' : Fits c w' d) :
    EqvGen OrientedTuraevMove (w'.map (idWord b ++ ·) ++ w.map (· ++ idWord c))
      (w.map (· ++ idWord d) ++ w'.map (idWord a ++ ·)) := by
  induction w generalizing b with
  | nil => simpa [show a = b from h] using EqvGen.refl _
  | cons s w ih =>
    rw [← h.1]
    have h1 := joined_append (joined_pass s h') [] (w.map (· ++ idWord c))
    have h2 := joined_append (ih h.2) [s ++ idWord d] []
    simp only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] at h1 h2
    exact h1.trans _ _ _ h2

/-- The sign of the strand with the label `b`: upward strands have the sign `1`. -/
def sign (b : Bool) : ℤˣ :=
  if b then 1 else -1

/-- The elementary tangle of a crossing of upward strands, in which the strand from the lower left
passes over when `o` is true. -/
def crossing (o : Bool) : TangleGenerator × Bool :=
  (if o then pos else neg, false)

/-- The simple tangles that stand for one piece of a diagram.  A crossing with a downward strand is
a crossing of upward strands with maxima and minima. -/
def drawPiece : OPiece → Word
  | .inl f => f.elim
  | .inr (.inl x) => [[(max, x)]]
  | .inr (.inr (.inl x)) => [[(min, x)]]
  | .inr (.inr (.inr (true, true, o))) => [[crossing o]]
  | .inr (.inr (.inr (false, true, o))) =>
    [[(max, true), (id, false), (id, true)], [(id, true), crossing (!o), (id, true)],
      [(id, true), (id, false), (min, true)]]
  | .inr (.inr (.inr (true, false, o))) =>
    [[(id, true), (id, false), (max, false)], [(id, true), crossing (!o), (id, true)],
      [(min, false), (id, false), (id, true)]]
  | .inr (.inr (.inr (false, false, o))) =>
    [[(max, true), (id, true), (id, true)],
      [(id, true), (max, true), (id, false), (id, true), (id, true)],
      [(id, true), (id, true), crossing o, (id, true), (id, true)],
      [(id, true), (id, true), (id, false), (min, true), (id, true)],
      [(id, true), (id, true), (min, true)]]

/-- The simple tangles that stand for the layers of a diagram. -/
def draw : List OLayer → Word
  | [] => []
  | l :: M => draw M ++ (drawPiece l.2.1).map fun s =>
      idWord (l.1.map sign) ++ s ++ idWord (l.2.2.map sign)

theorem fits_drawPiece (g : OPiece) :
    Fits ((source g).map sign) (drawPiece g) ((target g).map sign) := by
  rcases g with f | x | x | ⟨_ | _, _ | _, o⟩
  · exact f.elim
  · cases x <;> simp [Fits, drawPiece, source, target, Piece.dom, Piece.cod, sign, topSigns,
      bottomSigns]
  · cases x <;> simp [Fits, drawPiece, source, target, Piece.dom, Piece.cod, sign, topSigns,
      bottomSigns]
  all_goals cases o <;> simp [Fits, drawPiece, source, target, Piece.dom, Piece.cod, sign, topSigns,
    bottomSigns, crossing]

theorem draw_append (M N : List OLayer) : draw (M ++ N) = draw N ++ draw M := by
  induction M with
  | nil => simp [draw]
  | cons l M ih => simp [draw, ih]

theorem idWord_append (a b : List ℤˣ) : idWord (a ++ b) = idWord a ++ idWord b :=
  List.map_append

theorem draw_whisker (p q : List Bool) (M : List OLayer) :
    draw (M.map (Layer.whisker p q)) =
      (draw M).map fun s => idWord (p.map sign) ++ s ++ idWord (q.map sign) := by
  induction M with
  | nil => rfl
  | cons l M ih => simp [draw, ih, Layer.whisker, idWord_append]

theorem fits_draw {u v : List Bool} {M : List OLayer} (h : IsDiagram u M v) :
    Fits (u.map sign) (draw M) (v.map sign) := by
  induction M generalizing u with
  | nil => exact congrArg (List.map sign) h
  | cons l M ih =>
    refine fits_append.2 ⟨(l.cod not PEmpty.elim).map sign, ?_, ih h.2⟩
    have := (fits_drawPiece l.2.1).pad (l.1.map sign) (l.2.2.map sign)
    rw [h.1]
    simpa only [Layer.dom, Layer.cod, List.map_append] using this

/-- Two diagrams from `u` to `v` are joined by a chain of oriented Turaev moves, when they are drawn
as products of simple tangles above a row of vertical strands. -/
def Joined (u v : List Bool) (M N : List OLayer) : Prop :=
  IsDiagram u M v ∧ IsDiagram u N v ∧ EqvGen OrientedTuraevMove
    (draw M ++ [idWord (u.map sign)]) (draw N ++ [idWord (u.map sign)])

theorem isCongruence_joined : IsCongruence Joined where
  isDiagram h := h.1
  refl h := ⟨h, h, .refl _⟩
  symm h := ⟨h.2.1, h.1, h.2.2.symm⟩
  trans h h' := ⟨h.1, h'.2.1, h.2.2.trans _ _ _ h'.2.2⟩
  inside {a b p q u v B C M N} hB hC h := by
    have hd {K : List OLayer} (hK : IsDiagram u K v) :
        IsDiagram a (B ++ K.map (Layer.whisker p q) ++ C) b :=
      isDiagram_append.2 ⟨_, isDiagram_append.2 ⟨_, hB, hK.whisker p q⟩, hC⟩
    have hB' : Fits (a.map sign) (draw B ++ [idWord (a.map sign)]) ((p ++ u ++ q).map sign) :=
      fits_append.2 ⟨a.map sign, ⟨(flatMap_signs_idWord _).1, (flatMap_signs_idWord _).2.symm⟩,
        fits_draw hB⟩
    have key (K : List OLayer) : EqvGen OrientedTuraevMove
        (draw C ++ (draw K ++ [idWord (u.map sign)]).map
          (fun s => idWord (p.map sign) ++ s ++ idWord (q.map sign)) ++
          (draw B ++ [idWord (a.map sign)]))
        (draw (B ++ K.map (Layer.whisker p q) ++ C) ++ [idWord (a.map sign)]) := by
      have := joined_append (joined_ends hB' (by simp)).2 (draw C ++ (draw K).map
        (fun s => idWord (p.map sign) ++ s ++ idWord (q.map sign))) []
      simpa [draw_append, draw_whisker, idWord_append] using this
    exact ⟨hd h.1, hd h.2.1, (key M).symm.trans _ _ _
      ((joined_pad h.2.2 (p.map sign) (q.map sign) _ _).trans _ _ _ (key N))⟩
  heights g h m := by
    refine ⟨by simp [heights, IsPath, Layer.dom, Layer.cod],
      by simp [heights, IsPath, Layer.dom, Layer.cod], ?_⟩
    have hh : Fits ((m ++ source h).map sign) ((drawPiece h).map (idWord (m.map sign) ++ ·))
        ((m ++ target h).map sign) := by
      simpa [idWord] using (fits_drawPiece h).pad (m.map sign) []
    have := joined_append (joined_exchange (fits_drawPiece g) hh) []
      [idWord ((source g ++ m ++ source h).map sign)]
    simpa [heights, draw, idWord_append, idWord, Function.comp_def] using this

/-- A diagram from `u` to `u` whose product is joined to a row of vertical strands is joined to the
diagram of straight strands. -/
theorem joined_nil {u : List Bool} {M : List OLayer} (h : IsDiagram u M u) (hM : draw M ≠ [])
    (h' : EqvGen OrientedTuraevMove (draw M) [idWord (u.map sign)]) : Holds Joined (M, []) :=
  ⟨u, u, h, rfl, (joined_ends (fits_draw h) hM).1.trans _ _ _ h'⟩

/-- The chains of oriented Turaev moves between the products of diagrams contain the moves of upward
crossings. -/
theorem isUpward_joined : IsUpward Joined where
  toIsCongruence := isCongruence_joined
  holds_zig x := by
    refine joined_nil (u := [x]) (by revert x; decide) (by simp [draw, drawPiece, Piece.cup]) ?_
    cases x
    · exact .rel _ _ (.t4' true)
    · exact .rel _ _ (.t4' false)
  holds_zag x := by
    refine joined_nil (u := [!x]) (by revert x; decide) (by simp [draw, drawPiece, Piece.cup]) ?_
    cases x
    · exact .rel _ _ (.t4 false)
    · exact .rel _ _ (.t4 true)
  holds_turnLeft z o := by
    refine ⟨[false, z], [z, false], by revert z o; decide, by revert z o; decide, ?_⟩
    rcases z with _ | _ <;> rcases o with _ | _ <;> exact .refl _
  holds_turnRight z o := by
    refine ⟨[z, false], [false, z], by revert z o; decide, by revert z o; decide, ?_⟩
    rcases z with _ | _ <;> rcases o with _ | _
    · exact joined_append (.rel _ _ .t6') [] [[(id, true), (id, true)]]
    · exact joined_append (.rel _ _ .t6) [] [[(id, true), (id, true)]]
    · exact .refl _
    · exact .refl _
  holds_kink_up o := by
    refine joined_nil (u := [true]) (by revert o; decide) (by simp [draw, drawPiece, Piece.cup]) ?_
    cases o
    · exact .rel _ _ .t1'
    · exact .rel _ _ .t1
  holds_second_up o := by
    refine joined_nil (u := [true, true]) (by revert o; decide)
      (by simp [draw, drawPiece, Piece.cross]) ?_
    cases o
    · exact .rel _ _ .t2
    · exact .rel _ _ .t2'
  holds_second_left :=
    joined_nil (u := [true, false]) (by decide) (by simp [draw, drawPiece, Piece.cross])
      (.rel _ _ .t5)
  holds_second_right :=
    joined_nil (u := [false, true]) (by decide) (by simp [draw, drawPiece, Piece.cross])
      (.rel _ _ .t5')
  holds_third_up :=
    ⟨[true, true, true], [true, true, true], by decide, by decide,
      joined_append (.rel _ _ .t3) [] [[(id, false), (id, false), (id, false)]]⟩

end ComplementaryLemmas.OrientedTuraevMoves
