/-
The oriented Turaev moves between products of simple tangles generate isotopy of tangle diagrams.
-/
import Canon.Lemmas.ComplementaryLemmas.OrientedTuraevMoves.Words

/-!
# Oriented Turaev moves and isotopy of diagrams of oriented tangles

`OrientedTuraevMove` lists the moves of Turaev between products of oriented simple tangles; all its
crossings are crossings of upward strands.  The isotopy of layered diagrams,
`Published2.LayeredTangle.IsIsotopic`, has crossings of strands in all directions.  Two products are
joined by a chain of moves exactly when their diagrams are isotopic.

## Main definitions

* `ComplementaryLemmas.OrientedTuraevMoves.diagram`: the layered diagram of a product of simple tangles.

## Main results

* `ComplementaryLemmas.OrientedTuraevMoves.eqvGen_iff_isIsotopic`: the moves generate isotopy.
-/

namespace ComplementaryLemmas.OrientedTuraevMoves

open Relation Diagram.Layered TangleGenerator Published2

attribute [local instance] decidableEqOPiece decidableIsDiagram

/-- The label of a strand with the sign `e`. -/
def label (e : ℤˣ) : Bool :=
  decide (e = 1)

theorem sign_label (e : ℤˣ) : sign (label e) = e := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rfl

theorem map_sign_label (e : List ℤˣ) : (e.map label).map sign = e := by
  simp [Function.comp_def, sign_label]

/-- The piece of an elementary tangle, if it is not a vertical strand. -/
def pieces : TangleGenerator × Bool → List OPiece
  | (.id, _) => []
  | (.pos, _) => [.cross true true true]
  | (.neg, _) => [.cross true true false]
  | (.max, x) => [.cap x]
  | (.min, x) => [.cup x]

/-- The layers of a simple tangle with the strands `p` on its left: its pieces one after the other
from the left, each of them above the pieces before it. -/
def rowLayers (p : List Bool) : List (TangleGenerator × Bool) → List OLayer
  | [] => []
  | g :: s => (pieces g).map (fun e => (p, e, (s.flatMap bottomSigns).map label)) ++
      rowLayers (p ++ (topSigns g).map label) s

/-- The layered diagram of a product of simple tangles. -/
def diagram : Word → List OLayer
  | [] => []
  | s :: w => diagram w ++ rowLayers [] s

theorem isDiagram_rowLayers (p : List Bool) (s : List (TangleGenerator × Bool)) :
    IsDiagram (p ++ (s.flatMap bottomSigns).map label) (rowLayers p s)
      (p ++ (s.flatMap topSigns).map label) := by
  induction s generalizing p with
  | nil => exact rfl
  | cons g s ih =>
    have h := ih (p ++ (topSigns g).map label)
    refine isDiagram_append.2 ⟨p ++ (topSigns g).map label ++ (s.flatMap bottomSigns).map label,
      ?_, by simpa using h⟩
    obtain ⟨_ | _ | _ | _ | _, _ | _⟩ := g <;>
      simp [pieces, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cap,
        Piece.cup, topSigns, bottomSigns, label]

theorem isDiagram_diagram {e e' : List ℤˣ} {w : Word} (h : Fits e w e') :
    IsDiagram (e.map label) (diagram w) (e'.map label) := by
  induction w generalizing e' with
  | nil => exact congrArg (List.map label) h
  | cons s w ih =>
    exact isDiagram_append.2 ⟨_, ih h.2, h.1 ▸ isDiagram_rowLayers [] s⟩

/-- An elementary tangle between vertical strands is joined to the product of its piece. -/
theorem joined_piece (p q : List Bool) (g : TangleGenerator × Bool) : EqvGen OrientedTuraevMove
    [idWord (p.map sign) ++ [g] ++ idWord (q.map sign)]
    (draw ((pieces g).map fun e => (p, e, q)) ++
      [idWord (p.map sign) ++ idWord (bottomSigns g) ++ idWord (q.map sign)]) := by
  have key (g : TangleGenerator × Bool) : EqvGen OrientedTuraevMove
      [idWord (p.map sign) ++ [g] ++ idWord (q.map sign)]
      [idWord (p.map sign) ++ [g] ++ idWord (q.map sign),
        idWord (p.map sign) ++ idWord (bottomSigns g) ++ idWord (q.map sign)] := by
    have := (joined_row (idWord (p.map sign) ++ [g] ++ idWord (q.map sign))).1.symm
    simpa [(flatMap_signs_idWord _).2, idWord_append] using this
  have hrev (g : TangleGenerator) (hg : g = pos ∨ g = neg) : EqvGen OrientedTuraevMove
      [idWord (p.map sign) ++ [(g, true)] ++ idWord (q.map sign)]
      [idWord (p.map sign) ++ [(g, false)] ++ idWord (q.map sign)] := by
    simpa using joined_pad (.rel _ _ (.rev g hg)) (p.map sign) (q.map sign) [] []
  obtain ⟨_ | _ | _ | _ | _, _ | _⟩ := g
  · exact .refl _
  · exact .refl _
  · exact key _
  · exact (hrev pos (.inl rfl)).trans _ _ _ (key (pos, false))
  · exact key _
  · exact (hrev neg (.inr rfl)).trans _ _ _ (key (neg, false))
  all_goals exact key _

/-- A simple tangle is joined to the product of its layers. -/
theorem joined_rowLayers (p : List Bool) (s : List (TangleGenerator × Bool)) :
    EqvGen OrientedTuraevMove [idWord (p.map sign) ++ s] (draw (rowLayers p s) ++
      [idWord (p.map sign) ++ idWord (s.flatMap bottomSigns)]) := by
  induction s generalizing p with
  | nil => exact .refl _
  | cons g s ih =>
    have hl := OrientedTuraevMove.level (idWord (p.map sign) ++ [g]) s
    have ht := OrientedTuraevMove.t0 (idWord (p.map sign) ++ [g]) s
    have h1 := (EqvGen.rel _ _ hl).symm.trans _ _ _ (.rel _ _ ht)
    have h2 := joined_append (ih (p ++ (topSigns g).map label)) []
      [idWord (p.map sign) ++ [g] ++ idWord (s.flatMap bottomSigns)]
    have h3 := joined_append (joined_row
      (idWord (p.map sign) ++ [g] ++ idWord (s.flatMap bottomSigns))).2
      (draw (rowLayers (p ++ (topSigns g).map label) s)) []
    have h4 := joined_append (joined_piece p ((s.flatMap bottomSigns).map label) g)
      (draw (rowLayers (p ++ (topSigns g).map label) s)) []
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, (flatMap_signs_idWord _).1,
      List.map_append, map_sign_label, idWord_append, List.nil_append, List.append_nil,
      List.append_assoc, List.singleton_append] at h1 h2 h3 h4
    rw [rowLayers, draw_append, List.flatMap_cons, idWord_append, List.append_assoc]
    exact h1.trans _ _ _ (h2.trans _ _ _ (h3.trans _ _ _ h4))

/-- A product of simple tangles is joined to the product of its diagram. -/
theorem joined_diagram {e e' : List ℤˣ} {w : Word} (h : Fits e w e') (hw : w ≠ []) :
    EqvGen OrientedTuraevMove w (draw (diagram w) ++ [idWord e]) := by
  induction w generalizing e' with
  | nil => exact (hw rfl).elim
  | cons s w ih =>
    have hs : EqvGen OrientedTuraevMove [s]
        (draw (rowLayers [] s) ++ [idWord (s.flatMap bottomSigns)]) := joined_rowLayers [] s
    rw [diagram, draw_append]
    rcases eq_or_ne w [] with rfl | hw
    · simpa [diagram, draw, show e = s.flatMap bottomSigns from h.2] using hs
    · have hd : Fits e (draw (diagram w) ++ [idWord e]) (s.flatMap bottomSigns) := by
        have := fits_draw (isDiagram_diagram h.2)
        rw [map_sign_label, map_sign_label] at this
        exact fits_append.2 ⟨e, ⟨(flatMap_signs_idWord _).1, (flatMap_signs_idWord _).2.symm⟩, this⟩
      have h1 := joined_append (ih h.2 hw) [s] []
      have h2 := joined_append hs [] (draw (diagram w) ++ [idWord e])
      have h3 := joined_append (joined_ends hd (by simp)).2 (draw (rowLayers [] s)) []
      simp only [List.nil_append, List.append_nil, List.append_assoc, List.singleton_append]
        at h1 h2 h3 ⊢
      exact h1.trans _ _ _ (h2.trans _ _ _ h3)

/-- The isotopy of layered diagrams of oriented tangles, as a relation between their sequences of
layers. -/
def Isotopic (u v : List Bool) (M N : List OLayer) : Prop :=
  ∃ (hM : IsDiagram u M v) (hN : IsDiagram u N v),
    LayeredTangle.IsIsotopic (τ := not) ⟨M, hM⟩ ⟨N, hN⟩

/-- A move may be made inside a diagram. -/
theorem turaevMove_inside {M N : List OLayer} (h : LayeredTangle.TuraevMove not M N)
    (B C : List OLayer) (p q : List Bool) : LayeredTangle.TuraevMove not
      (B ++ M.map (Layer.whisker p q) ++ C) (B ++ N.map (Layer.whisker p q) ++ C) := by
  have e (K : List OLayer) (p' q' : List Bool) :
      (K.map (Layer.whisker p' q')).map (Layer.whisker p q) =
        K.map (Layer.whisker (p ++ p') (q' ++ q)) := by
    simp [Layer.whisker]
  rcases h with ⟨B', C', K, K', p', q', h, rfl, rfl⟩ | ⟨B', C', K, K', p', q', h, rfl, rfl⟩
  · exact .inl ⟨B ++ B'.map (Layer.whisker p q), C'.map (Layer.whisker p q) ++ C, K, K', p ++ p',
      q' ++ q, h, by simp only [List.map_append, e, List.append_assoc],
      by simp only [List.map_append, e, List.append_assoc]⟩
  · exact .inr ⟨B ++ B'.map (Layer.whisker p q), C'.map (Layer.whisker p q) ++ C, K, K', p ++ p',
      q' ++ q, h, by simp only [List.map_append, e, List.append_assoc],
      by simp only [List.map_append, e, List.append_assoc]⟩

theorem isotopic_of_turaevMove {u v : List Bool} {M N : List OLayer} (hM : IsDiagram u M v)
    (hN : IsDiagram u N v) (h : LayeredTangle.TuraevMove not M N) : Isotopic u v M N :=
  ⟨hM, hN, .rel _ _ h⟩

theorem isCongruence_isotopic : IsCongruence Isotopic where
  isDiagram h := h.1
  refl h := ⟨h, h, .refl _⟩
  symm h := ⟨h.2.1, h.1, h.2.2.symm⟩
  trans h h' := ⟨h.1, h'.2.1, h.2.2.trans _ _ _ h'.2.2⟩
  inside {a b p q u v B C M N} hB hC h := by
    have hd {K : List OLayer} (hK : IsDiagram u K v) :
        IsDiagram a (B ++ K.map (Layer.whisker p q) ++ C) b :=
      isDiagram_append.2 ⟨_, isDiagram_append.2 ⟨_, hB, hK.whisker p q⟩, hC⟩
    obtain ⟨hM, hN, h⟩ := h
    refine ⟨hd hM, hd hN, ?_⟩
    have key {D D' : {K : List OLayer // IsDiagram u K v}}
        (h : LayeredTangle.IsIsotopic D D') :
        LayeredTangle.IsIsotopic (τ := not) ⟨_, hd D.2⟩ ⟨_, hd D'.2⟩ := by
      induction h with
      | rel D D' h => exact .rel _ _ (turaevMove_inside h B C p q)
      | refl D => exact .refl _
      | symm D D' _ ih => exact ih.symm
      | trans D D' D'' _ _ ih ih' => exact ih.trans _ _ _ ih'
    exact key h
  heights g h m := by
    refine isotopic_of_turaevMove (by simp [heights, IsPath, Layer.dom, Layer.cod])
      (by simp [heights, IsPath, Layer.dom, Layer.cod]) (.inl ⟨[], [], _, _, [], [],
        .inl ⟨g, h, m, rfl, rfl⟩, ?_, ?_⟩) <;> simp [heights, Layer.whisker]

theorem rowLayers_append (p : List Bool) (s t : List (TangleGenerator × Bool)) :
    rowLayers p (s ++ t) =
      (rowLayers p s).map (Layer.whisker [] ((t.flatMap bottomSigns).map label)) ++
        rowLayers (p ++ (s.flatMap topSigns).map label) t := by
  induction s generalizing p with
  | nil => simp [rowLayers]
  | cons g s ih => simp [rowLayers, ih, Layer.whisker]

theorem rowLayers_left (p p' : List Bool) (s : List (TangleGenerator × Bool)) :
    rowLayers (p ++ p') s = (rowLayers p' s).map (Layer.whisker p []) := by
  induction s generalizing p' with
  | nil => rfl
  | cons g s ih => simp [rowLayers, ih, Layer.whisker]

theorem rowLayers_idWord (p : List Bool) (e : List ℤˣ) : rowLayers p (idWord e) = [] := by
  induction e generalizing p with
  | nil => rfl
  | cons x e ih => exact ih _

/-- The diagram of a simple tangle between vertical strands. -/
theorem rowLayers_pad (a b : List ℤˣ) (s : List (TangleGenerator × Bool)) :
    rowLayers [] (idWord a ++ s ++ idWord b) =
      (rowLayers [] s).map (Layer.whisker (a.map label) (b.map label)) := by
  have := rowLayers_left (a.map label) [] s
  simp only [List.append_nil] at this
  simp [rowLayers_append, rowLayers_idWord, (flatMap_signs_idWord _).1, (flatMap_signs_idWord _).2,
    this, Layer.whisker]

theorem diagram_append (w w' : Word) : diagram (w ++ w') = diagram w' ++ diagram w := by
  induction w with
  | nil => simp [diagram]
  | cons s w ih => simp [diagram, ih]

theorem diagram_pad (a b : List ℤˣ) (w : Word) :
    diagram (w.map fun s => idWord a ++ s ++ idWord b) =
      (diagram w).map (Layer.whisker (a.map label) (b.map label)) := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [List.map_cons, diagram, ih, rowLayers_pad, List.map_append]

/-- Two simple tangles side by side at different heights are isotopic to the two at one height. -/
theorem isotopic_level (s t : List (TangleGenerator × Bool)) :
    Isotopic ((s.flatMap bottomSigns ++ t.flatMap bottomSigns).map label)
      ((s.flatMap topSigns ++ t.flatMap topSigns).map label)
      (diagram [s ++ idWord (t.flatMap topSigns), idWord (s.flatMap bottomSigns) ++ t])
      (diagram [s ++ t]) ∧
    diagram [idWord (s.flatMap topSigns) ++ t, s ++ idWord (t.flatMap bottomSigns)] =
      diagram [s ++ t] := by
  have hs := isDiagram_rowLayers [] s
  have ht := isDiagram_rowLayers [] t
  have h := (isCongruence_isotopic.exchange hs ht)
  have e := rowLayers_left ((s.flatMap topSigns).map label) [] t
  have e' := rowLayers_left ((s.flatMap bottomSigns).map label) [] t
  rw [List.append_nil] at e e'
  constructor
  · simpa [diagram, rowLayers_append, rowLayers_idWord, (flatMap_signs_idWord _).1,
      (flatMap_signs_idWord _).2, e, e'] using isCongruence_isotopic.symm h
  · simp [diagram, rowLayers_append, rowLayers_idWord, (flatMap_signs_idWord _).1,
      (flatMap_signs_idWord _).2]

/-- A product with at least one factor has one sequence of signs at the bottom and one at the
top. -/
theorem Fits.unique {a b e e' : List ℤˣ} {w : Word} (hw : w ≠ []) (h : Fits a w b)
    (h' : Fits e w e') : a = e ∧ b = e' := by
  induction w generalizing b e' with
  | nil => exact (hw rfl).elim
  | cons s w ih =>
    refine ⟨?_, h.1.symm.trans h'.1⟩
    rcases eq_or_ne w [] with rfl | hw
    · exact (show a = _ from h.2).trans (show e = _ from h'.2).symm
    · exact (ih hw h.2 h'.2).1

/-- A product fits when it fits between vertical strands. -/
theorem Fits.of_pad {a b m m' : List ℤˣ} {w : Word} (hw : w ≠ [])
    (h : Fits m (w.map fun s => idWord a ++ s ++ idWord b) m') :
    ∃ e e', m = a ++ e ++ b ∧ m' = a ++ e' ++ b ∧ Fits e w e' := by
  induction w generalizing m' with
  | nil => exact (hw rfl).elim
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [List.flatMap_append, (flatMap_signs_idWord _).1, (flatMap_signs_idWord _).2] at h1 h2
    rcases eq_or_ne w [] with rfl | hw
    · exact ⟨_, _, h2, h1.symm, rfl, rfl⟩
    · obtain ⟨e, e', h3, h4, h5⟩ := ih hw h2
      obtain rfl : s.flatMap bottomSigns = e' := by simpa using h4
      exact ⟨e, _, h3, h1.symm, rfl, h5⟩

/-- The products `w` and `w'` have the same ends, and their diagrams are isotopic. -/
def Same (w w' : Word) : Prop :=
  ∀ e e', (Fits e w e' ↔ Fits e w' e') ∧
    (Fits e w e' → Isotopic (e.map label) (e'.map label) (diagram w) (diagram w'))

theorem same_of_fits {a b : List ℤˣ} {w w' : Word} (hw : w ≠ []) (hw' : w' ≠ []) (h : Fits a w b)
    (h' : Fits a w' b) (hi : Isotopic (a.map label) (b.map label) (diagram w) (diagram w')) :
    Same w w' := by
  refine fun e e' => ⟨⟨fun k => ?_, fun k => ?_⟩, fun k => ?_⟩
  · obtain ⟨rfl, rfl⟩ := h.unique hw k
    exact h'
  · obtain ⟨rfl, rfl⟩ := h'.unique hw' k
    exact h
  · obtain ⟨rfl, rfl⟩ := h.unique hw k
    exact hi

theorem ne_nil_of_move {w w' : Word} (h : OrientedTuraevMove w w') : w ≠ [] ∧ w' ≠ [] := by
  induction h with
  | pad a b u v _ ih => simp [ih.1, ih.2]
  | _ => simp

/-- A move of regular isotopy is an isotopy. -/
theorem isotopic_of_move {u v : List Bool} {M N : List OLayer} (hM : IsDiagram u M v)
    (hN : IsDiagram u N v) (h : Move not PEmpty.elim PEmpty.elim M N) : Isotopic u v M N :=
  isotopic_of_turaevMove hM hN (.inl ⟨[], [], M, N, [], [], h, by simp [map_whisker_nil],
    by simp [map_whisker_nil]⟩)

/-- The first Reidemeister move is an isotopy. -/
theorem isotopic_kink (x o : Bool) : Isotopic [x] [x] (kink x o).1 (kink x o).2 :=
  isotopic_of_turaevMove (by revert x o; decide) rfl (.inr ⟨[], [], _, _, [], [], ⟨x, o, rfl, rfl⟩,
    by simp [kink, Layer.whisker], by simp [kink]⟩)

/-- A crossing is isotopic to other crossings that are turned. -/
theorem holds_turns (z x o : Bool) :
    Holds Isotopic (turnLeft z x o) ∧ Holds Isotopic (turnRight z x o) := by
  refine isCongruence_isotopic.turns_of_slideCap
    ⟨[!x, z, x], [z], isotopic_of_move (by revert z x o; decide) (by revert z x o; decide) ?_⟩
    ⟨[x], [x], isotopic_of_move (by revert x; decide) rfl ?_⟩
    ⟨[!x], [!x], isotopic_of_move (by revert x; decide) rfl ?_⟩
  · exact .inr (.inr (.inr (.inl ⟨z, x, o, rfl, rfl⟩)))
  · exact .inr (.inl ⟨x, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨x, rfl, rfl⟩))

/-- A crossing that is turned to the right and a crossing that is turned to the left cancel. -/
theorem isotopic_quarters :
    Isotopic [true, false] [true, false] ((turnRight true false false).2 ++
      (turnLeft true true false).2) [] ∧
    Isotopic [false, true] [false, true] ((turnLeft true true false).2 ++
      (turnRight true false false).2) [] := by
  have hr : ∀ r ∈ [(turnRight true false false).swap, (turnLeft true true false).swap,
      second true false false, second false true true], Holds Isotopic r := by
    have h2 (x y o : Bool) : Holds Isotopic (second x y o) :=
      ⟨[x, y], [x, y], isotopic_of_move (by revert x y o; decide) rfl
        (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, o, rfl, rfl⟩))))))⟩
    simp [isCongruence_isotopic.swap (holds_turns _ _ _).1,
      isCongruence_isotopic.swap (holds_turns _ _ _).2, h2]
  exact ⟨isCongruence_isotopic.run hr (cs := [(2, 0), (3, 1), (4, 0)]) (by decide) (by decide),
    isCongruence_isotopic.run hr (cs := [(3, 0), (2, 1), (5, 0)]) (by decide) (by decide)⟩

/-- A crossing of upward strands that is turned to the left twice is isotopic to the same crossing
turned to the right twice. -/
theorem isotopic_halves (o : Bool) : Isotopic [false, false] [false, false]
    [([false, false], .cup true, []), ([false, false, true], .cup true, [false]),
      ([false, false], .cross true true o, [false, false]),
      ([false], .cap true, [true, false, false]), ([], .cap true, [false, false])]
    [([], .cup false, [false, false]), ([false], .cup false, [true, false, false]),
      ([false, false], .cross true true o, [false, false]),
      ([false, false, true], .cap false, [false]), ([false, false], .cap false, [])] := by
  have hr : ∀ r ∈ [(turnLeft true true o).swap, (turnLeft false true (!o)).swap,
      (turnRight true false (!o)).swap, (turnRight false false o).swap], Holds Isotopic r := by
    simp [isCongruence_isotopic.swap (holds_turns _ _ _).1,
      isCongruence_isotopic.swap (holds_turns _ _ _).2]
  refine isCongruence_isotopic.trans (N := [([], .cross false false o, [])])
    (isCongruence_isotopic.run hr (cs := [(2, 1), (3, 0)]) ?_ ?_)
    (isCongruence_isotopic.symm (isCongruence_isotopic.run hr (cs := [(4, 1), (5, 0)]) ?_ ?_))
  all_goals
    clear hr
    revert o
    decide

/-- An oriented Turaev move keeps the ends, and it is an isotopy of diagrams. -/
theorem same_of_move {w w' : Word} (h : OrientedTuraevMove w w') : Same w w' := by
  have hs (o : Bool) : Isotopic [true, true] [true, true] (second true true o).1 [] :=
    isotopic_of_move (by revert o; decide) rfl
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨true, true, o, rfl, rfl⟩))))))
  induction h with
  | t0 s t =>
    have h := isotopic_level s t
    refine same_of_fits (by simp) (by simp) ?_ ?_ (h.2 ▸ h.1)
    · simp [Fits, flatMap_signs_idWord]
    · simp [Fits, flatMap_signs_idWord]
  | level s t =>
    refine same_of_fits (by simp) (by simp) ?_ ?_ (isotopic_level s t).1
    · simp [Fits, flatMap_signs_idWord]
    · simp [Fits]
  | rev g hg =>
    rcases hg with rfl | rfl
    · exact same_of_fits (a := [1, 1]) (b := [1, 1]) (by simp) (by simp) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (isCongruence_isotopic.refl (by decide))
    · exact same_of_fits (a := [1, 1]) (b := [1, 1]) (by simp) (by simp) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (isCongruence_isotopic.refl (by decide))
  | t1 =>
    exact same_of_fits (a := [1]) (b := [1]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
      (isotopic_kink true true)
  | t1' =>
    exact same_of_fits (a := [1]) (b := [1]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
      (isotopic_kink true false)
  | t2 =>
    exact same_of_fits (a := [1, 1]) (b := [1, 1]) (by simp) (by simp) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
      (hs false)
  | t2' =>
    exact same_of_fits (a := [1, 1]) (b := [1, 1]) (by simp) (by simp) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
      (hs true)
  | t3 =>
    refine same_of_fits (a := [1, 1, 1]) (b := [1, 1, 1]) (by simp) (by simp)
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (isotopic_of_move (by decide) (by decide)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨true, true, true, true, rfl, rfl⟩))))))))
  | t4 rev =>
    cases rev
    · exact same_of_fits (a := [1]) (b := [1]) (by simp) (by simp) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
        (isotopic_of_move (by decide) rfl (.inr (.inr (.inl ⟨false, rfl, rfl⟩))))
    · exact same_of_fits (a := [-1]) (b := [-1]) (by simp) (by simp) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
        (isotopic_of_move (by decide) rfl (.inr (.inr (.inl ⟨true, rfl, rfl⟩))))
  | t4' rev =>
    cases rev
    · exact same_of_fits (a := [1]) (b := [1]) (by simp) (by simp) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
        (isotopic_of_move (by decide) rfl (.inr (.inl ⟨true, rfl, rfl⟩)))
    · exact same_of_fits (a := [-1]) (b := [-1]) (by simp) (by simp) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
        (isotopic_of_move (by decide) rfl (.inr (.inl ⟨false, rfl, rfl⟩)))
  | t5 =>
    exact same_of_fits (a := [1, -1]) (b := [1, -1]) (by simp) (by simp)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ isotopic_quarters.1
  | t5' =>
    exact same_of_fits (a := [-1, 1]) (b := [-1, 1]) (by simp) (by simp)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ isotopic_quarters.2
  | t6 =>
    exact same_of_fits (a := [-1, -1]) (b := [-1, -1]) (by simp) (by simp)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (isotopic_halves true)
  | t6' =>
    exact same_of_fits (a := [-1, -1]) (b := [-1, -1]) (by simp) (by simp)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (isotopic_halves false)
  | @pad a b u v w w' h ih =>
    have key {w w' : Word} (hw : w ≠ []) (h : Same w w') {e e' : List ℤˣ}
        (k : Fits e (u ++ w.map (fun s => idWord a ++ s ++ idWord b) ++ v) e') :
        Fits e (u ++ w'.map (fun s => idWord a ++ s ++ idWord b) ++ v) e' ∧
          Isotopic (e.map label) (e'.map label)
            (diagram (u ++ w.map (fun s => idWord a ++ s ++ idWord b) ++ v))
            (diagram (u ++ w'.map (fun s => idWord a ++ s ++ idWord b) ++ v)) := by
      obtain ⟨m, hv, k⟩ := fits_append.1 k
      obtain ⟨m', k, hu⟩ := fits_append.1 k
      obtain ⟨c, c', rfl, rfl, hc⟩ := k.of_pad hw
      refine ⟨fits_append.2 ⟨_, hv, fits_append.2 ⟨_, (((h c c').1).1 hc).pad a b, hu⟩⟩, ?_⟩
      have := isCongruence_isotopic.inside (by simpa using isDiagram_diagram hv)
        (by simpa using isDiagram_diagram hu) ((h c c').2 hc)
      rw [diagram_append, diagram_append, diagram_pad, diagram_append, diagram_append, diagram_pad]
      simpa only [List.append_assoc] using this
    have hn := ne_nil_of_move h
    refine fun e e' => ⟨⟨fun k => (key hn.1 ih k).1, fun k => (key hn.2 ?_ k).1⟩,
      fun k => (key hn.1 ih k).2⟩
    exact fun c c' => ⟨(ih c c').1.symm,
      fun k => isCongruence_isotopic.symm ((ih c c').2 ((ih c c').1.2 k))⟩

theorem same_of_eqvGen {w w' : Word} (h : EqvGen OrientedTuraevMove w w') : Same w w' := by
  induction h with
  | rel w w' h => exact same_of_move h
  | refl w =>
    exact fun e e' => ⟨.rfl, fun h => isCongruence_isotopic.refl (isDiagram_diagram h)⟩
  | symm w w' _ ih =>
    exact fun e e' => ⟨(ih e e').1.symm,
      fun k => isCongruence_isotopic.symm ((ih e e').2 ((ih e e').1.2 k))⟩
  | trans w w' w'' _ _ ih ih' =>
    exact fun e e' => ⟨(ih e e').1.trans (ih' e e').1,
      fun k => isCongruence_isotopic.trans ((ih e e').2 k) ((ih' e e').2 ((ih e e').1.1 k))⟩

/-- Isotopic diagrams are joined by chains of oriented Turaev moves. -/
theorem joined_of_isIsotopic {u v : List Bool} {D D' : {M : List OLayer // IsDiagram u M v}}
    (h : LayeredTangle.IsIsotopic D D') : Joined u v D.1 D'.1 := by
  have hE := isUpward_joined
  induction h with
  | rel D D' h =>
    obtain ⟨D, hD⟩ := D
    obtain ⟨D', hD'⟩ := D'
    rcases h with ⟨B, C, M, N, p, q, h, rfl, rfl⟩ | ⟨B, C, M, N, p, q, h, rfl, rfl⟩
    · refine hE.context (hE.holds_of_move h) ?_ hD
      rcases h with ⟨_, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ |
        ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨_, f, -⟩
      all_goals first | exact f.elim | simp
    · refine hE.context (hE.holds_of_kinkMove h) ?_ hD
      obtain ⟨_, _, rfl, -⟩ := h
      simp
  | refl D => exact hE.refl D.2
  | symm D D' _ ih => exact hE.symm ih
  | trans D D' D'' _ _ ih ih' => exact hE.trans ih ih'

/-- **Oriented Turaev moves generate isotopy**: two products of oriented simple tangles with the
signs `e` at the bottom and `e'` at the top are joined by a chain of oriented Turaev moves exactly
when their layered diagrams are isotopic. -/
theorem eqvGen_iff_isIsotopic {w w' : Word} (h0 : w ≠ []) (h0' : w' ≠ []) {e e' : List ℤˣ}
    (h : Fits e w e') (h' : Fits e w' e') : EqvGen OrientedTuraevMove w w' ↔
      LayeredTangle.IsIsotopic (τ := not) ⟨diagram w, isDiagram_diagram h⟩
        ⟨diagram w', isDiagram_diagram h'⟩ := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨_, _, k⟩ := (same_of_eqvGen k e e').2 h
    exact k
  · have hk := (joined_of_isIsotopic k).2.2
    rw [map_sign_label] at hk
    exact (joined_diagram h h0).trans _ _ _ (hk.trans _ _ _ (joined_diagram h' h0').symm)

end ComplementaryLemmas.OrientedTuraevMoves
