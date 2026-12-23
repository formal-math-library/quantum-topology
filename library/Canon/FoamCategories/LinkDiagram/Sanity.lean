/-
Tests for coloured link diagrams, their framed isotopy and the shifts of their crossings.
-/
import Canon.Diagram.RegularIsotopy.Sanity
import Canon.FoamCategories.LinkDiagram
import Canon.Lemmas.FoamCategories.Link.OppositeCurls
import Canon.Lemmas.FoamCategories.Link.SpatialLink
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Tests for coloured link diagrams

* Diagrams: the empty link, the circle, the curled circle, the two Hopf links; a cap needs two legs
  of one colour and opposite directions; without colours there is only the empty diagram.
* Framed isotopy is an equivalence relation; a curl changes sides; for symmetric weights of the
  colours the weighted writhe is an invariant, so a curl cannot be removed, and the curled
  circle remembers its colour and the Hopf links remember their handedness.
* Two curls with opposite crossings on one side of a strand cancel, and two circles that
  overlap are pulled apart by the second Reidemeister move.
* Each move of planar isotopy is a framed isotopy of links: a zig-zag on either side of a strand
  is straightened, a crossing goes round the bottom of a cup and two circles change heights.
  The third Reidemeister move is one as well, inside the closure of three strands.
* The colourings of a diagram by the integers modulo three are counted by an invariant of framed
  isotopy, which tells a trefoil from an unknot of the same writhe.
* Links in space: every diagram draws a framed link, a union of bands in space, and framed isotopic
  diagrams draw isotopic ones.
* Shifts: the example of uncoloured crossings of the source, the second Reidemeister move, and
  the law of a strand that slides over the two legs of a cap; with the values on strands of one
  direction these two laws determine the shift of every crossing.
* A crossing turned by a cup keeps the degrees in which its complex lives: the terms of the
  Rickard complexes whose middle labels stay in `0, …, n`, moved by the shift. The other
  directions are built in this way in the source, and this alone determines their shifts.
* Stages: the objects have constant length and constant sum of labels along a diagram.
-/

namespace FoamCat.LinkDiagramSanity

open Diagram.Layered Diagram.Layered.Piece

variable {n : ℕ}

/-! ### Diagrams -/

/-- The circle of a strand. -/
def circle (x : Strand n) : LinkDiagram n :=
  ⟨[([], cup x, []), ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]⟩

/-- The circle with a curl on one side. -/
def curled (x : Strand n) (near : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x], cup x, [x.reverse]), ([], cross x x near, [x.reverse, x.reverse]),
    ([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- The circle with the curl on the other side. -/
def curled' (x : Strand n) (near : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([], cup x.reverse, [x, x.reverse]),
    ([x.reverse], cross x x near, [x.reverse]), ([], cap x, [x, x.reverse]),
    ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- The closure of a two-strand braid with two equal crossings: a Hopf link. -/
def hopf (x y : Strand n) (near : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x], cup y, [x.reverse]),
    ([], cross x y near, [y.reverse, x.reverse]), ([], cross y x near, [y.reverse, x.reverse]),
    ([x], cap y.reverse, [x.reverse]), ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- A single cup does not draw a link. -/
theorem not_isTanglePath_cup (x : Strand n) :
    ¬ IsTanglePath [] [(([], cup x, []) : LinkLayer n)] [] := by
  simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup]

/-- Two legs of different colours are not closed by a cap. -/
theorem not_isTanglePath_cap (x y : Strand n) (h : x.colour ≠ y.colour) :
    ¬ IsTanglePath [] [(([], cup x, []) : LinkLayer n), ([], cap y, [])] [] := by
  simp only [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap,
    List.nil_append, List.append_nil, List.cons.injEq, and_true, true_and]
  rintro ⟨-, hy⟩
  exact h (by simpa using congrArg Strand.colour hy)

/-- Two legs of one direction are not closed by a cap: the legs of a cup run in opposite
directions. -/
theorem not_isTanglePath_same_direction (x : Strand n) :
    ¬ IsTanglePath [] [(([], cup x, []) : LinkLayer n), ([], cap x, [])] [] := by
  intro h
  simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap] at h
  have := congrArg Strand.forward h.1
  cases hx : x.forward <;> simp [hx] at this

/-- There are no colours for `sl₁`, so the empty diagram is the only one. -/
theorem card_linkDiagram_one : Nat.card (LinkDiagram 1) = 1 := by
  have hx (x : Strand 1) : False := absurd x.colour_lt (not_lt.2 x.colour_pos)
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨[], rfl⟩, fun D => Subtype.ext ?_⟩
  obtain ⟨_ | ⟨⟨p, f | x | x | ⟨x, y, o⟩, q⟩, ls⟩, -⟩ := D
  · rfl
  · exact f.elim
  all_goals exact (hx x).elim

/-! ### Framed isotopy -/

/-- Framed isotopy is an equivalence relation. -/
theorem equivalence_framedIsotopic : Equivalence (FramedIsotopic (n := n)) :=
  Relation.EqvGen.is_equivalence _

/-- Regular isotopy of coloured diagrams is a framed isotopy. -/
theorem framedIsotopic_of_regularIsotopic (D D' : LinkDiagram n)
    (h : RegularIsotopic (τ := Strand.reverse) (d := PEmpty.elim) (c := PEmpty.elim)
      (u := []) (v := []) D D') : FramedIsotopic D D' :=
  Relation.EqvGen.mono (fun _ _ h => Or.inl h) _ _ h

/-- A curl changes sides by a framed isotopy. -/
theorem framedIsotopic_curled (x : Strand n) (near : Bool) :
    FramedIsotopic (curled x near) (curled' x near) := by
  refine Relation.EqvGen.rel _ _ (Or.inr ⟨[([], cup x, [])], [([], cap x.reverse, [])], _, _,
    [], [x.reverse], ⟨x, near, rfl, rfl⟩, ?_, ?_⟩) <;>
    simp [curled, curled', Layer.whisker]

/-- Two circles whose strands pass each other and back, the same one staying in front. -/
def overlapping (x : Strand n) (near : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x, x.reverse], cup x, []), ([x], cross x.reverse x near, [x.reverse]),
    ([x], cross x x.reverse (!near), [x.reverse]), ([x, x.reverse], cap x.reverse, []),
    ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- Two circles beside each other. -/
def twoCircles (x : Strand n) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x, x.reverse], cup x, []), ([x, x.reverse], cap x.reverse, []),
    ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]⟩

/-- The second Reidemeister move: circles that overlap are pulled apart. -/
theorem framedIsotopic_overlapping (x : Strand n) (near : Bool) :
    FramedIsotopic (overlapping x near) (twoCircles x) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨[([], cup x, []), ([x, x.reverse], cup x, [])],
    [([x, x.reverse], cap x.reverse, []), ([], cap x.reverse, [])],
    [([], cross x.reverse x near, []), ([], cross x x.reverse (!near), [])], [], [x], [x.reverse],
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.reverse, x, near, rfl, rfl⟩))))),
    by simp [overlapping, Layer.whisker], by simp [twoCircles]⟩)

/-- A circle with a zig-zag in one of its legs, bent to either side. -/
def zigzagged (x : Strand n) (left : Bool) : LinkDiagram n :=
  ⟨if left then [([], cup x, []), ([x, x.reverse], cup x, []), ([x], cap x, [x.reverse]),
      ([], cap x.reverse, [])]
    else [([], cup x, []), ([x], cup x.reverse, [x.reverse]), ([x, x.reverse], cap x.reverse, []),
      ([], cap x.reverse, [])], by
    cases left <;>
      simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]⟩

/-- Planar isotopy straightens a zig-zag. -/
theorem framedIsotopic_zigzagged (x : Strand n) (left : Bool) :
    FramedIsotopic (zigzagged x left) (circle x) := by
  refine Relation.EqvGen.rel _ _ (Or.inl ?_)
  cases left
  · exact ⟨[([], cup x, [])], [([], cap x.reverse, [])],
      [([], cup x.reverse, [x.reverse]), ([x.reverse], cap x.reverse, [])], [], [x], [],
      Or.inr (Or.inl ⟨x.reverse, rfl, rfl⟩), by simp [zigzagged, Layer.whisker],
      by simp [circle]⟩
  · exact ⟨[([], cup x, [])], [([], cap x.reverse, [])],
      [([x.reverse], cup x, []), ([], cap x, [x.reverse])], [], [x], [],
      Or.inr (Or.inr (Or.inl ⟨x, rfl, rfl⟩)), by simp [zigzagged, Layer.whisker],
      by simp [circle]⟩

/-- A strand `z` crosses first one leg and then the other of a circle. -/
def threaded (z x : Strand n) (near near' : Bool) : LinkDiagram n :=
  ⟨[([], cup z, []), ([z], cup x, [z.reverse]), ([], cross z x near, [x.reverse, z.reverse]),
    ([x], cross z x.reverse near', [z.reverse]), ([], cap x.reverse, [z, z.reverse]),
    ([], cap z.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- The same circles after the first crossing has gone round the bottom of the cup. -/
def threaded' (z x : Strand n) (near near' : Bool) : LinkDiagram n :=
  ⟨[([], cup z, []), ([], cup x, [z, z.reverse]), ([x], cross x.reverse z (!near), [z.reverse]),
    ([x], cross z x.reverse near', [z.reverse]), ([], cap x.reverse, [z, z.reverse]),
    ([], cap z.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- Planar isotopy takes a crossing round a turning point, the same strand staying over. -/
theorem framedIsotopic_threaded (z x : Strand n) (near near' : Bool) :
    FramedIsotopic (threaded z x near near') (threaded' z x near near') :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨[([], cup z, [])],
    [([x], cross z x.reverse near', [z.reverse]), ([], cap x.reverse, [z, z.reverse]),
      ([], cap z.reverse, [])],
    [([z], cup x, []), ([], cross z x near, [x.reverse])],
    [([], cup x, [z]), ([x], cross x.reverse z (!near), [])], [], [z.reverse],
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, x, near, rfl, rfl⟩)))),
    by simp [threaded, Layer.whisker], by simp [threaded', Layer.whisker]⟩)

/-- Two circles at the same height. -/
def sideBySide (x : Strand n) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x, x.reverse], cup x, []), ([], cap x.reverse, [x, x.reverse]),
    ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]⟩

/-- Two circles of which one ends before the other begins. -/
def successive (x : Strand n) : LinkDiagram n :=
  ⟨[([], cup x, []), ([], cap x.reverse, []), ([], cup x, []), ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]⟩

/-- Planar isotopy changes the heights of pieces that lie side by side. -/
theorem framedIsotopic_successive (x : Strand n) :
    FramedIsotopic (successive x) (sideBySide x) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨[([], cup x, [])], [([], cap x.reverse, [])],
    [([], cap x.reverse, []), ([], cup x, [])],
    [([x, x.reverse], cup x, []), ([], cap x.reverse, [x, x.reverse])], [], [],
    Or.inl ⟨cap x.reverse, cup x, [], by simp [Piece.dom, Piece.cod, cup, cap],
      by simp [Piece.dom, Piece.cod, cup, cap]⟩,
    by simp [successive, Layer.whisker], by simp [sideBySide, Layer.whisker]⟩)

/-- The closure of three strands that cross each other once, the leftmost staying over when
`near` holds. -/
def triangle (x y : Strand n) (near : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x], cup y, [x.reverse]), ([x, y], cup x, [y.reverse, x.reverse]),
    ([], cross x y near, [x, x.reverse, y.reverse, x.reverse]),
    ([y], cross x x near, [x.reverse, y.reverse, x.reverse]),
    ([], cross y x near, [x, x.reverse, y.reverse, x.reverse]),
    ([x, y], cap x.reverse, [y.reverse, x.reverse]), ([x], cap y.reverse, [x.reverse]),
    ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- The same closure with the middle crossing moved across the third strand. -/
def triangle' (x y : Strand n) (near : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x], cup y, [x.reverse]), ([x, y], cup x, [y.reverse, x.reverse]),
    ([x], cross y x near, [x.reverse, y.reverse, x.reverse]),
    ([], cross x x near, [y, x.reverse, y.reverse, x.reverse]),
    ([x], cross x y near, [x.reverse, y.reverse, x.reverse]),
    ([x, y], cap x.reverse, [y.reverse, x.reverse]), ([x], cap y.reverse, [x.reverse]),
    ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- The third Reidemeister move. -/
theorem framedIsotopic_triangle (x y : Strand n) (near : Bool) :
    FramedIsotopic (triangle x y near) (triangle' x y near) :=
  Relation.EqvGen.rel _ _ (Or.inl
    ⟨[([], cup x, []), ([x], cup y, [x.reverse]), ([x, y], cup x, [y.reverse, x.reverse])],
    [([x, y], cap x.reverse, [y.reverse, x.reverse]), ([x], cap y.reverse, [x.reverse]),
      ([], cap x.reverse, [])],
    [([], cross x y near, [x]), ([y], cross x x near, []), ([], cross y x near, [x])],
    [([x], cross y x near, []), ([], cross x x near, [y]), ([x], cross x y near, [])],
    [], [x.reverse, y.reverse, x.reverse],
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, x, near, rfl, rfl⟩)))))),
    by simp [triangle, Layer.whisker], by simp [triangle', Layer.whisker]⟩)

/-- The circle with two curls of opposite crossings on the same side of the strand. -/
def doublyCurled (x : Strand n) (near : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([], cup x.reverse, [x, x.reverse]),
    ([x.reverse], cross x x near, [x.reverse]), ([], cap x, [x, x.reverse]),
    ([], cup x.reverse, [x, x.reverse]), ([x.reverse], cross x x (!near), [x.reverse]),
    ([], cap x, [x, x.reverse]), ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- **Curls of opposite sign cancel**: two curls with opposite crossings on the same side of a
strand are removed by the framed first move and the Whitney trick. -/
theorem framedIsotopic_doublyCurled (x : Strand n) (near : Bool) :
    FramedIsotopic (doublyCurled x near) (circle x) := by
  refine Relation.EqvGen.trans _
    (⟨[([], cup x, []), ([], cup x.reverse, [x, x.reverse]),
      ([x.reverse], cross x x near, [x.reverse]), ([], cap x, [x, x.reverse]),
      ([x], cup x, [x.reverse]), ([], cross x x (!near), [x.reverse, x.reverse]),
      ([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])], by
      simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩ :
      LinkDiagram n) _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ?_)))
    (framedIsotopic_oppositeCurls x near _ _ rfl rfl)
  exact ⟨[([], cup x, []), ([], cup x.reverse, [x, x.reverse]),
      ([x.reverse], cross x x near, [x.reverse]), ([], cap x, [x, x.reverse])],
    [([], cap x.reverse, [])], _, _, [], [x.reverse], ⟨x, !near, rfl, rfl⟩,
    by simp [Layer.whisker], by simp [Layer.whisker, doublyCurled]⟩

/-- The sum over the crossings of their signs, weighted by `w` at the two colours. -/
def weightedWrithe (w : ℕ → ℕ → ℤ) (ls : List (LinkLayer n)) : ℤ :=
  (ls.map fun l => match l.2.1 with
    | .inr (.inr (.inr (x, y, near))) => strandCrossingSign x y near * w x.colour y.colour
    | _ => 0).sum

theorem weightedWrithe_append (w : ℕ → ℕ → ℤ) (ls ls' : List (LinkLayer n)) :
    weightedWrithe w (ls ++ ls') = weightedWrithe w ls + weightedWrithe w ls' := by
  simp [weightedWrithe]

theorem weightedWrithe_whisker (w : ℕ → ℕ → ℤ) (p q : List (Strand n))
    (ls : List (LinkLayer n)) :
    weightedWrithe w (ls.map (Layer.whisker p q)) = weightedWrithe w ls := by
  simp [weightedWrithe, Layer.whisker, Function.comp_def]

theorem crossingSign_back (x y : Strand n) (near : Bool) :
    strandCrossingSign y x (!near) = -strandCrossingSign x y near := by
  cases near <;> cases hx : x.forward <;> cases hy : y.forward <;> simp [strandCrossingSign, hx, hy]

theorem crossingSign_turn (z x : Strand n) (near : Bool) :
    strandCrossingSign x.reverse z (!near) = strandCrossingSign z x near := by
  cases near <;> cases hx : x.forward <;> cases hz : z.forward <;> simp [strandCrossingSign, hx, hz]

theorem weightedWrithe_eq_of_step (w : ℕ → ℕ → ℤ) (hw : ∀ a b, w a b = w b a)
    {ls ls' : List (LinkLayer n)} (h : FramedStep ls ls') :
    weightedWrithe w ls = weightedWrithe w ls' := by
  rcases h with ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ | ⟨B, C, M, M', p, q, hm, rfl, rfl⟩
  · simp only [weightedWrithe_append, weightedWrithe_whisker, add_left_inj, add_right_inj]
    rcases hm with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
      ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, rfl, rfl⟩
    · simp [weightedWrithe, add_comm]
    · simp [weightedWrithe, cup, cap]
    · simp [weightedWrithe, cup, cap]
    · simp [weightedWrithe, cap, cross, crossingSign_turn, hw z.colour]
    · simp [weightedWrithe, cup, cross, crossingSign_turn, hw z.colour]
    · simp [weightedWrithe, cross, crossingSign_back, hw y.colour]
    · simp only [weightedWrithe, cross, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
    · exact f.elim
  · obtain ⟨x, o, rfl, rfl⟩ := hm
    simp [weightedWrithe, cup, cap, cross, Layer.whisker]

/-- **The weighted writhe is an invariant of framed isotopy.** -/
theorem weightedWrithe_eq_of_framedIsotopic (w : ℕ → ℕ → ℤ) (hw : ∀ a b, w a b = w b a)
    {D D' : LinkDiagram n} (h : FramedIsotopic D D') :
    weightedWrithe w D.1 = weightedWrithe w D'.1 :=
  congrArg (Quot.lift (fun D : LinkDiagram n => weightedWrithe w D.1)
    fun _ _ h => weightedWrithe_eq_of_step w hw h) (Quot.eqvGen_sound h)

/-- A curl is not removed by a framed isotopy. -/
theorem not_framedIsotopic_curled_circle (x : Strand n) (near : Bool) :
    ¬ FramedIsotopic (curled x near) (circle x) := fun h => by
  have := weightedWrithe_eq_of_framedIsotopic (fun _ _ => 1) (fun _ _ => rfl) h
  revert this
  cases near <;> cases hx : x.forward <;>
    simp [weightedWrithe, curled, circle, cup, cap, cross, strandCrossingSign, hx]

/-- The two curls with opposite crossings are not framed isotopic, on the same or on different
sides. -/
theorem not_framedIsotopic_curled_curled' (x : Strand n) (near : Bool) :
    ¬ FramedIsotopic (curled x near) (curled' x (!near)) := fun h => by
  have := weightedWrithe_eq_of_framedIsotopic (fun _ _ => 1) (fun _ _ => rfl) h
  revert this
  cases near <;> cases hx : x.forward <;>
    simp [weightedWrithe, curled, curled', cup, cap, cross, strandCrossingSign, hx]

/-- The curls of opposite crossings on the two sides of a circle, written out, are not framed
isotopic. -/
theorem not_framedIsotopic_opposite_curls (x : Strand n) (near : Bool)
    (h : IsTanglePath [] [(([], cup x, []) : LinkLayer n), ([x], cup x, [x.reverse]),
      ([], cross x x near, [x.reverse, x.reverse]), ([x], cap x.reverse, [x.reverse]),
      ([], cap x.reverse, [])] [])
    (h' : IsTanglePath [] [(([], cup x, []) : LinkLayer n), ([], cup x.reverse, [x, x.reverse]),
      ([x.reverse], cross x x (!near), [x.reverse]), ([], cap x, [x, x.reverse]),
      ([], cap x.reverse, [])] []) :
    ¬ FramedIsotopic ⟨_, h⟩ ⟨_, h'⟩ :=
  not_framedIsotopic_curled_curled' x near

/-- Framed isotopy keeps colours: curled circles of different colours are not isotopic. -/
theorem not_framedIsotopic_colour (x y : Strand n) (h : x.colour ≠ y.colour) (near : Bool) :
    ¬ FramedIsotopic (curled x near) (curled y near) := fun e => by
  have := weightedWrithe_eq_of_framedIsotopic (fun a b => (a : ℤ) + b) (fun _ _ => add_comm _ _) e
  simp [weightedWrithe, curled, cup, cap, cross, strandCrossingSign] at this
  cases near <;> simp at this <;> omega

/-- The positive and the negative Hopf link are not framed isotopic. -/
theorem not_framedIsotopic_hopf (x y : Strand n) :
    ¬ FramedIsotopic (hopf x y true) (hopf x y false) := fun h => by
  have := weightedWrithe_eq_of_framedIsotopic (fun _ _ => 1) (fun _ _ => rfl) h
  revert this
  cases hx : x.forward <;> cases hy : y.forward <;>
    simp [weightedWrithe, hopf, cup, cap, cross, strandCrossingSign, hx, hy]

/-! ### Labels and shifts -/

/-- The labels of the two legs of a cup add up to `n`, and every label is a colour. -/
theorem label_add_label_reverse (x : Strand n) :
    x.label + x.reverse.label = n ∧ 0 < x.label ∧ x.label < n := by
  have := x.colour_pos
  have := x.colour_lt
  cases h : x.forward <;> simp [Strand.label, h] <;> omega

/-- The source's example: at the positive and the negative crossing of two forward strands of
colour `1` the shifts are `1` and `-1`; the first of the two strands is behind at the positive
one. -/
theorem crossingShift_uncoloured (x y : Strand n) (hx : x.colour = 1) (hy : y.colour = 1)
    (fx : x.forward = true) (fy : y.forward = true) :
    crossingShift x y false = 1 ∧ crossingShift x y true = -1 ∧
      strandCrossingSign x y false = 1 ∧ strandCrossingSign x y true = -1 := by
  simp [crossingShift, strandCrossingSign, hx, hy, fx, fy]

/-- The source's two pictures: of two forward strands the upper one on the right is behind at
the positive crossing and in front at the negative one; so it is for two backward strands. -/
theorem strandCrossingSign_same (x y : Strand n) (h : x.forward = y.forward) :
    strandCrossingSign x y false = 1 ∧ strandCrossingSign x y true = -1 := by
  cases hy : y.forward <;> simp [strandCrossingSign, h, hy]

/-- At opposite directions the upper strand on the right is in front at the positive crossing. -/
theorem strandCrossingSign_opposite (x y : Strand n) (h : x.forward = !y.forward) :
    strandCrossingSign x y true = 1 ∧ strandCrossingSign x y false = -1 := by
  cases hy : y.forward <;> simp [strandCrossingSign, h, hy]

/-- The sign is a sign: changing which strand is in front, or reversing one of the strands,
changes it, and reversing both keeps it. -/
theorem strandCrossingSign_laws (x y : Strand n) (near : Bool) :
    (strandCrossingSign x y near = 1 ∨ strandCrossingSign x y near = -1) ∧
      strandCrossingSign x y (!near) = -strandCrossingSign x y near ∧
      strandCrossingSign x.reverse y near = -strandCrossingSign x y near ∧
      strandCrossingSign x y.reverse near = -strandCrossingSign x y near ∧
      strandCrossingSign x.reverse y.reverse near = strandCrossingSign x y near := by
  cases near <;> cases hx : x.forward <;> cases hy : y.forward <;>
    simp [strandCrossingSign, hx, hy]

/-- Colours `1` and `2` of one direction for `sl_3`: the shifts are `1` where the first strand
is behind and `-1` where it is in front, the smaller colour up to sign. -/
theorem crossingShift_same_values :
    crossingShift (⟨1, one_pos, by norm_num, true⟩ : Strand 3) ⟨2, two_pos, by norm_num, true⟩
        false = 1 ∧
      crossingShift (⟨2, two_pos, by norm_num, true⟩ : Strand 3) ⟨1, one_pos, by norm_num, true⟩
        true = -1 ∧
      crossingShift (⟨2, two_pos, by norm_num, false⟩ : Strand 3) ⟨2, two_pos, by norm_num, false⟩
        false = 2 := by
  decide +kernel

/-- The label of a strand directed out of its right end is its colour `a`, of one directed into
it `n - a`. -/
theorem label_forward_backward (x : Strand n) :
    (x.forward = true → x.label = x.colour) ∧ (x.forward = false → x.label + x.colour = n) := by
  have := x.colour_lt
  cases h : x.forward <;> simp [Strand.label, h]
  omega

/-- The second Reidemeister move for strands of one direction: a strand that crosses another and
comes back, staying in front or staying behind, is pulled off it. -/
theorem framedIsotopic_parallel (x : Strand n) (near : Bool) :
    FramedIsotopic
      (⟨[([], cup x, []), ([x], cup x, [x.reverse]), ([], cross x x near, [x.reverse, x.reverse]),
        ([], cross x x (!near), [x.reverse, x.reverse]), ([x], cap x.reverse, [x.reverse]),
        ([], cap x.reverse, [])], by
        simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩ :
        LinkDiagram n)
      ⟨[([], cup x, []), ([x], cup x, [x.reverse]), ([x], cap x.reverse, [x.reverse]),
        ([], cap x.reverse, [])], by
        simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]⟩ :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨[([], cup x, []), ([x], cup x, [x.reverse])],
    [([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])],
    [([], cross x x near, []), ([], cross x x (!near), [])], [], [], [x.reverse, x.reverse],
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x, near, rfl, rfl⟩))))),
    by simp [Layer.whisker], by simp⟩)

/-- A crossing and the crossing back have opposite shifts. -/
theorem crossingShift_back (x y : Strand n) (near : Bool) :
    crossingShift y x (!near) = -crossingShift x y near := by
  simp only [crossingShift, crossingSign_back, min_comm y.colour, add_comm y.colour,
    eq_comm (a := y.forward)]
  ring

/-- **The fork relation.**  A strand that crosses both legs of a cap behind them has, in total,
the shift of the two Rickard complexes of the labels, less the shift of the crossing of its label
with the label `n`. -/
theorem crossingShift_fork (x y : Strand n) :
    crossingShift x y false + crossingShift x y.reverse false + x.label =
      (min x.label y.label : ℕ) + (min x.label y.reverse.label : ℕ) := by
  have := x.colour_pos
  have := x.colour_lt
  have := y.colour_pos
  have := y.colour_lt
  cases hx : x.forward <;> cases hy : y.forward <;>
    simp [crossingShift, strandCrossingSign, Strand.label, hx, hy] <;> omega

/-- **The choice is forced.**  A shift with the source's values on strands of one direction, with
opposite values on a crossing and the crossing back and with the fork relation is `crossingShift`
on all crossings. -/
theorem crossingShift_unique (t : Strand n → Strand n → Bool → ℤ)
    (hsame : ∀ x y near, x.forward = y.forward → t x y near = crossingShift x y near)
    (hback : ∀ x y near, t y x (!near) = -t x y near)
    (hfork : ∀ x y, t x y false + t x y.reverse false + x.label =
      (min x.label y.label : ℕ) + (min x.label y.reverse.label : ℕ))
    (x y : Strand n) (near : Bool) : t x y near = crossingShift x y near := by
  have behind : ∀ x y, t x y false = crossingShift x y false := fun x y => by
    by_cases h : x.forward = y.forward
    · exact hsame x y false h
    have h' : x.forward = y.reverse.forward := by
      rw [Strand.reverse_forward, Bool.eq_not]
      exact h
    have := hfork x y
    have := crossingShift_fork x y
    have := hsame x y.reverse false h'
    omega
  cases near
  · exact behind x y
  · rw [← neg_inj, ← hback x y true, ← crossingShift_back x y true]
    exact behind y x

/-- Two strands of opposite directions have no shift when their colours add up to at most `n`. -/
theorem crossingShift_opposite (x y : Strand n) (near : Bool) (h : x.forward = !y.forward)
    (hn : x.colour + y.colour ≤ n) : crossingShift x y near = 0 := by
  cases hy : y.forward <;> simp [crossingShift, h, hy] <;> omega

/-! ### Degrees of crossings -/

/-- The middle labels of the term of degree `s` of the Rickard complex at the labels `a`, `b`:
the first divided power, of exponent `s`, moves `s` units towards the larger label. -/
def middleLabels (a b s : ℕ) : ℤ × ℤ :=
  if b ≤ a then (a + s, b - s) else (a - s, b + s)

/-- The degrees of the terms of the Rickard complex at the labels `a`, `b` that survive in
`sl_n` foams: those with both middle labels between `0` and `n`. -/
def rickardSupport (n a b : ℕ) : Set ℕ :=
  {s | 0 ≤ (middleLabels a b s).1 ∧ (middleLabels a b s).1 ≤ n ∧
    0 ≤ (middleLabels a b s).2 ∧ (middleLabels a b s).2 ≤ n}

theorem mem_rickardSupport {a b s : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    s ∈ rickardSupport n a b ↔ s ≤ min (min a b) (n - max a b) := by
  by_cases h : b ≤ a <;> simp [rickardSupport, middleLabels, h] <;> omega

/-- The homological degrees in which the complex of the crossing `cross x y near` lives, for a
shift `t` of crossings: it is the Rickard complex at the labels of the strands, or its inverse,
which lives in the negative degrees, when `x` is in front, moved by `[t x y near]`. -/
def crossingDegrees (t : Strand n → Strand n → Bool → ℤ) (x y : Strand n) (near : Bool) : Set ℤ :=
  {p | ∃ s ∈ rickardSupport n x.label y.label, p + t x y near = if near then -(s : ℤ) else s}

/-- The source's displayed complexes: the positive crossing of two forward strands of colour `1`
lives in the degrees `-1`, `0` and the negative one in `0`, `1`. -/
theorem crossingDegrees_uncoloured (hn : 2 ≤ n) (x y : Strand n) (hx : x.colour = 1)
    (hy : y.colour = 1) (fx : x.forward = true) (fy : y.forward = true) (p : ℤ) :
    (p ∈ crossingDegrees crossingShift x y false ↔ p = -1 ∨ p = 0) ∧
      (p ∈ crossingDegrees crossingShift x y true ↔ p = 0 ∨ p = 1) := by
  have hs : ∀ s, s ∈ rickardSupport n x.label y.label ↔ s ≤ 1 := fun s => by
    rw [mem_rickardSupport (by simp [Strand.label, fx, hx]; omega)
      (by simp [Strand.label, fy, hy]; omega)]
    simp [Strand.label, fx, fy, hx, hy]
    omega
  obtain ⟨h₀, h₁, -, -⟩ := crossingShift_uncoloured x y hx hy fx fy
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨s, hs', e⟩
    have := (hs s).1 hs'
    simp [h₀] at e
    omega
  · rintro (rfl | rfl)
    exacts [⟨0, (hs 0).2 (by omega), by simp [h₀]⟩, ⟨1, (hs 1).2 (by omega), by simp [h₀]⟩]
  · rintro ⟨s, hs', e⟩
    have := (hs s).1 hs'
    simp [h₁] at e
    omega
  · rintro (rfl | rfl)
    exacts [⟨1, (hs 1).2 (by omega), by simp [h₁]⟩, ⟨0, (hs 0).2 (by omega), by simp [h₁]⟩]

/-- The number of non-zero terms does not change when a crossing is turned. -/
theorem rickardSupport_turn (z x : Strand n) :
    rickardSupport n x.reverse.label z.label = rickardSupport n z.label x.label := by
  obtain ⟨hx, hx₀, hxn⟩ := label_add_label_reverse x
  obtain ⟨-, hz₀, hzn⟩ := label_add_label_reverse z
  ext s
  rw [mem_rickardSupport (by omega) (by omega), mem_rickardSupport (by omega) (by omega)]
  omega

/-- The shift at a turned crossing is the old one less or plus the length of the complex. -/
theorem crossingShift_turn (z x : Strand n) (near : Bool) :
    crossingShift x.reverse z (!near) = crossingShift z x near +
      (if near then 1 else -1) * (min (min z.label x.label) (n - max z.label x.label) : ℕ) := by
  have := x.colour_pos
  have := x.colour_lt
  have := z.colour_pos
  have := z.colour_lt
  cases near <;> cases hx : x.forward <;> cases hz : z.forward <;>
    simp [crossingShift, strandCrossingSign, Strand.label, hx, hz] <;> omega

/-- **A turned crossing has the same degrees.**  The crossing of `z` and `x` and the crossing of
the reverse of `x` and `z` that a cup turns it into live in the same homological degrees. -/
theorem crossingDegrees_turn (z x : Strand n) (near : Bool) :
    crossingDegrees crossingShift x.reverse z (!near) =
      crossingDegrees crossingShift z x near := by
  obtain ⟨hx, hx₀, hxn⟩ := label_add_label_reverse x
  obtain ⟨-, hz₀, hzn⟩ := label_add_label_reverse z
  have hm := fun s => mem_rickardSupport (s := s) (Nat.le_of_lt hzn) (Nat.le_of_lt hxn)
  ext p
  simp only [crossingDegrees, Set.mem_setOf_eq, rickardSupport_turn, crossingShift_turn]
  constructor <;> rintro ⟨s, hs, e⟩ <;> rw [hm] at hs <;>
    refine ⟨min (min z.label x.label) (n - max z.label x.label) - s,
      (hm _).2 (Nat.sub_le _ _), ?_⟩ <;>
    cases near <;> simp at e ⊢ <;> omega

/-- **The source's construction determines the shift.**  A shift with the source's values on
strands of one direction under which turned crossings keep their degrees is `crossingShift`. -/
theorem crossingShift_unique_turn (t : Strand n → Strand n → Bool → ℤ)
    (hsame : ∀ x y near, x.forward = y.forward → t x y near = crossingShift x y near)
    (hturn : ∀ z x near, crossingDegrees t x.reverse z (!near) = crossingDegrees t z x near)
    (x y : Strand n) (near : Bool) : t x y near = crossingShift x y near := by
  by_cases h : x.forward = y.forward
  · exact hsame x y near h
  obtain ⟨x, rfl⟩ : ∃ z : Strand n, x = z.reverse := ⟨x.reverse, x.reverse_reverse.symm⟩
  obtain ⟨near, rfl⟩ : ∃ o, near = !o := ⟨!near, (Bool.not_not near).symm⟩
  have hxy : y.forward = x.forward := by
    cases hy : y.forward <;> cases hx : x.forward <;> simp [hx, hy] at h ⊢
  obtain ⟨-, hx₀, hxn⟩ := label_add_label_reverse x
  obtain ⟨-, hy₀, hyn⟩ := label_add_label_reverse y
  have hm := fun s => mem_rickardSupport (s := s) (Nat.le_of_lt hyn) (Nat.le_of_lt hxn)
  have key : ∀ p, p ∈ crossingDegrees t x.reverse y (!near) ↔ p ∈ crossingDegrees t y x near :=
    fun p => by rw [hturn]
  have e := crossingShift_turn y x near
  simp only [crossingDegrees, Set.mem_setOf_eq, rickardSupport_turn] at key
  rw [hsame y x near hxy] at key
  obtain ⟨s, hs, e₁⟩ := (key (-(crossingShift y x near))).2
    ⟨0, (hm 0).2 (Nat.zero_le _), by cases near <;> simp⟩
  obtain ⟨s', hs', e₂⟩ := (key (-(crossingShift y x near) + (if near then -1 else 1) *
      (min (min y.label x.label) (n - max y.label x.label) : ℕ))).2
    ⟨_, (hm _).2 le_rfl, by cases near <;> simp⟩
  rw [hm] at hs hs'
  cases near <;> simp at e e₁ e₂ ⊢ <;> omega

/-- At opposite directions: colours `1`, `1` for `sl_2` give no shift, colours `2`, `2` for
`sl_3` the shifts `1` at the positive crossing, where the first strand is in front, and `-1`. -/
theorem crossingShift_opposite_values :
    crossingShift (⟨1, one_pos, one_lt_two, true⟩ : Strand 2) ⟨1, one_pos, one_lt_two, false⟩
        true = 0 ∧
      crossingShift (⟨2, two_pos, by norm_num, true⟩ : Strand 3) ⟨2, two_pos, by norm_num, false⟩
        true = 1 ∧
      crossingShift (⟨2, two_pos, by norm_num, true⟩ : Strand 3) ⟨2, two_pos, by norm_num, false⟩
        false = -1 := by
  decide +kernel

/-! ### Stages -/

/-- The object of the empty word at stage `2`. -/
theorem stageObject_nil : stageObject 2 ([] : List (Strand n)) = [n, n, 0, 0] := by
  simp [stageObject, List.replicate]

/-- The object between a cup and a cap. -/
theorem stageObject_cup (x : Strand n) :
    stageObject 2 [x, x.reverse] = [x.label, x.reverse.label, n, 0] := by
  simp [stageObject]

/-- The object between a cup and a cap of colour `1` for `sl_2`. -/
theorem stageObject_uncoloured :
    stageObject 2 [(⟨1, one_pos, one_lt_two, true⟩ : Strand 2),
      ⟨1, one_pos, one_lt_two, false⟩] = [1, 1, 2, 0] := by
  decide +kernel

/-- The colours are `1, …, n - 1`: every such number is a colour, and nothing else is. -/
theorem exists_strand_iff (a : ℕ) :
    (∃ x : Strand n, x.colour = a ∧ x.forward = true) ↔ 1 ≤ a ∧ a ≤ n - 1 := by
  constructor
  · rintro ⟨x, rfl, -⟩
    have := x.colour_pos
    have := x.colour_lt
    omega
  · rintro ⟨h, h'⟩
    exact ⟨⟨a, h, by omega, true⟩, rfl, rfl⟩

/-- Neither `0` nor `2` is a colour of a strand for `sl_2`, and `1` is one. -/
theorem colour_two (x : Strand 2) : x.colour = 1 := by
  have := x.colour_pos
  have := x.colour_lt
  omega

/-- The words along a diagram of a link have even length and labels of sum `n` for each pair. -/
theorem sum_label {ls : List (LinkLayer n)} : ∀ {u v : List (Strand n)}, IsTanglePath u ls v →
    2 * (u.map Strand.label).sum = n * u.length → 2 ∣ u.length →
      2 * (v.map Strand.label).sum = n * v.length ∧ 2 ∣ v.length := by
  induction ls with
  | nil => rintro u v (rfl : u = v) hs he; exact ⟨hs, he⟩
  | cons l ls ih =>
    rintro u v ⟨rfl, h⟩ hs he
    obtain ⟨p, g, q⟩ := l
    refine ih h ?_ ?_ <;> rcases g with f | x | x | ⟨x, y, o⟩
    all_goals first
      | exact f.elim
      | (have := (label_add_label_reverse x).1
         simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, mul_add] at hs he ⊢
         omega)

/-- At a wide enough stage the object of a word of a link diagram has `2 * s` labels, of sum
`n * s`. -/
theorem stageObject_length_sum (s : ℕ) {ls : List (LinkLayer n)} {v : List (Strand n)}
    (h : IsTanglePath [] ls v) (hv : v.length ≤ 2 * s) :
    (stageObject s v).length = 2 * s ∧ (stageObject s v).sum = n * s := by
  obtain ⟨hs, j, hj⟩ := sum_label h rfl (dvd_zero 2)
  have hd : v.length / 2 = j := by omega
  rw [hj] at hs hv
  have : n * j + (s - j) * n = n * s := by
    rw [mul_comm (s - j) n, ← mul_add]
    congr 1
    omega
  have hl : n * (2 * j) = 2 * (n * j) := by ring
  simp [stageObject, hj, List.sum_replicate]
  omega

/-- The circle fits the stage `1` and not the stage `0`. -/
theorem fitsStage_circle (x : Strand n) :
    FitsStage 1 (circle x).1 ∧ ¬ FitsStage 0 (circle x).1 := by
  simp [FitsStage, circle, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]

/-! ### Colourings by the integers modulo three -/

/-- The place and the shape of the piece of a layer: a cap, a cup or a crossing with the strand that
is in front. -/
def shape (l : LinkLayer n) : ℕ × (Bool ⊕ Bool) :=
  (l.1.length, match l.2.1 with
    | .inr (.inl _) => .inl true
    | .inr (.inr (.inl _)) => .inl false
    | .inr (.inr (.inr (_, _, o))) => .inr o)

/-- The number of strands that enter a piece. -/
def legs : Bool ⊕ Bool → ℕ
  | .inl false => 0
  | _ => 2

/-- The colours of the strands that leave a piece, from those that enter it.  A strand that passes
behind one of the colour `a` changes its colour from `b` to `2 a - b`. -/
def foxStep : Bool ⊕ Bool → List (ZMod 3) → Multiset (List (ZMod 3))
  | .inl true, [a, b] => if a = b then {[]} else 0
  | .inl false, [] => ↑[([0, 0] : List (ZMod 3)), [1, 1], [2, 2]]
  | .inr o, [a, b] => {if o then [2 * a - b, a] else [b, 2 * b - a]}
  | _, _ => 0

/-- The colours of the strands that leave a layer. -/
def foxLayer (s : ℕ × (Bool ⊕ Bool)) (c : List (ZMod 3)) : Multiset (List (ZMod 3)) :=
  (foxStep s.2 ((c.drop s.1).take (legs s.2))).map fun r =>
    c.take s.1 ++ r ++ c.drop (s.1 + legs s.2)

/-- The colours at the end of a sequence of layers, one for each colouring of its arcs that extends
the colours `c` at its beginning. -/
def foxColourings : List (ℕ × (Bool ⊕ Bool)) → List (ZMod 3) → Multiset (List (ZMod 3))
  | [], c => {c}
  | l :: ls, c => (foxLayer l c).bind (foxColourings ls)

/-- The colourings of a composite are composites of colourings. -/
theorem foxColourings_append : ∀ (A B : List (ℕ × (Bool ⊕ Bool))) (c : List (ZMod 3)),
    foxColourings (A ++ B) c = (foxColourings A c).bind (foxColourings B)
  | [], B, c => by simp [foxColourings]
  | l :: A, B, c => by
    simp only [List.cons_append, foxColourings, Multiset.bind_assoc]
    exact Multiset.bind_congr fun s _ => foxColourings_append A B s

/-- The strands that enter the piece of a layer are counted by its shape. -/
theorem length_dom (l : LinkLayer n) :
    (l.2.1.dom Strand.reverse PEmpty.elim).length = legs (shape l).2 := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals rfl

/-- The colours that leave a piece are as many as its strands. -/
theorem length_foxStep (l : LinkLayer n) (c : List (ZMod 3)) {s : List (ZMod 3)}
    (hs : s ∈ foxStep (shape l).2 c) :
    s.length = (l.2.1.cod Strand.reverse PEmpty.elim).length := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨e, c⟩⟩⟩ <;>
      simp [foxStep, shape, Piece.cod] at hs ⊢
  · split_ifs at hs <;> simp_all
  · rcases hs with rfl | rfl | rfl <;> rfl
  · subst hs
    split_ifs <;> rfl

/-- A layer at its place. -/
theorem foxLayer_eq (s : ℕ × (Bool ⊕ Bool)) (a m b : List (ZMod 3)) (ha : a.length = s.1)
    (hm : m.length = legs s.2) :
    foxLayer s (a ++ m ++ b) = (foxStep s.2 m).map fun r => a ++ r ++ b := by
  simp [foxLayer, ← ha, ← hm, List.drop_append, List.drop_of_length_le]

/-- The colours that leave a layer are as many as its strands. -/
theorem length_foxLayer (l : LinkLayer n) (c : List (ZMod 3))
    (hc : c.length = (l.dom Strand.reverse PEmpty.elim).length) {s : List (ZMod 3)}
    (hs : s ∈ foxLayer (shape l) c) : s.length = (l.cod Strand.reverse PEmpty.elim).length := by
  simp only [foxLayer, Multiset.mem_map] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  have := length_foxStep _ _ hr
  have h' : (shape l).1 = l.1.length := rfl
  simp only [Layer.dom, List.length_append, length_dom] at hc
  simp [Layer.cod, this]
  omega

/-- Straight strands at the sides of a sequence of layers keep their colours. -/
theorem foxColourings_whisker : ∀ {u v : List (Strand n)} (M : List (LinkLayer n))
    (p q : List (Strand n)) (a c b : List (ZMod 3)), IsTanglePath u M v → a.length = p.length →
    c.length = u.length →
      foxColourings ((M.map (Layer.whisker p q)).map shape) (a ++ c ++ b) =
        (foxColourings (M.map shape) c).map fun s => a ++ s ++ b
  | _, _, [], p, q, a, c, b, _, _, _ => by simp [foxColourings]
  | u, v, l :: M, p, q, a, c, b, h, ha, hc => by
    have hc' : c.length = (l.dom Strand.reverse PEmpty.elim).length := by rw [hc, h.1]
    have hl : foxLayer (shape (Layer.whisker p q l)) (a ++ c ++ b) =
        (foxLayer (shape l) c).map fun s => a ++ s ++ b := by
      have h1 : (shape (Layer.whisker p q l)).2 = (shape l).2 := rfl
      simp only [Layer.dom, List.length_append, length_dom] at hc'
      obtain ⟨c₁, c₂, rfl, h₁⟩ : ∃ c₁ c₂, c = c₁ ++ c₂ ∧ c₁.length = l.1.length :=
        ⟨c.take l.1.length, c.drop l.1.length, (List.take_append_drop _ _).symm, by simp; omega⟩
      obtain ⟨c₂, c₃, rfl, h₂⟩ : ∃ d₁ d₂, c₂ = d₁ ++ d₂ ∧ d₁.length = legs (shape l).2 :=
        ⟨c₂.take (legs (shape l).2), c₂.drop (legs (shape l).2), (List.take_append_drop _ _).symm,
          by simp at hc' ⊢; omega⟩
      rw [show a ++ (c₁ ++ (c₂ ++ c₃)) ++ b = (a ++ c₁) ++ c₂ ++ (c₃ ++ b) by simp,
        foxLayer_eq _ _ _ _ (by simp [shape, Layer.whisker, ha, h₁]) (h1 ▸ h₂),
        show c₁ ++ (c₂ ++ c₃) = c₁ ++ c₂ ++ c₃ by simp, foxLayer_eq _ _ _ _ h₁ h₂,
        Multiset.map_map, h1]
      exact Multiset.map_congr rfl fun s _ => by simp
    simp only [List.map_cons, foxColourings, hl, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun s hs =>
      foxColourings_whisker M p q a s b h.2 ha (length_foxLayer l c hc' hs)

/-- The moves keep the colourings. -/
theorem foxColourings_eq_of_move {M M' : List (LinkLayer n)}
    (hm : Move Strand.reverse PEmpty.elim PEmpty.elim M M' ∨ CurlMove M M') :
    M ≠ [] ∧ ∃ s t, IsTanglePath s M t ∧ IsTanglePath s M' t ∧
      ∀ c : List (ZMod 3), c.length = s.length →
        foxColourings (M.map shape) c = foxColourings (M'.map shape) c := by
  rcases hm with hm | ⟨x, o, rfl, rfl⟩
  · rcases hm with ⟨g, g', m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ |
      ⟨z, x, o, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ |
      ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, _⟩
    · refine ⟨by simp, g.dom Strand.reverse PEmpty.elim ++ m ++ g'.dom Strand.reverse PEmpty.elim,
        g.cod Strand.reverse PEmpty.elim ++ m ++ g'.cod Strand.reverse PEmpty.elim,
        by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod],
        by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod], fun c hc => ?_⟩
      simp only [List.length_append] at hc
      obtain ⟨a, c, rfl, h₁⟩ : ∃ a b, c = a ++ b ∧
          a.length = (g.dom Strand.reverse PEmpty.elim).length :=
        ⟨c.take (g.dom Strand.reverse PEmpty.elim).length,
          c.drop (g.dom Strand.reverse PEmpty.elim).length,
          (List.take_append_drop _ _).symm, by simp; omega⟩
      simp only [List.length_append] at hc
      obtain ⟨k, b, rfl, h₂⟩ : ∃ k b, c = k ++ b ∧ k.length = m.length :=
        ⟨c.take m.length, c.drop m.length, (List.take_append_drop _ _).symm, by simp; omega⟩
      simp only [List.length_append] at hc
      have h₃ : b.length = (g'.dom Strand.reverse PEmpty.elim).length := by omega
      have hb : ∀ (s s' : ℕ × (Bool ⊕ Bool)) (c : List (ZMod 3)), foxColourings [s, s'] c =
          (foxLayer s c).bind (foxLayer s') := fun s s' c => Multiset.bind_congr fun r _ => by
        simpa [foxColourings] using Multiset.bind_singleton (s := foxLayer s' r) (f := fun r => r)
      let G (p q : List (Strand n)) : LinkLayer n := (p, g, q)
      let G' (p q : List (Strand n)) : LinkLayer n := (p, g', q)
      have e₁ (q : List (Strand n)) (r : List (ZMod 3)) : foxLayer (shape (G [] q)) (a ++ r) =
          (foxStep (shape (G [] [])).2 a).map fun s => s ++ r :=
        foxLayer_eq (shape (G [] q)) [] a r rfl (h₁.trans (length_dom (G [] q)))
      have e₂ (p : List (Strand n)) (r : List (ZMod 3)) (hr : r.length = p.length) :
          foxLayer (shape (G' p [])) (r ++ b) =
            (foxStep (shape (G' [] [])).2 b).map fun s => r ++ s := by
        have h := foxLayer_eq (shape (G' p [])) r b [] hr (h₃.trans (length_dom (G' p [])))
        rw [List.append_nil] at h
        exact h.trans (Multiset.map_congr rfl fun s _ => List.append_nil _)
      show foxColourings [shape (G [] _), shape (G' _ [])] _ =
        foxColourings [shape (G' _ []), shape (G [] _)] _
      rw [hb, hb, e₁, ← List.append_assoc, e₂ _ _ (by simp [h₁, h₂]), Multiset.bind_map,
        Multiset.bind_map]
      calc
        _ = (foxStep (shape (G [] [])).2 a).bind fun s => (foxStep (shape (G' [] [])).2 b).map
            fun r => s ++ k ++ r := Multiset.bind_congr fun s hs => by
          rw [← List.append_assoc, e₂ _ _ (by simp [length_foxStep (G [] []) a hs, G, h₂])]
        _ = (foxStep (shape (G' [] [])).2 b).bind fun r => (foxStep (shape (G [] [])).2 a).map
            fun s => s ++ k ++ r := Multiset.bind_map_comm _ _
        _ = _ := Multiset.bind_congr fun r _ => by
          rw [List.append_assoc, e₁]
          simp
    · refine ⟨by simp, [x], [x], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom,
        Piece.cod, cup, cap], rfl, fun c hc => ?_⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
      show foxColourings [(0, .inl false), (1, .inl true)] [a] = foxColourings [] [a]
      clear hc
      revert a
      decide
    · refine ⟨by simp, [x.reverse], [x.reverse], by simp [IsTanglePath, IsPath, Layer.dom,
        Layer.cod, Piece.dom, Piece.cod, cup, cap], rfl, fun c hc => ?_⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
      show foxColourings [(1, .inl false), (0, .inl true)] [a] = foxColourings [] [a]
      clear hc
      revert a
      decide
    · refine ⟨by simp, [x.reverse, z, x], [z], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross, cap], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross, cap], fun c hc => ?_⟩
      obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.1 hc
      show foxColourings [(1, .inr o), (0, .inl true)] [a, b, e] =
        foxColourings [(0, .inr (!o)), (1, .inl true)] [a, b, e]
      clear hc
      revert o a b e
      decide
    · refine ⟨by simp, [z], [x, z, x.reverse], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross, cup], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross, cup], fun c hc => ?_⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
      show foxColourings [(1, .inl false), (0, .inr o)] [a] =
        foxColourings [(0, .inl false), (1, .inr (!o))] [a]
      clear hc
      revert o a
      decide
    · refine ⟨by simp, [x, y], [x, y], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross], rfl, fun c hc => ?_⟩
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hc
      show foxColourings [(0, .inr o), (0, .inr (!o))] [a, b] = foxColourings [] [a, b]
      clear hc
      revert o a b
      decide
    · refine ⟨by simp, [x, y, z], [z, y, x], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross], fun c hc => ?_⟩
      obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.1 hc
      show foxColourings [(0, .inr o), (1, .inr o), (0, .inr o)] [a, b, e] =
        foxColourings [(1, .inr o), (0, .inr o), (1, .inr o)] [a, b, e]
      clear hc
      revert o a b e
      decide
    · exact f.elim
  · refine ⟨by simp, [x], [x], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom,
      Piece.cod, cup, cap, cross], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom,
      Piece.cod, cup, cap, cross], fun c hc => ?_⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
    show foxColourings [(1, .inl false), (0, .inr o), (1, .inl true)] [a] =
      foxColourings [(0, .inl false), (1, .inr o), (0, .inl true)] [a]
    clear hc
    revert o a
    decide

/-- **The number of colourings by the integers modulo three is an invariant of framed isotopy.** -/
theorem foxColourings_eq_of_framedIsotopic {D D' : LinkDiagram n} (h : FramedIsotopic D D') :
    foxColourings (D.1.map shape) [] = foxColourings (D'.1.map shape) [] := by
  have key {B C M M' : List (LinkLayer n)} {p q : List (Strand n)}
      (hm : Move Strand.reverse PEmpty.elim PEmpty.elim M M' ∨ CurlMove M M')
      (h : IsTanglePath [] (B ++ M.map (Layer.whisker p q) ++ C) []) :
      foxColourings ((B ++ M.map (Layer.whisker p q) ++ C).map shape) [] =
        foxColourings ((B ++ M'.map (Layer.whisker p q) ++ C).map shape) [] := by
    obtain ⟨hne, s, t, hs, ht, key⟩ := foxColourings_eq_of_move hm
    have happ {A B : List (LinkLayer n)} {u v : List (Strand n)} :=
      RegularIsotopySanity.isPath_append Strand.reverse PEmpty.elim PEmpty.elim (ls := A) (ls' := B)
        (u := u) (v := v)
    obtain ⟨w, hw, -⟩ := happ.1 h
    obtain ⟨r, hB, hM⟩ := happ.1 hw
    obtain rfl : r = p ++ s ++ q := by
      cases M with
      | nil => exact absurd rfl hne
      | cons l M =>
        exact hM.1.trans (RegularIsotopySanity.isPath_map_whisker Strand.reverse PEmpty.elim
          PEmpty.elim p q hs).1.symm
    simp only [List.append_assoc, List.map_append]
    rw [foxColourings_append, foxColourings_append]
    refine Multiset.bind_congr fun z hz => ?_
    have hlen : ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)) (c z : List (ZMod 3)),
        IsTanglePath u ls v → c.length = u.length → z ∈ foxColourings (ls.map shape) c →
          z.length = v.length := by
      intro ls
      induction ls with
      | nil =>
        intro u v c z h hc hz
        obtain rfl : u = v := h
        simp [foxColourings] at hz
        simp [hz, hc]
      | cons l ls ih =>
        intro u v c z h hc hz
        obtain ⟨rfl, h⟩ := h
        simp only [List.map_cons, foxColourings, Multiset.mem_bind] at hz
        obtain ⟨y, hy, hz⟩ := hz
        exact ih _ _ _ z h (length_foxLayer l c hc hy) hz
    have hz' := hlen B [] _ [] z hB rfl hz
    simp only [List.length_append] at hz'
    obtain ⟨a, m, b, rfl, ha, hm'⟩ : ∃ a m b, z = a ++ m ++ b ∧ a.length = p.length ∧
        m.length = s.length :=
      ⟨z.take p.length, (z.drop p.length).take s.length, (z.drop p.length).drop s.length,
        by simp, by simp; omega, by simp; omega⟩
    rw [foxColourings_append, foxColourings_append, foxColourings_whisker M p q a m b hs ha hm',
      foxColourings_whisker M' p q a m b ht ha hm', key m hm']
  induction h with
  | rel D D' hr =>
    rcases hr with ⟨B, C, M, M', p, q, hm, e, e'⟩ | ⟨B, C, M, M', p, q, hm, e, e'⟩
    · rw [e, e']
      exact key (.inl hm) (e ▸ D.2)
    · rw [e, e']
      exact key (.inr hm) (e ▸ D.2)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The closure of three strands of which the first two cross, the last two cross back and the first
two cross twice: a diagram of the trefoil. -/
def trefoil (x : Strand n) (near : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x], cup x, [x.reverse]), ([x, x], cup x, [x.reverse, x.reverse]),
    ([], cross x x near, [x, x.reverse, x.reverse, x.reverse]),
    ([x], cross x x (!near), [x.reverse, x.reverse, x.reverse]),
    ([], cross x x near, [x, x.reverse, x.reverse, x.reverse]),
    ([], cross x x near, [x, x.reverse, x.reverse, x.reverse]),
    ([x, x], cap x.reverse, [x.reverse, x.reverse]), ([x], cap x.reverse, [x.reverse]),
    ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- The same closure with the middle one of the first three crossings moved across the third strand:
a diagram of the unknot. -/
def untied (x : Strand n) (near : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x], cup x, [x.reverse]), ([x, x], cup x, [x.reverse, x.reverse]),
    ([x], cross x x near, [x.reverse, x.reverse, x.reverse]),
    ([], cross x x (!near), [x, x.reverse, x.reverse, x.reverse]),
    ([x], cross x x near, [x.reverse, x.reverse, x.reverse]),
    ([], cross x x near, [x, x.reverse, x.reverse, x.reverse]),
    ([x, x], cap x.reverse, [x.reverse, x.reverse]), ([x], cap x.reverse, [x.reverse]),
    ([], cap x.reverse, [])], by
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]⟩

/-- **Framed isotopy sees knots.**  The trefoil has nine colourings and the unknot three, so they
are not isotopic although the two diagrams have the same writhe: the third Reidemeister move needs
one strand in front of the two others and one behind them. -/
theorem not_framedIsotopic_trefoil (x : Strand n) (near : Bool) :
    ¬ FramedIsotopic (trefoil x near) (untied x near) := by
  intro h
  have h' := congrArg Multiset.card (foxColourings_eq_of_framedIsotopic h)
  change Multiset.card (foxColourings [(0, .inl false), (1, .inl false), (2, .inl false),
      (0, .inr near), (1, .inr (!near)), (0, .inr near), (0, .inr near), (2, .inl true),
      (1, .inl true), (0, .inl true)] []) = Multiset.card (foxColourings [(0, .inl false),
      (1, .inl false), (2, .inl false), (1, .inr near), (0, .inr (!near)), (1, .inr near),
      (0, .inr near), (2, .inl true), (1, .inl true), (0, .inl true)] []) at h'
  clear h
  revert near
  decide +kernel

/-! ### Links in space -/

open scoped Manifold

/-- Every diagram draws a framed link of space, the union of the bands along its curves. -/
theorem exists_draws (D : LinkDiagram n) : ∃ K, D.Draws K :=
  D.exists_draws

/-- **Framed isotopic diagrams draw isotopic framed links of space**: the moves of diagrams are
realised by isotopies of bands. -/
theorem isotopicB_of_framedIsotopic {D D' : LinkDiagram n} (h : FramedIsotopic D D')
    {K K' : Skein.FramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} (hK : D.Draws K) (hK' : D'.Draws K') :
    K.IsotopicB K' :=
  hK.isotopicB hK' h

end FoamCat.LinkDiagramSanity
