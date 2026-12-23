/-
Tests for the diagrams of the braided autonomous language.
-/
import Canon.Autonomous.BraidedDiagram
import Canon.Autonomous.Signature.Sanity
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for the diagrams of the braided autonomous language

* The pieces: the box of a morphism variable, the cap (the evaluation, from `X* ⊗ X` to the
  unit), the cup (the coevaluation, from the unit to `X ⊗ X*`) and the two crossings of two
  wires are diagrams, between the words that the autonomous calculus prescribes; with the two
  wires of a cap in the other order, or with the wires of a crossing not exchanged, they are
  not.
* Regular isotopy: the moves hold between diagrams, in any context; in particular a crossing
  followed by the opposite crossing is the identity, although these two sequences of layers do
  not have the same number of crossings.
* The writhe of a diagram without boxes, the sum of the signs of its crossings, is an invariant
  of regular isotopy.  So the two crossings of two wires are different diagrams, the square of a
  crossing is not the identity, and a wire with two kinks of the same sign is not the straight
  wire: the first Reidemeister move does not hold.
-/

namespace Autonomous.BraidedDiagramSanity

universe w

open BraidedLayer BraidedPiece ObjTerm

variable {S : Signature.{w}}

/-- The diagram of a sequence of layers that leads from the word `u` to the word `v`. -/
def ofLayers {u v : List (S.Obj × ℤ)} (ls : List (BraidedLayer S)) (h : IsPath u ls v) :
    BraidedDiagram S u v :=
  Quot.mk _ ⟨ls, h⟩

/-! ### Sequences of layers -/

/-- A sequence of layers leads from one word to one word only, given the first. -/
theorem isPath_unique {ls : List (BraidedLayer S)} {u v v' : List (S.Obj × ℤ)}
    (h : IsPath u ls v) (h' : IsPath u ls v') : v = v' := by
  induction ls generalizing u with
  | nil => exact h.symm.trans h'
  | cons l ls ih => exact ih h.2 h'.2

/-- A sequence of layers that is not empty leads from one word only. -/
theorem isPath_start_unique {ls : List (BraidedLayer S)} (hne : ls ≠ [])
    {u u' v v' : List (S.Obj × ℤ)} (h : IsPath u ls v) (h' : IsPath u' ls v') : u = u' := by
  cases ls with
  | nil => exact absurd rfl hne
  | cons l ls => exact h.1.trans h'.1.symm

/-- Two sequences of layers, the second starting at the word where the first ends, follow one
another. -/
theorem isPath_append {ls ls' : List (BraidedLayer S)} {u v : List (S.Obj × ℤ)} :
    IsPath u (ls ++ ls') v ↔ ∃ m, IsPath u ls m ∧ IsPath m ls' v := by
  induction ls generalizing u with
  | nil => exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨m, h, h'⟩ => by rw [show u = m from h]; exact h'⟩
  | cons l ls ih =>
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨m, h3, h4⟩ := ih.1 h2
      exact ⟨m, ⟨h1, h3⟩, h4⟩
    · rintro ⟨m, ⟨h1, h3⟩, h4⟩
      exact ⟨h1, ih.2 ⟨m, h3, h4⟩⟩

/-- Further identity wires on both sides of every layer give a sequence of layers between the
words with these wires on both sides. -/
theorem isPath_map_whisker {ls : List (BraidedLayer S)} {u v : List (S.Obj × ℤ)}
    (p q : List (S.Obj × ℤ)) (h : IsPath u ls v) :
    IsPath (p ++ u ++ q) (ls.map (whisker p q)) (p ++ v ++ q) := by
  induction ls generalizing u with
  | nil => rw [show u = v from h]; rfl
  | cons l ls ih =>
    refine ⟨?_, ?_⟩
    · rw [h.1]; simp [BraidedLayer.dom, whisker]
    · have := ih h.2
      simpa [BraidedLayer.cod, whisker] using this

/-- No further identity wires: the layers are unchanged. -/
theorem map_whisker_nil (ls : List (BraidedLayer S)) : ls.map (whisker [] []) = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [whisker, ih]

/-- The layers in which a strand passes a list of wires lead from the word with the strand before
these wires to the word with the strand after them. -/
theorem isPath_pass (z : S.Obj × ℤ) (over : Bool) (p ws : List (S.Obj × ℤ)) :
    IsPath (p ++ z :: ws) (pass z over p ws) (p ++ ws ++ [z]) := by
  induction ws generalizing p with
  | nil => simp [pass, IsPath]
  | cons x ws ih =>
    refine ⟨by simp [BraidedLayer.dom, BraidedPiece.dom, cross], ?_⟩
    have := ih (p ++ [x])
    simpa [BraidedLayer.cod, BraidedPiece.cod, cross] using this

/-! ### The pieces -/

/-- The box of a morphism variable is a diagram from the word of its domain to the word of its
codomain. -/
theorem isPath_box (f : S.Mor) :
    IsPath (S.dom f).wires [([], box f, [])] (S.cod f).wires := by
  simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, box]

/-- The cap is the evaluation of the `n`-th right dual `X` of an object variable: a diagram from
the word of `X* ⊗ X` to the word of the unit. -/
theorem isPath_cap (a : S.Obj) (n : ℕ) :
    IsPath (tensor (rightDual (rightDual^[n] (var a))) (rightDual^[n] (var a))).wires
      [([], cap (a, (n : ℤ)), [])] (unit : ObjTerm S.Obj).wires := by
  simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
    dualWire, wires, SignatureSanity.wires_iterate_rightDual]

/-- The cup is the coevaluation of the `n`-th right dual `X` of an object variable: a diagram
from the word of the unit to the word of `X ⊗ X*`. -/
theorem isPath_cup (a : S.Obj) (n : ℕ) :
    IsPath (unit : ObjTerm S.Obj).wires [([], cup (a, (n : ℤ)), [])]
      (tensor (rightDual^[n] (var a)) (rightDual (rightDual^[n] (var a)))).wires := by
  simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cup,
    dualWire, wires, SignatureSanity.wires_iterate_rightDual]

/-- For the left dual `*A` of an object variable the cap is the evaluation from `A ⊗ *A` to the
unit, and the cup is the coevaluation from the unit to `*A ⊗ A`. -/
theorem isPath_cap_cup_leftDual (a : S.Obj) :
    IsPath (tensor (var a) (leftDual (var a))).wires [([], cap (a, -1), [])]
        (unit : ObjTerm S.Obj).wires ∧
      IsPath (unit : ObjTerm S.Obj).wires [([], cup (a, -1), [])]
        (tensor (leftDual (var a)) (var a)).wires := by
  simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap, cup,
    dualWire, wires]

/-- Either crossing of two terms with one wire each is a diagram from the word of `X ⊗ Y` to the
word of `Y ⊗ X`. -/
theorem isPath_cross {X Y : ObjTerm S.Obj} {x y : S.Obj × ℤ} (hX : X.wires = [x])
    (hY : Y.wires = [y]) (over : Bool) :
    IsPath (tensor X Y).wires [([], cross x y over, [])] (tensor Y X).wires := by
  simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cross,
    wires, hX, hY]

/-- A piece with identity wires before and after it is a diagram between the words with these
wires before and after. -/
theorem isPath_layer (p q : List (S.Obj × ℤ)) (g : BraidedPiece S) :
    IsPath (p ++ g.dom ++ q) [(p, g, q)] (p ++ g.cod ++ q) :=
  ⟨rfl, rfl⟩

/-- A cap does not join a wire to its dual in the other order: there is no evaluation from
`X ⊗ X*` to the unit made of one cap. -/
theorem not_isPath_cap_swap (a : S.Obj) (n : ℤ) (x : S.Obj × ℤ) (v : List (S.Obj × ℤ)) :
    ¬ IsPath [(a, n), (a, n + 1)] [([], cap x, [])] v := by
  rintro ⟨h, -⟩
  simp only [BraidedLayer.dom, BraidedPiece.dom, cap, dualWire, List.nil_append,
    List.append_nil, List.cons.injEq, and_true] at h
  obtain ⟨h1, rfl⟩ := h
  simp at h1
  omega

/-- A cup does not produce a wire and its dual in the other order. -/
theorem not_isPath_cup_swap (a : S.Obj) (n : ℤ) (x : S.Obj × ℤ) (u : List (S.Obj × ℤ)) :
    ¬ IsPath u [([], cup x, [])] [(a, n + 1), (a, n)] := by
  rintro ⟨-, h⟩
  simp only [IsPath, BraidedLayer.cod, BraidedPiece.cod, cup, dualWire, List.nil_append,
    List.append_nil, List.cons.injEq, and_true] at h
  obtain ⟨rfl, h1⟩ := h
  simp at h1
  omega

/-- A crossing exchanges its two wires: it is not a diagram from the word `x, y` to itself,
unless the two labels are equal. -/
theorem not_isPath_cross {x y : S.Obj × ℤ} (hxy : x ≠ y) (x' y' : S.Obj × ℤ) (over : Bool) :
    ¬ IsPath [x, y] [([], cross x' y' over, [])] [x, y] := by
  simp only [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod,
    cross, List.nil_append, List.append_nil, List.cons.injEq, and_true, not_and]
  rintro ⟨rfl, rfl⟩ h h'
  exact hxy h'

/-! ### Regular isotopy -/

/-- The sequences of layers of a local move are not empty on the left and lead from the same
word to the same word. -/
theorem exists_isPath_of_braidedMove {M M' : List (BraidedLayer S)} (hm : BraidedMove M M') :
    M ≠ [] ∧ ∃ u v, IsPath u M v ∧ IsPath u M' v := by
  rcases hm with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
    ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ |
    ⟨z, f, over, rfl, rfl⟩
  · exact ⟨by simp, g.dom ++ m ++ h.dom, g.cod ++ m ++ h.cod, by
      simp [IsPath, BraidedLayer.dom, BraidedLayer.cod]⟩
  · exact ⟨by simp, [x], [x], by
      simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
        cup]⟩
  · exact ⟨by simp, [dualWire x], [dualWire x], by
      simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
        cup]⟩
  · exact ⟨by simp, [dualWire x, z, x], [z], by
      simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
        cross]⟩
  · exact ⟨by simp, [z], [x, z, dualWire x], by
      simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cup,
        cross]⟩
  · exact ⟨by simp, [x, y], [x, y], by
      simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod,
        cross]⟩
  · exact ⟨by simp, [x, y, z], [z, y, x], by
      simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod,
        cross]⟩
  · refine ⟨by simp, z :: (S.dom f).wires, (S.cod f).wires ++ [z], ⟨?_, ?_⟩, ?_⟩
    · simp [BraidedLayer.dom, BraidedPiece.dom, box]
    · simpa [BraidedLayer.cod, BraidedPiece.cod, box] using
        isPath_pass z over [] (S.cod f).wires
    · refine isPath_append.2 ⟨(S.dom f).wires ++ [z], ?_, ?_⟩
      · simpa using isPath_pass z over [] (S.dom f).wires
      · simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod,
          box]

/-- A local move turns a sequence of layers from `u` to `v` into a sequence of layers from `u`
to `v`. -/
theorem isPath_of_braidedMove {M M' : List (BraidedLayer S)} (hm : BraidedMove M M')
    {u v : List (S.Obj × ℤ)} (h : IsPath u M v) : IsPath u M' v := by
  obtain ⟨hne, u₀, v₀, h1, h2⟩ := exists_isPath_of_braidedMove hm
  obtain rfl := isPath_start_unique hne h h1
  obtain rfl := isPath_unique h h1
  exact h2

/-- A local move, applied to consecutive layers of a sequence of layers with further identity
wires on both sides, does not change the diagram. -/
theorem ofLayers_eq_of_braidedMove {M M' : List (BraidedLayer S)} (hm : BraidedMove M M')
    (A B : List (BraidedLayer S)) (p q : List (S.Obj × ℤ)) {u v : List (S.Obj × ℤ)}
    (h : IsPath u (A ++ M.map (whisker p q) ++ B) v)
    (h' : IsPath u (A ++ M'.map (whisker p q) ++ B) v) :
    ofLayers _ h = ofLayers _ h' :=
  Quot.sound ⟨A, B, M, M', p, q, hm, rfl, rfl⟩

/-- A local move applies in every context: if the layers `M` of a move sit in a sequence of
layers from `u` to `v`, with further identity wires on both sides, then putting `M'` in their
place gives a sequence of layers from `u` to `v`, and the same diagram. -/
theorem exists_ofLayers_eq_of_braidedMove {M M' : List (BraidedLayer S)}
    (hm : BraidedMove M M') (A B : List (BraidedLayer S)) (p q : List (S.Obj × ℤ))
    {u v : List (S.Obj × ℤ)} (h : IsPath u (A ++ M.map (whisker p q) ++ B) v) :
    ∃ h' : IsPath u (A ++ M'.map (whisker p q) ++ B) v, ofLayers _ h = ofLayers _ h' := by
  have h' : IsPath u (A ++ M'.map (whisker p q) ++ B) v := by
    obtain ⟨m, h1, h2⟩ := isPath_append.1 h
    obtain ⟨m', h3, h4⟩ := isPath_append.1 h1
    refine isPath_append.2 ⟨m, isPath_append.2 ⟨m', h3, ?_⟩, h2⟩
    obtain ⟨hne, u₀, v₀, h5, h6⟩ := exists_isPath_of_braidedMove hm
    have h7 := isPath_map_whisker p q h5
    obtain rfl := isPath_start_unique (by simpa using hne) h4 h7
    obtain rfl := isPath_unique h4 h7
    exact isPath_map_whisker p q h6
  exact ⟨h', ofLayers_eq_of_braidedMove hm A B p q h h'⟩

/-- A local move between two sequences of layers from `u` to `v`, with nothing around it,
does not change the diagram. -/
theorem ofLayers_eq_of_braidedMove' {M M' : List (BraidedLayer S)} (hm : BraidedMove M M')
    {u v : List (S.Obj × ℤ)} (h : IsPath u M v) (h' : IsPath u M' v) :
    ofLayers _ h = ofLayers _ h' :=
  Quot.sound ⟨[], [], M, M', [], [], hm,
    by rw [map_whisker_nil, List.nil_append, List.append_nil],
    by rw [map_whisker_nil, List.nil_append, List.append_nil]⟩

/-- The second Reidemeister move: a crossing followed by the crossing back, with the same
strand over, is the diagram of two straight wires.  The two sequences of layers do not have the
same number of crossings. -/
theorem ofLayers_cross_cross (x y : S.Obj × ℤ) (over : Bool) :
    ∃ (h : IsPath [x, y] [([], cross x y over, []), ([], cross y x (!over), [])] [x, y])
      (h' : IsPath [x, y] ([] : List (BraidedLayer S)) [x, y]),
      ofLayers _ h = ofLayers _ h' := by
  have hm : BraidedMove [(([] : List (S.Obj × ℤ)), cross x y over, ([] : List (S.Obj × ℤ))),
      ([], cross y x (!over), [])] [] := by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, over, rfl, rfl⟩)))))
  have h : IsPath [x, y] [([], cross x y over, []), ([], cross y x (!over), [])] [x, y] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cross]
  exact ⟨h, rfl, ofLayers_eq_of_braidedMove' hm h rfl⟩

/-- The third Reidemeister move, for three strands of which the first passes over the other two
and the second over the third, or all the other way round. -/
theorem ofLayers_cross_cross_cross (x y z : S.Obj × ℤ) (over : Bool) :
    ∃ (h : IsPath [x, y, z] [([], cross x y over, [z]), ([y], cross x z over, []),
        ([], cross y z over, [x])] [z, y, x])
      (h' : IsPath [x, y, z] [([x], cross y z over, []), ([], cross x z over, [y]),
        ([z], cross x y over, [])] [z, y, x]),
      ofLayers _ h = ofLayers _ h' := by
  have hm : BraidedMove [(([] : List (S.Obj × ℤ)), cross x y over, [z]),
      ([y], cross x z over, []), ([], cross y z over, [x])]
      [([x], cross y z over, []), ([], cross x z over, [y]), ([z], cross x y over, [])] := by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z, over, rfl, rfl⟩))))))
  have h : IsPath [x, y, z] [([], cross x y over, [z]), ([y], cross x z over, []),
      ([], cross y z over, [x])] [z, y, x] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cross]
  exact ⟨h, isPath_of_braidedMove hm h, ofLayers_eq_of_braidedMove' hm h _⟩

/-- The zig-zag identities: a cup above a wire, followed by a cap on that wire and the lower leg
of the cup, is the straight wire; and so is a cup below the dual wire, followed by a cap on that
wire and the upper leg of the cup. -/
theorem ofLayers_cup_cap (x : S.Obj × ℤ) :
    (∃ (h : IsPath [x] [([], cup x, [x]), ([x], cap x, [])] [x])
        (h' : IsPath [x] ([] : List (BraidedLayer S)) [x]), ofLayers _ h = ofLayers _ h') ∧
      ∃ (h : IsPath [dualWire x] [([dualWire x], cup x, []), ([], cap x, [dualWire x])]
          [dualWire x])
        (h' : IsPath [dualWire x] ([] : List (BraidedLayer S)) [dualWire x]),
        ofLayers _ h = ofLayers _ h' := by
  have hm : BraidedMove [(([] : List (S.Obj × ℤ)), cup x, [x]), ([x], cap x, [])] [] :=
    Or.inr (Or.inl ⟨x, rfl, rfl⟩)
  have hm' : BraidedMove [([dualWire x], cup x, ([] : List (S.Obj × ℤ))),
      ([], cap x, [dualWire x])] [] :=
    Or.inr (Or.inr (Or.inl ⟨x, rfl, rfl⟩))
  have h : IsPath [x] [([], cup x, [x]), ([x], cap x, [])] [x] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
      cup]
  have h' : IsPath [dualWire x] [([dualWire x], cup x, []), ([], cap x, [dualWire x])]
      [dualWire x] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
      cup]
  exact ⟨⟨h, rfl, ofLayers_eq_of_braidedMove' hm h rfl⟩,
    ⟨h', rfl, ofLayers_eq_of_braidedMove' hm' h' rfl⟩⟩

/-- The zig-zag identities for an object variable `A` and its right dual `A*`, whose wires are
`(A, 0)` and `(A, 1)`: the coevaluation `I ⟶ A ⊗ A*` beside `A`, followed by `A` beside the
evaluation `A* ⊗ A ⟶ I`, is the identity of `A`; and `A*` beside the coevaluation, followed by
the evaluation beside `A*`, is the identity of `A*`. -/
theorem ofLayers_zigzag_rightDual (a : S.Obj) :
    (∃ (h : IsPath (var a).wires
          [([], cup (a, 0), (var a).wires), ((var a).wires, cap (a, 0), [])] (var a).wires)
        (h' : IsPath (var a).wires ([] : List (BraidedLayer S)) (var a).wires),
        ofLayers _ h = ofLayers _ h') ∧
      ∃ (h : IsPath (rightDual (var a)).wires
          [((rightDual (var a)).wires, cup (a, 0), []),
            ([], cap (a, 0), (rightDual (var a)).wires)] (rightDual (var a)).wires)
        (h' : IsPath (rightDual (var a)).wires ([] : List (BraidedLayer S))
          (rightDual (var a)).wires),
        ofLayers _ h = ofLayers _ h' :=
  ofLayers_cup_cap (a, 0)

/-- The zig-zag identity for an object variable `A` and its left dual `*A`, whose wire is
`(A, -1)`: `A` beside the coevaluation `I ⟶ *A ⊗ A`, followed by the evaluation `A ⊗ *A ⟶ I`
beside `A`, is the identity of `A`. -/
theorem ofLayers_zigzag_leftDual (a : S.Obj) :
    ∃ (h : IsPath (var a).wires
        [((var a).wires, cup (a, -1), []), ([], cap (a, -1), (var a).wires)] (var a).wires)
      (h' : IsPath (var a).wires ([] : List (BraidedLayer S)) (var a).wires),
      ofLayers _ h = ofLayers _ h' := by
  have hx : dualWire ((a, -1) : S.Obj × ℤ) = (a, 0) := by simp [dualWire]
  have h := (ofLayers_cup_cap ((a, -1) : S.Obj × ℤ)).2
  rw [hx] at h
  exact h

/-- A strand `z` that starts between the two legs of a cap leaves it across either leg, the
same strand passing over: the crossing turns through the cap. -/
theorem ofLayers_cross_cap (z x : S.Obj × ℤ) (over : Bool) :
    ∃ (h : IsPath [dualWire x, z, x] [([dualWire x], cross z x over, []), ([], cap x, [z])] [z])
      (h' : IsPath [dualWire x, z, x]
        [([], cross (dualWire x) z (!over), [x]), ([z], cap x, [])] [z]),
      ofLayers _ h = ofLayers _ h' := by
  have hm : BraidedMove [([dualWire x], cross z x over, ([] : List (S.Obj × ℤ))),
      ([], cap x, [z])] [([], cross (dualWire x) z (!over), [x]), ([z], cap x, [])] :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨z, x, over, rfl, rfl⟩)))
  have h : IsPath [dualWire x, z, x] [([dualWire x], cross z x over, []), ([], cap x, [z])]
      [z] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
      cross]
  exact ⟨h, isPath_of_braidedMove hm h, ofLayers_eq_of_braidedMove' hm h _⟩

/-- A strand `z` comes between the two legs of a cup across either leg, the same strand passing
over. -/
theorem ofLayers_cup_cross (z x : S.Obj × ℤ) (over : Bool) :
    ∃ (h : IsPath [z] [([z], cup x, []), ([], cross z x over, [dualWire x])]
        [x, z, dualWire x])
      (h' : IsPath [z] [([], cup x, [z]), ([x], cross (dualWire x) z (!over), [])]
        [x, z, dualWire x]),
      ofLayers _ h = ofLayers _ h' := by
  have hm : BraidedMove [([z], cup x, ([] : List (S.Obj × ℤ))),
      ([], cross z x over, [dualWire x])]
      [([], cup x, [z]), ([x], cross (dualWire x) z (!over), [])] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, x, over, rfl, rfl⟩))))
  have h : IsPath [z] [([z], cup x, []), ([], cross z x over, [dualWire x])]
      [x, z, dualWire x] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cup,
      cross]
  exact ⟨h, isPath_of_braidedMove hm h, ofLayers_eq_of_braidedMove' hm h _⟩

/-- Two pieces side by side, with the wires `m` between them, may be processed in either
order. -/
theorem ofLayers_interchange (g h : BraidedPiece S) (m : List (S.Obj × ℤ)) :
    ∃ (h₁ : IsPath (g.dom ++ m ++ h.dom) [([], g, m ++ h.dom), (g.cod ++ m, h, [])]
        (g.cod ++ m ++ h.cod))
      (h₂ : IsPath (g.dom ++ m ++ h.dom) [(g.dom ++ m, h, []), ([], g, m ++ h.cod)]
        (g.cod ++ m ++ h.cod)),
      ofLayers _ h₁ = ofLayers _ h₂ := by
  have hm : BraidedMove [(([] : List (S.Obj × ℤ)), g, m ++ h.dom), (g.cod ++ m, h, [])]
      [(g.dom ++ m, h, []), ([], g, m ++ h.cod)] :=
    Or.inl ⟨g, h, m, rfl, rfl⟩
  have h₁ : IsPath (g.dom ++ m ++ h.dom) [([], g, m ++ h.dom), (g.cod ++ m, h, [])]
      (g.cod ++ m ++ h.cod) := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod]
  exact ⟨h₁, isPath_of_braidedMove hm h₁, ofLayers_eq_of_braidedMove' hm h₁ _⟩

/-- A strand `z` slides over, or under, a box: crossing all the output wires of the box after
it is the same as crossing all its input wires before it. -/
theorem ofLayers_box_pass (z : S.Obj × ℤ) (f : S.Mor) (over : Bool) :
    ∃ (h : IsPath (z :: (S.dom f).wires)
        (([z], box f, []) :: pass z over [] (S.cod f).wires) ((S.cod f).wires ++ [z]))
      (h' : IsPath (z :: (S.dom f).wires)
        (pass z over [] (S.dom f).wires ++ [([], box f, [z])]) ((S.cod f).wires ++ [z])),
      ofLayers _ h = ofLayers _ h' := by
  have hm : BraidedMove (([z], box f, []) :: pass z over [] (S.cod f).wires)
      (pass z over [] (S.dom f).wires ++ [([], box f, [z])]) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, f, over, rfl, rfl⟩))))))
  have h : IsPath (z :: (S.dom f).wires)
      (([z], box f, []) :: pass z over [] (S.cod f).wires) ((S.cod f).wires ++ [z]) :=
    ⟨by simp [BraidedLayer.dom, BraidedPiece.dom, box], by
      simpa [BraidedLayer.cod, BraidedPiece.cod, box] using
        isPath_pass z over [] (S.cod f).wires⟩
  exact ⟨h, isPath_of_braidedMove hm h, ofLayers_eq_of_braidedMove' hm h _⟩

/-- One step of regular isotopy between two sequences of layers from `u` to `v` does not change
the diagram. -/
theorem ofLayers_eq_of_braidedStep {ls ls' : List (BraidedLayer S)} (hs : BraidedStep ls ls')
    {u v : List (S.Obj × ℤ)} (h : IsPath u ls v) (h' : IsPath u ls' v) :
    ofLayers _ h = ofLayers _ h' :=
  Quot.sound hs

/-- A strand on the left of a cap slides over it, or under it: crossing both legs of the cap is
the same as not crossing it.  This is not one of the moves: it follows from the rotation of a
crossing through the cap and the second Reidemeister move. -/
theorem ofLayers_pass_cap (z x : S.Obj × ℤ) (over : Bool) :
    ∃ (h : IsPath [z, dualWire x, x] [([], cross z (dualWire x) over, [x]),
        ([dualWire x], cross z x over, []), ([], cap x, [z])] [z])
      (h' : IsPath [z, dualWire x, x] [([z], cap x, [])] [z]),
      ofLayers _ h = ofLayers _ h' := by
  have h : IsPath [z, dualWire x, x] [([], cross z (dualWire x) over, [x]),
      ([dualWire x], cross z x over, []), ([], cap x, [z])] [z] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
      cross]
  have hmid : IsPath [z, dualWire x, x] [([], cross z (dualWire x) over, [x]),
      ([], cross (dualWire x) z (!over), [x]), ([z], cap x, [])] [z] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
      cross]
  have h' : IsPath [z, dualWire x, x] [([z], cap x, [])] [z] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap]
  have s1 : BraidedStep [(([] : List (S.Obj × ℤ)), cross z (dualWire x) over, [x]),
      ([dualWire x], cross z x over, []), ([], cap x, [z])]
      [([], cross z (dualWire x) over, [x]), ([], cross (dualWire x) z (!over), [x]),
        ([z], cap x, [])] :=
    ⟨[([], cross z (dualWire x) over, [x])], [], _, _, [], [],
      Or.inr (Or.inr (Or.inr (Or.inl ⟨z, x, over, rfl, rfl⟩))), by simp [whisker],
      by simp [whisker]⟩
  have s2 : BraidedStep [(([] : List (S.Obj × ℤ)), cross z (dualWire x) over, [x]),
      ([], cross (dualWire x) z (!over), [x]), ([z], cap x, [])] [([z], cap x, [])] :=
    ⟨[], [([z], cap x, [])], _, _, [], [x],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, dualWire x, over, rfl, rfl⟩))))),
      by simp [whisker], by simp⟩
  exact ⟨h, h', (ofLayers_eq_of_braidedStep s1 h hmid).trans
    (ofLayers_eq_of_braidedStep s2 hmid h')⟩

/-- A strand on the right of a cap slides over it, or under it, in the same way. -/
theorem ofLayers_cap_pass (z x : S.Obj × ℤ) (over : Bool) :
    ∃ (h : IsPath [dualWire x, x, z] [([dualWire x], cross x z over, []),
        ([], cross (dualWire x) z over, [x]), ([z], cap x, [])] [z])
      (h' : IsPath [dualWire x, x, z] [([], cap x, [z])] [z]),
      ofLayers _ h = ofLayers _ h' := by
  have h : IsPath [dualWire x, x, z] [([dualWire x], cross x z over, []),
      ([], cross (dualWire x) z over, [x]), ([z], cap x, [])] [z] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
      cross]
  have hmid : IsPath [dualWire x, x, z] [([dualWire x], cross x z over, []),
      ([dualWire x], cross z x (!over), []), ([], cap x, [z])] [z] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap,
      cross]
  have h' : IsPath [dualWire x, x, z] [([], cap x, [z])] [z] := by
    simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap]
  have s1 : BraidedStep [([dualWire x], cross x z over, ([] : List (S.Obj × ℤ))),
      ([dualWire x], cross z x (!over), []), ([], cap x, [z])]
      [([dualWire x], cross x z over, []), ([], cross (dualWire x) z over, [x]),
        ([z], cap x, [])] :=
    ⟨[([dualWire x], cross x z over, [])], [], _, _, [], [],
      Or.inr (Or.inr (Or.inr (Or.inl ⟨z, x, !over, rfl, rfl⟩))), by simp [whisker],
      by simp [whisker]⟩
  have s2 : BraidedStep [([dualWire x], cross x z over, ([] : List (S.Obj × ℤ))),
      ([dualWire x], cross z x (!over), []), ([], cap x, [z])] [([], cap x, [z])] :=
    ⟨[], [([], cap x, [z])], _, _, [dualWire x], [],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, z, over, rfl, rfl⟩))))),
      by simp [whisker], by simp⟩
  exact ⟨h, h', (ofLayers_eq_of_braidedStep s1 hmid h).symm.trans
    (ofLayers_eq_of_braidedStep s2 hmid h')⟩

/-! ### Composition and identity wires -/

/-- A step of regular isotopy stays one when further layers come before and after. -/
theorem braidedStep_append {ls ls' : List (BraidedLayer S)} (h : BraidedStep ls ls')
    (C D : List (BraidedLayer S)) : BraidedStep (C ++ ls ++ D) (C ++ ls' ++ D) := by
  obtain ⟨A, B, M, M', p, q, hm, rfl, rfl⟩ := h
  exact ⟨C ++ A, B ++ D, M, M', p, q, hm, by simp, by simp⟩

/-- A step of regular isotopy stays one when further identity wires are put on both sides of
every layer. -/
theorem braidedStep_map_whisker {ls ls' : List (BraidedLayer S)} (h : BraidedStep ls ls')
    (p q : List (S.Obj × ℤ)) : BraidedStep (ls.map (whisker p q)) (ls'.map (whisker p q)) := by
  obtain ⟨A, B, M, M', p', q', hm, rfl, rfl⟩ := h
  exact ⟨A.map (whisker p q), B.map (whisker p q), M, M', p ++ p', q' ++ q, hm,
    by simp [whisker, Function.comp_def], by simp [whisker, Function.comp_def]⟩

/-- The composite of two diagrams: the layers of the first followed by those of the second.
It does not depend on the sequences of layers chosen. -/
def comp {u v t : List (S.Obj × ℤ)} :
    BraidedDiagram S u v → BraidedDiagram S v t → BraidedDiagram S u t :=
  Quot.lift₂ (fun D E => ofLayers (D.1 ++ E.1) (isPath_append.2 ⟨v, D.2, E.2⟩))
    (fun D E E' h => Quot.sound (by simpa using braidedStep_append h D.1 []))
    (fun D D' E h => Quot.sound (by simpa using braidedStep_append h [] E.1))

/-- The diagram with the further identity wires `p` before and `q` after every layer.  It does
not depend on the sequence of layers chosen. -/
def whiskerDiagram (p q : List (S.Obj × ℤ)) {u v : List (S.Obj × ℤ)} :
    BraidedDiagram S u v → BraidedDiagram S (p ++ u ++ q) (p ++ v ++ q) :=
  Quot.lift (fun D => ofLayers (D.1.map (whisker p q)) (isPath_map_whisker p q D.2))
    (fun _ _ h => Quot.sound (braidedStep_map_whisker h p q))

/-- Equal sequences of layers give the same diagram. -/
theorem ofLayers_congr {u v : List (S.Obj × ℤ)} {ls ls' : List (BraidedLayer S)} (he : ls = ls')
    (h : IsPath u ls v) (h' : IsPath u ls' v) : ofLayers ls h = ofLayers ls' h' := by
  subst he
  rfl

/-- The composite of the diagrams of two sequences of layers is the diagram of the two
sequences put end to end. -/
theorem comp_ofLayers {u v t : List (S.Obj × ℤ)} {ls ls' : List (BraidedLayer S)}
    (h : IsPath u ls v) (h' : IsPath v ls' t) :
    comp (ofLayers ls h) (ofLayers ls' h') = ofLayers (ls ++ ls') (isPath_append.2 ⟨v, h, h'⟩) :=
  rfl

/-- Every diagram is the diagram of a sequence of layers. -/
theorem exists_eq_ofLayers {u v : List (S.Obj × ℤ)} (D : BraidedDiagram S u v) :
    ∃ (ls : List (BraidedLayer S)) (h : IsPath u ls v), D = ofLayers ls h := by
  induction D using Quot.inductionOn with
  | _ D => exact ⟨D.1, D.2, rfl⟩

/-- The diagram without layers is a unit for the composition, on both sides. -/
theorem comp_nil {u v : List (S.Obj × ℤ)} (D : BraidedDiagram S u v) :
    comp (ofLayers [] rfl) D = D ∧ comp D (ofLayers [] rfl) = D := by
  obtain ⟨ls, h, rfl⟩ := exists_eq_ofLayers D
  exact ⟨rfl, ofLayers_congr (List.append_nil ls) _ _⟩

/-- The composition of diagrams is associative. -/
theorem comp_assoc {u v t r : List (S.Obj × ℤ)} (D : BraidedDiagram S u v)
    (E : BraidedDiagram S v t) (F : BraidedDiagram S t r) :
    comp (comp D E) F = comp D (comp E F) := by
  obtain ⟨ls, h, rfl⟩ := exists_eq_ofLayers D
  obtain ⟨ls', h', rfl⟩ := exists_eq_ofLayers E
  obtain ⟨ls'', h'', rfl⟩ := exists_eq_ofLayers F
  exact ofLayers_congr (List.append_assoc ls ls' ls'') _ _

/-! ### Invariants of regular isotopy -/

/-- Whether a piece is a box. -/
def isBox : BraidedPiece S → Bool
  | .inl _ => true
  | _ => false

/-- The number of boxes of a sequence of layers. -/
def boxCount (ls : List (BraidedLayer S)) : ℕ :=
  ls.countP fun l => isBox l.2.1

/-- The sign of a crossing of two strands whose winding numbers add up to `k`: for two strands
that run the same way, `k` even, it is `1` when the first strand passes over and `-1` when it
passes under; for two strands that run opposite ways, `k` odd, it is the opposite. -/
def crossSign (over : Bool) (k : ℤ) : ℤ :=
  if xor over (decide (Even k)) then -1 else 1

/-- The sign of a piece: that of a crossing, and `0` for the other pieces. -/
def sign : BraidedPiece S → ℤ
  | .inr (.inr (.inr (x, y, over))) => crossSign over (x.2 + y.2)
  | _ => 0

/-- The sum of the signs of the crossings of a sequence of layers. -/
def crossingSum (ls : List (BraidedLayer S)) : ℤ :=
  (ls.map fun l => sign l.2.1).sum

/-- The writhe of a sequence of layers without boxes: the sum of the signs of its crossings.
It is set to `0` when there is a box. -/
def writhe (ls : List (BraidedLayer S)) : ℤ :=
  if boxCount ls = 0 then crossingSum ls else 0

theorem crossSign_eq (over : Bool) (k : ℤ) : crossSign over k = 1 ∨ crossSign over k = -1 := by
  unfold crossSign
  split_ifs <;> simp

theorem crossSign_not (over : Bool) (k : ℤ) : crossSign (!over) k = -crossSign over k := by
  by_cases h : Even k <;> cases over <;> simp [crossSign, h]

theorem crossSign_add_one (over : Bool) (k : ℤ) : crossSign over (k + 1) = -crossSign over k := by
  by_cases h : Even k <;> cases over <;> simp [crossSign, h]

theorem boxCount_append (ls ls' : List (BraidedLayer S)) :
    boxCount (ls ++ ls') = boxCount ls + boxCount ls' :=
  List.countP_append

theorem boxCount_map_whisker (p q : List (S.Obj × ℤ)) (ls : List (BraidedLayer S)) :
    boxCount (ls.map (whisker p q)) = boxCount ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp_all [boxCount, List.countP_cons, whisker]

theorem crossingSum_append (ls ls' : List (BraidedLayer S)) :
    crossingSum (ls ++ ls') = crossingSum ls + crossingSum ls' := by
  simp [crossingSum]

theorem crossingSum_map_whisker (p q : List (S.Obj × ℤ)) (ls : List (BraidedLayer S)) :
    crossingSum (ls.map (whisker p q)) = crossingSum ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp_all [crossingSum, whisker]

theorem boxCount_pass (z : S.Obj × ℤ) (over : Bool) (p ws : List (S.Obj × ℤ)) :
    boxCount (pass z over p ws) = 0 := by
  induction ws generalizing p with
  | nil => rfl
  | cons x ws ih => simp [pass, boxCount, isBox, cross, ← ih (p ++ [x])]

/-- A local move keeps the number of boxes. -/
theorem boxCount_eq_of_braidedMove {M M' : List (BraidedLayer S)} (hm : BraidedMove M M') :
    boxCount M = boxCount M' := by
  rcases hm with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
    ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ |
    ⟨z, f, over, rfl, rfl⟩
  · simp [boxCount, List.countP_cons, add_comm]
  · simp [boxCount, isBox, cap, cup]
  · simp [boxCount, isBox, cap, cup]
  · simp [boxCount, isBox, cap, cross]
  · simp [boxCount, isBox, cup, cross]
  · simp [boxCount, isBox, cross]
  · simp [boxCount, isBox, cross]
  · have h1 : boxCount (([z], box f, []) :: pass z over [] (S.cod f).wires) =
        boxCount (pass z over [] (S.cod f).wires) + 1 := by
      simp [boxCount, isBox, box]
    rw [h1, boxCount_append, boxCount_pass, boxCount_pass]
    rfl

/-- A local move between sequences of layers without boxes keeps the sum of the signs of the
crossings. -/
theorem crossingSum_eq_of_braidedMove {M M' : List (BraidedLayer S)} (hm : BraidedMove M M')
    (hb : boxCount M = 0) : crossingSum M = crossingSum M' := by
  rcases hm with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
    ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ |
    ⟨z, f, over, rfl, rfl⟩
  · simp [crossingSum, add_comm]
  · simp [crossingSum, sign, cap, cup]
  · simp [crossingSum, sign, cap, cup]
  · simp only [crossingSum, sign, cap, cross, dualWire, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [show x.2 + 1 + z.2 = z.2 + x.2 + 1 by ring, crossSign_add_one, crossSign_not, neg_neg]
  · simp only [crossingSum, sign, cup, cross, dualWire, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, zero_add]
    rw [show x.2 + 1 + z.2 = z.2 + x.2 + 1 by ring, crossSign_add_one, crossSign_not, neg_neg]
  · simp only [crossingSum, sign, cross, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [add_comm y.2, crossSign_not, add_neg_cancel]
  · simp [crossingSum, sign, cross]
    ring
  · simp [boxCount, isBox, box] at hb

/-- The number of boxes is an invariant of regular isotopy. -/
theorem boxCount_eq_of_braidedStep {ls ls' : List (BraidedLayer S)} (h : BraidedStep ls ls') :
    boxCount ls = boxCount ls' := by
  obtain ⟨A, B, M, M', p, q, hm, rfl, rfl⟩ := h
  simp only [boxCount_append, boxCount_map_whisker, boxCount_eq_of_braidedMove hm]

/-- The writhe is an invariant of regular isotopy. -/
theorem writhe_eq_of_braidedStep {ls ls' : List (BraidedLayer S)} (h : BraidedStep ls ls') :
    writhe ls = writhe ls' := by
  have hb := boxCount_eq_of_braidedStep h
  obtain ⟨A, B, M, M', p, q, hm, rfl, rfl⟩ := h
  unfold writhe
  rw [← hb]
  split_ifs with h0
  · simp only [boxCount_append, boxCount_map_whisker] at h0
    simp only [crossingSum_append, crossingSum_map_whisker,
      crossingSum_eq_of_braidedMove hm (by omega)]
  · rfl

/-- The number of boxes of a diagram. -/
def boxCountOf {u v : List (S.Obj × ℤ)} : BraidedDiagram S u v → ℕ :=
  Quot.lift (fun D => boxCount D.1) fun _ _ h => boxCount_eq_of_braidedStep h

/-- The writhe of a diagram. -/
def writheOf {u v : List (S.Obj × ℤ)} : BraidedDiagram S u v → ℤ :=
  Quot.lift (fun D => writhe D.1) fun _ _ h => writhe_eq_of_braidedStep h

/-- The writhe of a crossing is its sign, `1` or `-1`. -/
theorem writhe_cross (x y : S.Obj × ℤ) (over : Bool) (p q : List (S.Obj × ℤ)) :
    writhe [(p, cross x y over, q)] = crossSign over (x.2 + y.2) := by
  simp [writhe, boxCount, isBox, crossingSum, sign, cross]

/-- The two crossings of two wires are different diagrams: regular isotopy remembers which
strand passes over. -/
theorem ofLayers_cross_ne (x y : S.Obj × ℤ) :
    ∃ (h : IsPath [x, y] [([], cross x y true, [])] [y, x])
      (h' : IsPath [x, y] [([], cross x y false, [])] [y, x]),
      ofLayers _ h ≠ ofLayers _ h' := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun he => ?_⟩
  have hw : writhe [(([] : List (S.Obj × ℤ)), cross x y true, ([] : List (S.Obj × ℤ)))] =
      writhe [(([] : List (S.Obj × ℤ)), cross x y false, ([] : List (S.Obj × ℤ)))] :=
    congrArg writheOf he
  rw [writhe_cross, writhe_cross, ← Bool.not_true, crossSign_not] at hw
  rcases crossSign_eq true (x.2 + y.2) with h1 | h1 <;> omega

/-- The square of a crossing, in which each of the two strands passes over the other once, is
not the diagram of two straight wires: the language is braided and not symmetric. -/
theorem ofLayers_cross_cross_ne (x y : S.Obj × ℤ) (over : Bool) :
    ∃ (h : IsPath [x, y] [([], cross x y over, []), ([], cross y x over, [])] [x, y])
      (h' : IsPath [x, y] ([] : List (BraidedLayer S)) [x, y]),
      ofLayers _ h ≠ ofLayers _ h' := by
  refine ⟨⟨rfl, rfl, rfl⟩, rfl, fun he => ?_⟩
  have hw : writhe [(([] : List (S.Obj × ℤ)), cross x y over, ([] : List (S.Obj × ℤ))),
      ([], cross y x over, [])] = writhe [] :=
    congrArg writheOf he
  have h1 : writhe [(([] : List (S.Obj × ℤ)), cross x y over, ([] : List (S.Obj × ℤ))),
      ([], cross y x over, [])] = crossSign over (x.2 + y.2) + crossSign over (x.2 + y.2) := by
    simp [writhe, boxCount, isBox, crossingSum, sign, cross, add_comm y.2]
  have h2 : writhe ([] : List (BraidedLayer S)) = 0 := rfl
  rw [h1, h2] at hw
  rcases crossSign_eq over (x.2 + y.2) with h3 | h3 <;> omega

/-- Pushing a crossing through a cap keeps the same strand over: the diagram in which the other
strand passes over is a different one. -/
theorem ofLayers_cross_cap_ne (z x : S.Obj × ℤ) (over : Bool) :
    ∃ (h : IsPath [dualWire x, z, x] [([dualWire x], cross z x over, []), ([], cap x, [z])] [z])
      (h' : IsPath [dualWire x, z, x]
        [([], cross (dualWire x) z over, [x]), ([z], cap x, [])] [z]),
      ofLayers _ h ≠ ofLayers _ h' := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun he => ?_⟩
  have hw : writhe [([dualWire x], cross z x over, ([] : List (S.Obj × ℤ))), ([], cap x, [z])] =
      writhe [(([] : List (S.Obj × ℤ)), cross (dualWire x) z over, [x]), ([z], cap x, [])] :=
    congrArg writheOf he
  have h1 : writhe [([dualWire x], cross z x over, ([] : List (S.Obj × ℤ))),
      ([], cap x, [z])] = crossSign over (z.2 + x.2) := by
    simp [writhe, boxCount, isBox, crossingSum, sign, cross, cap]
  have h2 : writhe [(([] : List (S.Obj × ℤ)), cross (dualWire x) z over, [x]),
      ([z], cap x, [])] = -crossSign over (z.2 + x.2) := by
    rw [← crossSign_add_one, show z.2 + x.2 + 1 = x.2 + 1 + z.2 by ring]
    simp [writhe, boxCount, isBox, crossingSum, sign, cross, cap, dualWire]
  rw [h1, h2] at hw
  rcases crossSign_eq over (z.2 + x.2) with h3 | h3 <;> omega

/-- The third Reidemeister move needs the same strand on top throughout: with the other strand
over at one crossing of one side, the two sides are different diagrams. -/
theorem ofLayers_cross_cross_cross_ne (x y z : S.Obj × ℤ) (over : Bool) :
    ∃ (h : IsPath [x, y, z] [([], cross x y over, [z]), ([y], cross x z over, []),
        ([], cross y z (!over), [x])] [z, y, x])
      (h' : IsPath [x, y, z] [([x], cross y z over, []), ([], cross x z over, [y]),
        ([z], cross x y over, [])] [z, y, x]),
      ofLayers _ h ≠ ofLayers _ h' := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, fun he => ?_⟩
  have hw : writhe [(([] : List (S.Obj × ℤ)), cross x y over, [z]), ([y], cross x z over, []),
      ([], cross y z (!over), [x])] = writhe [([x], cross y z over, ([] : List (S.Obj × ℤ))),
      ([], cross x z over, [y]), ([z], cross x y over, [])] :=
    congrArg writheOf he
  have h1 : writhe [(([] : List (S.Obj × ℤ)), cross x y over, [z]), ([y], cross x z over, []),
      ([], cross y z (!over), [x])] = crossSign over (x.2 + y.2) + crossSign over (x.2 + z.2) -
        crossSign over (y.2 + z.2) := by
    rw [sub_eq_add_neg, ← crossSign_not]
    simp [writhe, boxCount, isBox, crossingSum, sign, cross, add_assoc]
  have h2 : writhe [([x], cross y z over, ([] : List (S.Obj × ℤ))), ([], cross x z over, [y]),
      ([z], cross x y over, [])] = crossSign over (y.2 + z.2) + crossSign over (x.2 + z.2) +
        crossSign over (x.2 + y.2) := by
    simp [writhe, boxCount, isBox, crossingSum, sign, cross, add_assoc]
  rw [h1, h2] at hw
  rcases crossSign_eq over (y.2 + z.2) with h3 | h3 <;> omega

/-- A wire with two kinks, one turning counterclockwise and one turning clockwise, is a diagram
from the word `(a, 0)` to itself. -/
theorem isPath_kink_kink (a : S.Obj) (over over' : Bool) :
    IsPath [(a, 0)] [([(a, 0)], cup (a, 1), []), ([], cross (a, 0) (a, 1) over, [(a, 2)]),
      ([], cap (a, 0), [(a, 2)]), ([], cup (a, 0), [(a, 2)]),
      ([(a, 0)], cross (a, 1) (a, 2) over', []), ([(a, 0)], cap (a, 1), [])] [(a, 0)] := by
  simp [IsPath, BraidedLayer.dom, BraidedLayer.cod, BraidedPiece.dom, BraidedPiece.cod, cap, cup,
    cross, dualWire]

/-- The first Reidemeister move does not hold: a wire with two kinks whose crossings have the
same sign is not the straight wire, although the winding number comes back to its value.  One
kink alone changes the winding number by `2`, so only pairs of kinks can be compared with the
straight wire; these two turn opposite ways and have the same sign, and do not cancel. -/
theorem ofLayers_kink_kink_ne (a : S.Obj) (over : Bool) :
    ∃ (h : IsPath [(a, 0)] [([(a, 0)], cup (a, 1), []), ([], cross (a, 0) (a, 1) over, [(a, 2)]),
        ([], cap (a, 0), [(a, 2)]), ([], cup (a, 0), [(a, 2)]),
        ([(a, 0)], cross (a, 1) (a, 2) over, []), ([(a, 0)], cap (a, 1), [])] [(a, 0)])
      (h' : IsPath [(a, 0)] ([] : List (BraidedLayer S)) [(a, 0)]),
      ofLayers _ h ≠ ofLayers _ h' := by
  refine ⟨isPath_kink_kink a over over, rfl, fun he => ?_⟩
  have hw : writhe [([(a, 0)], cup (a, 1), ([] : List (S.Obj × ℤ))),
      ([], cross (a, 0) (a, 1) over, [(a, 2)]), ([], cap (a, 0), [(a, 2)]),
      ([], cup (a, 0), [(a, 2)]), ([(a, 0)], cross (a, 1) (a, 2) over, []),
      ([(a, 0)], cap (a, 1), [])] = writhe [] :=
    congrArg writheOf he
  have h1 : writhe [([(a, 0)], cup (a, 1), ([] : List (S.Obj × ℤ))),
      ([], cross (a, 0) (a, 1) over, [(a, 2)]), ([], cap (a, 0), [(a, 2)]),
      ([], cup (a, 0), [(a, 2)]), ([(a, 0)], cross (a, 1) (a, 2) over, []),
      ([(a, 0)], cap (a, 1), [])] = crossSign over 1 + crossSign over (1 + 1 + 1) := by
    simp [writhe, boxCount, isBox, crossingSum, sign, cross, cap, cup]
  have h2 : writhe ([] : List (BraidedLayer S)) = 0 := rfl
  rw [h1, h2, crossSign_add_one, crossSign_add_one, neg_neg] at hw
  rcases crossSign_eq over 1 with h3 | h3 <;> omega

/-- Two sequences of layers with different numbers of boxes are different diagrams; so a box
is not the identity. -/
theorem ofLayers_ne_of_boxCount_ne {ls ls' : List (BraidedLayer S)} {u v : List (S.Obj × ℤ)}
    (h : IsPath u ls v) (h' : IsPath u ls' v) (hne : boxCount ls ≠ boxCount ls') :
    ofLayers _ h ≠ ofLayers _ h' :=
  fun he => hne (congrArg boxCountOf he)

/-- A crossing of two wires is invertible for the composition: its inverse is the crossing back
with the same strand over. -/
theorem comp_cross_cross (x y : S.Obj × ℤ) (over : Bool) :
    comp (ofLayers [([], cross x y over, [])] ⟨rfl, rfl⟩ : BraidedDiagram S [x, y] [y, x])
      (ofLayers [([], cross y x (!over), [])] ⟨rfl, rfl⟩ : BraidedDiagram S [y, x] [x, y]) =
      ofLayers [] rfl := by
  obtain ⟨h, h', he⟩ := ofLayers_cross_cross x y over
  exact he

/-- A crossing composed with itself, in which each strand passes over the other once, is not
the identity. -/
theorem comp_cross_cross_ne (x y : S.Obj × ℤ) (over : Bool) :
    comp (ofLayers [([], cross x y over, [])] ⟨rfl, rfl⟩ : BraidedDiagram S [x, y] [y, x])
      (ofLayers [([], cross y x over, [])] ⟨rfl, rfl⟩ : BraidedDiagram S [y, x] [x, y]) ≠
      ofLayers [] rfl := by
  obtain ⟨h, h', hne⟩ := ofLayers_cross_cross_ne x y over
  exact hne

end Autonomous.BraidedDiagramSanity
