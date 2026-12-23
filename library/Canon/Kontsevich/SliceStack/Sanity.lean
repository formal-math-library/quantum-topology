/-
Tests for the product of the spaces of diagrams on two slices of a knot.
-/
import Canon.Kontsevich.SliceStack
import Canon.Lemmas.Kontsevich.Slice.Separate
import Canon.Lemmas.Kontsevich.Slice.RoundPieces
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Jacobi.Product

/-!
# Tests for the product of two slices of a knot

For a Morse knot and heights `a < b < c` between its least and its greatest height the arcs of
the two smaller slices make up the slice `K^{[a,c]}`, and the product
`Kontsevich.SliceSpace.stack` puts two diagrams together. The pieces of the arcs of the round
unknot and values of the product on its slices are computed.
-/

noncomputable section

namespace Kontsevich

namespace SliceStackSanity

open scoped Manifold

open Jacobi Jacobi.TangleDiagram Jacobi.SmallDiagram

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {a b c : ℝ}

/-! ### The product of a Morse knot -/

/-- For a Morse knot and heights `a < b < c` between its least and its greatest height, the
pieces present the slice `K^{[a,c]}` as a concatenation of the slices `K^{[a,b]}` and
`K^{[b,c]}`: every arc of the two smaller slices is a piece of exactly one component of
`K^{[a,c]}`, and the pieces of a component come in turn from the two slices. -/
theorem pieces_isConcatenation (hK : K.IsMorse) (ha : ∃ s, K.height 0 s ≤ a) (hab : a < b)
    (hbc : b < c) (hc : ∃ s, c ≤ K.height 0 s) :
    IsConcatenation (SliceSpace.kind K a b) (SliceSpace.kind K b c) (SliceSpace.kind K a c)
      (SliceSpace.stack.pieces K a b c) :=
  isConcatenation_pieces hK ha hab hbc hc

/-- The value of the product on two diagrams, for a Morse knot and heights `a < b < c` between
its least and its greatest height: the class of the diagram whose graph is the disjoint union of
the two graphs and whose legs on an arc of `K^{[a,c]}` are the legs of the two diagrams on the
pieces of the arc, piece after piece. -/
theorem stack_of_of (hK : K.IsMorse) (ha : ∃ s, K.height 0 s ≤ a) (hab : a < b) (hbc : b < c)
    (hc : ∃ s, c ≤ K.height 0 s) (D : TangleDiagram (SliceSpace.Site K a b))
    (E : TangleDiagram (SliceSpace.Site K b c)) :
    SliceSpace.stack K a b c (SliceSpace.of K a b D) (SliceSpace.of K b c E) =
      SliceSpace.of K a c ((D.beside E).join (SliceSpace.stack.pieces K a b c)
        (pieces_isConcatenation hK ha hab hbc hc).toIsCutting) := by
  have h := pieces_isConcatenation hK ha hab hbc hc
  change SliceSpace.stack.onTangles K a b c (TangleSpace.of ℂ _ D) (TangleSpace.of ℂ _ E) = _
  unfold SliceSpace.stack.onTangles
  rw [dif_pos h]
  change SliceSpace.mk K a c (TangleSpace.compose ℂ _ _ _ _ h _ _) = _
  rw [TangleSpace.compose_of_of]
  rfl

/-- The product of the empty diagrams is the empty diagram. -/
theorem stack_empty_empty (hK : K.IsMorse) (ha : ∃ s, K.height 0 s ≤ a) (hab : a < b)
    (hbc : b < c) (hc : ∃ s, c ≤ K.height 0 s) :
    SliceSpace.stack K a b c (SliceSpace.of K a b (TangleDiagram.empty _))
        (SliceSpace.of K b c (TangleDiagram.empty _)) =
      SliceSpace.of K a c (TangleDiagram.empty _) := by
  rw [stack_of_of hK ha hab hbc hc]
  refine SliceSpace.of_eq_of_iso (Iso.of_pair (Equiv.sumEmpty Empty Empty).symm
    (Equiv.sumEmpty Empty Empty).symm (fun x => ?_) fun s => ?_)
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · exact l.elim
  · refine SiteKind.SameLegs.of_eq _ ?_
    rw [show (TangleDiagram.empty (SliceSpace.Site K a c)).legs s = [] from rfl, List.map_nil]
    exact List.eq_nil_iff_forall_not_mem.2 fun l => by rcases l with l | l <;> exact l.elim

/-- The product is not the zero map. -/
theorem stack_ne_zero (hK : K.IsMorse) (ha : ∃ s, K.height 0 s ≤ a) (hab : a < b) (hbc : b < c)
    (hc : ∃ s, c ≤ K.height 0 s) : SliceSpace.stack K a b c ≠ 0 := fun h => by
  have h1 := stack_empty_empty hK ha hab hbc hc
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply] at h1
  exact SliceSpace.of_empty_ne_zero h1.symm

/-! ### The pieces of the arcs of the round unknot -/

/-- The rising arc of a slice of the upper half of the round unknot, below its top, is made of
the rising arc of the lower slice followed by the rising arc of the upper slice. -/
theorem pieces_roundUp (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    SliceSpace.stack.pieces roundUnknot a b c
        (roundUp (by linarith) (by linarith) (hab.trans hbc)) =
      [Sum.inl (roundUp (by linarith) (by linarith) hab),
        Sum.inr (roundUp (by linarith) (by linarith) hbc)] :=
  Kontsevich.pieces_roundUp h0 hab hbc hc

/-- The falling arc of a slice of the upper half of the round unknot, below its top, is made of
the falling arc of the upper slice followed by the falling arc of the lower slice. -/
theorem pieces_roundDown (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    SliceSpace.stack.pieces roundUnknot a b c (roundDown (by linarith) hc (hab.trans hbc)) =
      [Sum.inr (roundDown (by linarith) hc hbc),
        Sum.inl (roundDown (by linarith) (by linarith) hab)] :=
  Kontsevich.pieces_roundDown h0 hab hbc hc

/-- The arc of a slice of the upper half of the round unknot that runs over the top of the
circle is made of the rising arc of the lower slice, the arc of the upper slice over the top,
and the falling arc of the lower slice. -/
theorem pieces_roundUp_top (h0 : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    SliceSpace.stack.pieces roundUnknot a b 1
        (roundUp (by linarith) (by linarith) (hab.trans hb)) =
      [Sum.inl (roundUp (by linarith) (by linarith) hab), Sum.inr (roundUp (by linarith) hb hb),
        Sum.inl (roundDown (by linarith) hb hab)] :=
  Kontsevich.pieces_roundUp_top h0 hab hb

/-! ### Values of the product on the round unknot -/

/-- The legs of the ladder on a component. -/
theorem mem_ladderLegs {S : Type} [DecidableEq S] {s t r : S} {x : Fin 2 ⊕ Fin 2}
    (hx : x ∈ (if r = s then [(Sum.inl 0 : Fin 2 ⊕ Fin 2), Sum.inr 0] else []) ++
      (if r = t then [(Sum.inr 1 : Fin 2 ⊕ Fin 2), Sum.inl 1] else [])) :
    (r = s ∧ (x = Sum.inl 0 ∨ x = Sum.inr 0)) ∨ (r = t ∧ (x = Sum.inr 1 ∨ x = Sum.inl 1)) := by
  rcases List.mem_append.1 hx with h | h
  · by_cases hr : r = s
    · rw [if_pos hr] at h
      exact Or.inl ⟨hr, by simpa using h⟩
    · rw [if_neg hr] at h
      exact absurd h List.not_mem_nil
  · by_cases hr : r = t
    · rw [if_pos hr] at h
      exact Or.inr ⟨hr, by simpa using h⟩
    · rw [if_neg hr] at h
      exact absurd h List.not_mem_nil

/-- The ladder: the diagram with two chords that join the components `s` and `t` of a skeleton,
the first chord with the ends `inl 0` on `s` and `inl 1` on `t`, the second with the ends
`inr 0` on `s` and `inr 1` on `t`. Along `s` the end of the first chord comes before the end of
the second; along `t` the end of the second chord comes before the end of the first. -/
def ladder {S : Type} [DecidableEq S] (s t : S) : TangleDiagram S where
  V := Empty ⊕ Empty
  L := Fin 2 ⊕ Fin 2
  graph := chordGraph.sum chordGraph
  legs r := (if r = s then [Sum.inl 0, Sum.inr 0] else []) ++
    (if r = t then [Sum.inr 1, Sum.inl 1] else [])
  legs_nodup r := by split_ifs <;> decide
  legs_disjoint r r' hrr' := by
    intro x hx hx'
    rcases mem_ladderLegs hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_ladderLegs hx' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hrr' (h1.trans h3.symm)
    · rcases h2 with rfl | rfl <;> rcases h4 with h4 | h4 <;> cases h4
    · rcases h2 with rfl | rfl <;> rcases h4 with h4 | h4 <;> cases h4
    · exact hrr' (h1.trans h3.symm)
  legs_cover l := by
    rcases l with l | l <;> fin_cases l
    · exact ⟨s, by simp⟩
    · exact ⟨t, by simp⟩
    · exact ⟨s, by simp⟩
    · exact ⟨t, by simp⟩
  linked_leg v := by rcases v with v | v <;> exact v.elim

/-- The legs of the ladder on its first component. -/
theorem ladder_legs_left {S : Type} [DecidableEq S] {s t : S} (hst : s ≠ t) :
    (ladder s t).legs s = [Sum.inl 0, Sum.inr 0] := by
  change (if s = s then [(Sum.inl 0 : Fin 2 ⊕ Fin 2), Sum.inr 0] else []) ++
    (if s = t then [(Sum.inr 1 : Fin 2 ⊕ Fin 2), Sum.inl 1] else []) = _
  rw [if_pos rfl, if_neg hst]
  rfl

/-- The legs of the ladder on its second component. -/
theorem ladder_legs_right {S : Type} [DecidableEq S] {s t : S} (hst : s ≠ t) :
    (ladder s t).legs t = [Sum.inr 1, Sum.inl 1] := by
  change (if t = s then [(Sum.inl 0 : Fin 2 ⊕ Fin 2), Sum.inr 0] else []) ++
    (if t = t then [(Sum.inr 1 : Fin 2 ⊕ Fin 2), Sum.inl 1] else []) = _
  rw [if_neg (Ne.symm hst), if_pos rfl]
  rfl

/-- The leg of the chord between two different components on the first of them. -/
theorem strandChord_legs_left {S : Type} [DecidableEq S] {s t : S} (hst : s ≠ t) :
    (strandChord s t).legs s = [(0 : Fin 2)] := by
  change (if s = s then [(0 : Fin 2)] else []) ++ (if s = t then [(1 : Fin 2)] else []) = _
  rw [if_pos rfl, if_neg hst]
  rfl

/-- The leg of the chord between two different components on the second of them. -/
theorem strandChord_legs_right {S : Type} [DecidableEq S] {s t : S} (hst : s ≠ t) :
    (strandChord s t).legs t = [(1 : Fin 2)] := by
  change (if t = s then [(0 : Fin 2)] else []) ++ (if t = t then [(1 : Fin 2)] else []) = _
  rw [if_neg (Ne.symm hst), if_pos rfl]
  rfl

/-- The product of the chords across two slices of the round unknot that follow each other, on
its upper half: the ladder on the two arcs of the union. On the rising arc the end of the lower
chord comes first, on the falling arc the end of the upper chord. -/
theorem stack_chord_chord [DecidableEq (SliceSpace.Site roundUnknot a b)]
    [DecidableEq (SliceSpace.Site roundUnknot b c)] [DecidableEq (SliceSpace.Site roundUnknot a c)]
    (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    SliceSpace.stack roundUnknot a b c
        (SliceSpace.of roundUnknot a b (strandChord
          (roundUp (by linarith) (by linarith) hab) (roundDown (by linarith) (by linarith) hab)))
        (SliceSpace.of roundUnknot b c (strandChord
          (roundUp (by linarith) (by linarith) hbc) (roundDown (by linarith) hc hbc))) =
      SliceSpace.of roundUnknot a c (ladder
        (roundUp (by linarith) (by linarith) (hab.trans hbc))
        (roundDown (by linarith) hc (hab.trans hbc))) := by
  have hne₁ := roundUp_ne_roundDown (a := a) (b := b) (by linarith) hab (by linarith)
  have hne₂ := roundUp_ne_roundDown (a := b) (b := c) (by linarith) hbc hc
  have hne := roundUp_ne_roundDown (a := a) (b := c) (by linarith) (hab.trans hbc) hc
  rw [stack_of_of isMorse_roundUnknot (exists_height_roundUnknot_le h0) hab hbc
    (exists_le_height_roundUnknot hc.le)]
  refine SliceSpace.of_eq_of_iso (Iso.of_same rfl (fun r => ?_) _ _ _ _ _ _ _ _)
  rcases eq_roundUp_or_eq_roundDown (a := a) (b := c) (by linarith) (hab.trans hbc) hc r
    with rfl | rfl
  · refine Eq.trans ?_ (ladder_legs_left hne).symm
    change (SliceSpace.stack.pieces roundUnknot a b c _).flatMap _ = _
    rw [Kontsevich.pieces_roundUp h0 hab hbc hc, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, legs_beside_left, legs_beside_right, strandChord_legs_left hne₁,
      strandChord_legs_left hne₂]
    rfl
  · refine Eq.trans ?_ (ladder_legs_right hne).symm
    change (SliceSpace.stack.pieces roundUnknot a b c _).flatMap _ = _
    rw [Kontsevich.pieces_roundDown h0 hab hbc hc, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, legs_beside_left, legs_beside_right, strandChord_legs_right hne₁,
      strandChord_legs_right hne₂]
    rfl

/-- The ladder on two different arcs of a slice is not zero. -/
theorem of_ladder_ne_zero [DecidableEq (SliceSpace.Site K a b)] {s t : SliceSpace.Site K a b}
    (hst : s ≠ t) : SliceSpace.of K a b (ladder s t) ≠ 0 := by
  have key₁ : ∀ x y : Fin 2 ⊕ Fin 2, (chordGraph.sum chordGraph).pair (Sum.inr x) = Sum.inr y →
      ¬ ((x = Sum.inl 0 ∨ x = Sum.inr 0) ∧ (y = Sum.inl 0 ∨ y = Sum.inr 0)) := by
    decide
  have key₂ : ∀ x y : Fin 2 ⊕ Fin 2, (chordGraph.sum chordGraph).pair (Sum.inr x) = Sum.inr y →
      ¬ ((x = Sum.inr 1 ∨ x = Sum.inl 1) ∧ (y = Sum.inr 1 ∨ y = Sum.inl 1)) := by
    decide
  refine SliceSpace.of_ne_zero_of_across (inferInstanceAs (IsEmpty (Empty ⊕ Empty)))
    fun r p hp q hq hpq => ?_
  rcases mem_ladderLegs hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases mem_ladderLegs hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact key₁ p q hpq ⟨h2, h4⟩
  · exact hst (h1.symm.trans h3)
  · exact hst (h3.symm.trans h1)
  · exact key₂ p q hpq ⟨h2, h4⟩

/-- The product of the chords across two slices of the round unknot that follow each other is
not zero. -/
theorem stack_chord_chord_ne_zero [DecidableEq (SliceSpace.Site roundUnknot a b)]
    [DecidableEq (SliceSpace.Site roundUnknot b c)] (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c < 1) :
    SliceSpace.stack roundUnknot a b c
        (SliceSpace.of roundUnknot a b (strandChord
          (roundUp (by linarith) (by linarith) hab) (roundDown (by linarith) (by linarith) hab)))
        (SliceSpace.of roundUnknot b c (strandChord
          (roundUp (by linarith) (by linarith) hbc) (roundDown (by linarith) hc hbc))) ≠ 0 := by
  classical
  rw [stack_chord_chord h0 hab hbc hc]
  exact of_ladder_ne_zero (roundUp_ne_roundDown (by linarith) (hab.trans hbc) hc)

/-- Under the top of the round unknot the chord across a slice is not zero in the space of the
slice, but its product with the empty diagram on the slice above, up to the top, is zero: in the
union of the two slices the two arcs are joined over the top into one arc, on which the chord
is isolated. -/
theorem stack_chord_empty_top [DecidableEq (SliceSpace.Site roundUnknot a b)] (h0 : 0 ≤ a)
    (hab : a < b) (hb : b < 1) :
    SliceSpace.stack roundUnknot a b 1
        (SliceSpace.of roundUnknot a b (strandChord
          (roundUp (by linarith) (by linarith) hab) (roundDown (by linarith) hb hab)))
        (SliceSpace.of roundUnknot b 1 (TangleDiagram.empty _)) = 0 := by
  have hne := roundUp_ne_roundDown (a := a) (b := b) (by linarith) hab hb
  rw [stack_of_of isMorse_roundUnknot (exists_height_roundUnknot_le h0) hab hb
    (exists_le_height_roundUnknot le_rfl)]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_,
    ⟨roundUp (by linarith) (by linarith) (hab.trans hb), [], [], [], Sum.inl (0 : Fin 2),
      Sum.inl (1 : Fin 2), ?_, rfl, fun _ hx => absurd hx List.not_mem_nil⟩, rfl⟩)
  change (SliceSpace.stack.pieces roundUnknot a b 1 _).flatMap _ = _
  rw [Kontsevich.pieces_roundUp_top h0 hab hb, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_cons, List.flatMap_nil, legs_beside_left, legs_beside_right, legs_beside_left,
    strandChord_legs_left hne, strandChord_legs_right hne]
  rfl

end SliceStackSanity

end Kontsevich

end
