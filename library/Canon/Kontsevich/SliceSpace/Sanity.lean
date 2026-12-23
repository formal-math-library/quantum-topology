/-
Tests for the space of diagrams on a slice of a knot.
-/
import Canon.Kontsevich.SliceSpace
import Canon.Lemmas.Kontsevich.Slice.Separate
import Canon.Lemmas.Kontsevich.Slice.Round
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Jacobi.Product

/-!
# Tests for the diagrams on a slice of a knot

The relations of the space `Kontsevich.SliceSpace K a b` (isolated chords, STU, AS), diagrams
with and without an isolated chord, diagrams that are not zero in the space, and the slices of
the round unknot with their arcs.
-/

noncomputable section

namespace Kontsevich

namespace SliceSpaceSanity

open scoped Manifold

open Jacobi Jacobi.TangleDiagram Jacobi.SmallDiagram

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {a b c : ℝ}

/-! ### The relations -/

/-- A diagram with an isolated chord is zero in the space of a slice. -/
theorem of_eq_zero_of_hasIsolatedChord (D : TangleDiagram (SliceSpace.Site K a b))
    (h : SliceSpace.HasIsolatedChord D) : SliceSpace.of K a b D = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨D, h, rfl⟩)

/-- The picture of the source: a diagram in which an edge joins two legs that are neighbours on
an arc of the slice is zero. -/
theorem of_eq_zero_of_adjacent (D : TangleDiagram (SliceSpace.Site K a b))
    {s : SliceSpace.Site K a b} {l₁ l₂ : List D.L} {p q : D.L} (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (hpq : D.graph.pair (Sum.inr p) = Sum.inr q) : SliceSpace.of K a b D = 0 :=
  of_eq_zero_of_hasIsolatedChord D
    ⟨s, l₁, [], l₂, p, q, hl, hpq, fun _ hx => absurd hx List.not_mem_nil⟩

/-- A chord around a closed group of legs is isolated as well: an edge joining the legs `p` and
`q` of an arc, when the legs between them are joined through the graph only among themselves. -/
theorem of_eq_zero_of_closed (D : TangleDiagram (SliceSpace.Site K a b)) {s : SliceSpace.Site K a b}
    {l₁ u l₂ : List D.L} {p q : D.L} (hl : D.legs s = l₁ ++ p :: (u ++ q :: l₂))
    (hpq : D.graph.pair (Sum.inr p) = Sum.inr q)
    (hu : ∀ x ∈ u, ∀ y : D.L, D.graph.Linked (Sum.inr x) (Sum.inr y) → y ∈ u) :
    SliceSpace.of K a b D = 0 :=
  of_eq_zero_of_hasIsolatedChord D ⟨s, l₁, u, l₂, p, q, hl, hpq, hu⟩

/-- Every component of a slice is an interval or a circle. -/
theorem kind_eq (s : SliceSpace.Site K a b) :
    SliceSpace.kind K a b s = SiteKind.interval ∨ SliceSpace.kind K a b s = SiteKind.circle := by
  unfold SliceSpace.kind
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The STU relation holds in the space of a slice, along every arc: for two legs `p`, `q` that
follow each other on an arc, the diagram in which they are merged at a new trivalent vertex is
the diagram itself minus the diagram in which they are exchanged. -/
theorem of_stu (D : TangleDiagram (SliceSpace.Site K a b)) {s : SliceSpace.Site K a b}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q) (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    SliceSpace.of K a b (D.fuse p q hpq) =
      SliceSpace.of K a b D - SliceSpace.of K a b (D.permLegs (Equiv.swap p q)) := by
  unfold SliceSpace.of
  rw [TangleSpace.of_stu D hpq (kind_eq s) hl, map_sub]

/-- The antisymmetry relation holds in the space of a slice: reversing the cyclic order at a
trivalent vertex changes the sign. -/
theorem of_swapSlots (D : TangleDiagram (SliceSpace.Site K a b)) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : SliceSpace.of K a b (D.swapSlots v i j) = -SliceSpace.of K a b D := by
  unfold SliceSpace.of
  rw [TangleSpace.of_swapSlots D v hij, map_neg]

/-- Diagrams that differ by a renaming of their vertices and legs have the same class. -/
theorem of_eq_of_iso {D E : TangleDiagram (SliceSpace.Site K a b)}
    (h : TangleDiagram.Iso (SliceSpace.kind K a b) D E) :
    SliceSpace.of K a b E = SliceSpace.of K a b D :=
  SliceSpace.of_eq_of_iso h

/-- The classes of the diagrams span the space of a slice. -/
theorem span_range_of : Submodule.span ℂ (Set.range (SliceSpace.of K a b)) = ⊤ := by
  have h : Set.range (SliceSpace.of K a b) =
      SliceSpace.mk K a b '' Set.range (TangleSpace.of ℂ (SliceSpace.kind K a b)) := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← Submodule.map_span, TangleSpace.span_range_of, Submodule.map_top,
    LinearMap.range_eq_top]
  exact Submodule.mkQ_surjective _

/-! ### Diagrams with and without an isolated chord -/

/-- The legs of the chord between two components lie on these components. -/
theorem mem_strandChord_legs {S : Type} [DecidableEq S] {s t r : S} {x : Fin 2}
    (hx : x ∈ (strandChord s t).legs r) : (x = 0 ∧ r = s) ∨ (x = 1 ∧ r = t) := by
  rcases List.mem_append.1 hx with h | h
  · by_cases hr : r = s
    · rw [if_pos hr] at h
      exact Or.inl ⟨List.mem_singleton.1 h, hr⟩
    · rw [if_neg hr] at h
      exact absurd h List.not_mem_nil
  · by_cases hr : r = t
    · rw [if_pos hr] at h
      exact Or.inr ⟨List.mem_singleton.1 h, hr⟩
    · rw [if_neg hr] at h
      exact absurd h List.not_mem_nil

/-- The chord that joins two different components of a skeleton is not isolated. -/
theorem not_hasIsolatedChord_strandChord {S : Type} [DecidableEq S] {s t : S} (hst : s ≠ t) :
    ¬ SliceSpace.HasIsolatedChord (strandChord s t) := by
  rintro ⟨r, l₁, u, l₂, p, q, hl, hpq, -⟩
  have hp : p ∈ (strandChord s t).legs r := by rw [hl]; simp
  have hq : q ∈ (strandChord s t).legs r := by rw [hl]; simp
  rcases mem_strandChord_legs hp with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;>
    rcases mem_strandChord_legs hq with ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩
  · exact (strandChord s t).graph.pair_ne _ hpq
  · exact hst (hr.symm.trans hr')
  · exact hst (hr'.symm.trans hr)
  · exact (strandChord s t).graph.pair_ne _ hpq

/-- The chord with both ends on one component, which are then neighbours, is isolated. -/
theorem hasIsolatedChord_strandChord_self {S : Type} [DecidableEq S] (s : S) :
    SliceSpace.HasIsolatedChord (strandChord s s) := by
  refine ⟨s, [], [], [], (0 : Fin 2), (1 : Fin 2), ?_, rfl, fun _ hx => absurd hx List.not_mem_nil⟩
  change (if s = s then [0] else []) ++ (if s = s then [1] else []) = _
  rw [if_pos rfl, if_pos rfl]
  rfl

/-- Two chords on one component that cross each other: along the component the ends of the
first chord, `inl 0` and `inl 1`, alternate with the ends of the second, `inr 0` and `inr 1`. -/
def cross : TangleDiagram Unit where
  V := Empty ⊕ Empty
  L := Fin 2 ⊕ Fin 2
  graph := chordGraph.sum chordGraph
  legs _ := [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
  legs_nodup _ := by decide
  legs_disjoint r r' h := absurd (Subsingleton.elim r r') h
  legs_cover l := ⟨(), by rcases l with l | l <;> fin_cases l <;> simp⟩
  linked_leg v := by rcases v with v | v <;> exact v.elim

/-- The ways to pick two entries of a list of four, with the entries between them. -/
theorem eq_of_four_eq_append {α : Type*} {x₁ x₂ x₃ x₄ p q : α} {l₁ u l₂ : List α}
    (h : [x₁, x₂, x₃, x₄] = l₁ ++ p :: (u ++ q :: l₂)) :
    (p = x₁ ∧ q = x₂ ∧ u = []) ∨ (p = x₁ ∧ q = x₃ ∧ u = [x₂]) ∨
      (p = x₁ ∧ q = x₄ ∧ u = [x₂, x₃]) ∨ (p = x₂ ∧ q = x₃ ∧ u = []) ∨
      (p = x₂ ∧ q = x₄ ∧ u = [x₃]) ∨ (p = x₃ ∧ q = x₄ ∧ u = []) := by
  rcases l₁ with _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | ⟨y₄, l₁⟩⟩⟩⟩ <;>
    rcases u with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, u⟩⟩⟩ <;>
    simp_all

/-- Two chords that cross each other are not isolated, although each has both ends on the one
component: between the ends of each lies an end of the other. -/
theorem not_hasIsolatedChord_cross : ¬ SliceSpace.HasIsolatedChord cross := by
  rintro ⟨s, l₁, u, l₂, p, q, hl, hpq, hu⟩
  have hpair : ∀ x y : Fin 2 ⊕ Fin 2, (chordGraph.sum chordGraph).pair (Sum.inr x) = Sum.inr y →
      ¬ ((x = Sum.inl 0 ∨ x = Sum.inl 1) ∧ (y = Sum.inr 0 ∨ y = Sum.inr 1)) := by
    decide
  have hpair' : ∀ x y : Fin 2 ⊕ Fin 2, (chordGraph.sum chordGraph).pair (Sum.inr x) = Sum.inr y →
      ¬ ((x = Sum.inr 0 ∨ x = Sum.inr 1) ∧ (y = Sum.inl 0 ∨ y = Sum.inl 1)) := by
    decide
  have h02 : cross.graph.Linked (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)) :=
    Diagram.linked_pair cross.graph (Sum.inr (Sum.inr 0))
  have h20 : cross.graph.Linked (Sum.inr (Sum.inl 1)) (Sum.inr (Sum.inl 0)) :=
    Diagram.linked_pair cross.graph (Sum.inr (Sum.inl 1))
  rcases eq_of_four_eq_append (α := Fin 2 ⊕ Fin 2) hl with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
  · exact hpair _ _ hpq ⟨Or.inl rfl, Or.inl rfl⟩
  · exact absurd (List.mem_singleton.1 (hu _ (List.mem_singleton_self _) _ h02))
      (by decide : (Sum.inr 1 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0)
  · exact hpair _ _ hpq ⟨Or.inl rfl, Or.inr rfl⟩
  · exact hpair' _ _ hpq ⟨Or.inl rfl, Or.inr rfl⟩
  · exact absurd (List.mem_singleton.1 (hu _ (List.mem_singleton_self _) _ h20))
      (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inl 1)
  · exact hpair _ _ hpq ⟨Or.inr rfl, Or.inr rfl⟩

/-! ### Diagrams that are not zero -/

/-- A chord diagram across the arcs, with no trivalent vertex and no chord with both ends on
one arc, is not zero in the space of a slice. -/
theorem of_ne_zero_of_across {D : TangleDiagram (SliceSpace.Site K a b)} (hV : IsEmpty D.V)
    (hD : ∀ s, ∀ p ∈ D.legs s, ∀ q ∈ D.legs s, D.graph.pair (Sum.inr p) ≠ Sum.inr q) :
    SliceSpace.of K a b D ≠ 0 :=
  SliceSpace.of_ne_zero_of_across hV hD

/-- The empty diagram is not zero: the space of a slice is never zero. -/
theorem of_empty_ne_zero : SliceSpace.of K a b (TangleDiagram.empty _) ≠ 0 :=
  SliceSpace.of_empty_ne_zero

/-- The chord that joins two different arcs of a slice is not zero. -/
theorem of_strandChord_ne_zero [DecidableEq (SliceSpace.Site K a b)] {s t : SliceSpace.Site K a b}
    (hst : s ≠ t) : SliceSpace.of K a b (strandChord s t) ≠ 0 := by
  refine of_ne_zero_of_across (inferInstanceAs (IsEmpty Empty)) fun r p hp q hq hpq => ?_
  rcases mem_strandChord_legs hp with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;>
    rcases mem_strandChord_legs hq with ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩
  · exact (strandChord s t).graph.pair_ne _ hpq
  · exact hst (hr.symm.trans hr')
  · exact hst (hr'.symm.trans hr)
  · exact (strandChord s t).graph.pair_ne _ hpq

/-- The chord with both ends on one arc of a slice is zero. -/
theorem of_strandChord_self [DecidableEq (SliceSpace.Site K a b)] (s : SliceSpace.Site K a b) :
    SliceSpace.of K a b (strandChord s s) = 0 :=
  of_eq_zero_of_hasIsolatedChord _ (hasIsolatedChord_strandChord_self s)

/-! ### The slices of the round unknot -/

/-- The arcs of the slice of the round unknot between the heights `a < b`: an arc starts where
the circle, whose height at the parameter `s` is `sin s`, crosses the level `a` upwards or the
level `b` downwards. -/
theorem isStart_round_iff (hab : a < b) {s : ℝ} :
    SliceSpace.IsStart roundUnknot a b s ↔
      (Real.sin s = a ∧ 0 < Real.cos s) ∨ (Real.sin s = b ∧ Real.cos s < 0) :=
  isStart_roundUnknot_iff hab

/-- The rising and the falling arc of a slice of the round unknot are different arcs. -/
theorem roundUp_ne_roundDown (h1 : -1 < a) (hab : a < b) (h2 : b < 1) :
    roundUp h1 (hab.trans h2) hab ≠ roundDown (h1.trans hab) h2 hab :=
  Kontsevich.roundUp_ne_roundDown h1 hab h2

/-- The slice of the round unknot between two heights `-1 < a < b < 1` has exactly two arcs,
the rising one and the falling one; the chord that joins them is not zero in the space of the
slice, while the chord with both ends on the rising arc is zero. -/
theorem round_slice [DecidableEq (SliceSpace.Site roundUnknot a b)] (h1 : -1 < a) (hab : a < b)
    (h2 : b < 1) :
    (∀ s : SliceSpace.Site roundUnknot a b,
        s = roundUp h1 (hab.trans h2) hab ∨ s = roundDown (h1.trans hab) h2 hab) ∧
      roundUp h1 (hab.trans h2) hab ≠ roundDown (h1.trans hab) h2 hab ∧
      SliceSpace.of roundUnknot a b
        (strandChord (roundUp h1 (hab.trans h2) hab) (roundDown (h1.trans hab) h2 hab)) ≠ 0 ∧
      SliceSpace.of roundUnknot a b
        (strandChord (roundUp h1 (hab.trans h2) hab) (roundUp h1 (hab.trans h2) hab)) = 0 :=
  ⟨eq_roundUp_or_eq_roundDown h1 hab h2, roundUp_ne_roundDown h1 hab h2,
    of_strandChord_ne_zero (roundUp_ne_roundDown h1 hab h2), of_strandChord_self _⟩

/-- The slice of the round unknot between two heights `-1 < a < b < 1` has two arcs. -/
theorem card_site_round (h1 : -1 < a) (hab : a < b) (h2 : b < 1) :
    Nat.card (SliceSpace.Site roundUnknot a b) = 2 := by
  classical
  refine Nat.card_eq_two_iff.2 ⟨roundUp h1 (hab.trans h2) hab, roundDown (h1.trans hab) h2 hab,
    roundUp_ne_roundDown h1 hab h2, Set.eq_univ_of_forall fun s => ?_⟩
  rcases (round_slice h1 hab h2).1 s with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The slice of the round unknot above a height `-1 < a < 1`, up to its top, is one arc, which
runs over the top of the circle. -/
theorem round_top_slice (h1 : -1 < a) (h2 : a < 1) (s : SliceSpace.Site roundUnknot a 1) :
    s = roundUp h1 h2 h2 ∧ SliceSpace.kind roundUnknot a 1 s = SiteKind.interval := by
  have hne : SliceSpace.sliceSet roundUnknot a 1 ≠ Set.univ := fun h =>
    absurd (mem_sliceSet_roundUnknot.1 (h ▸ Set.mem_univ (-(Real.pi / 2)))).1
      (by rw [Real.sin_neg, Real.sin_pi_div_two]; exact not_le.2 h1)
  refine ⟨?_, if_neg hne⟩
  rcases s.2 with ⟨hs, hstart⟩ | ⟨-, huniv⟩
  · rcases eq_upFoot_or_eq_downFoot_of_isStart h2 hs hstart with ⟨e, -, -⟩ | ⟨-, -, e⟩
    · exact Subtype.ext e
    · exact absurd e (lt_irrefl 1)
  · exact absurd huniv hne

/-- For heights `a ≤ -1` and `1 ≤ b` the slice is the whole round unknot: it has one component,
a circle, and a diagram has the same class as the diagram cut at another point of the circle,
whose list of legs is a rotation of the first list. -/
theorem round_whole (ha : a ≤ -1) (hb : 1 ≤ b) :
    Nonempty (SliceSpace.Site roundUnknot a b) ∧ (∀ s t : SliceSpace.Site roundUnknot a b, s = t) ∧
      ∀ (D E : TangleDiagram (SliceSpace.Site roundUnknot a b)) (f : D.V ≃ E.V) (g : D.L ≃ E.L),
        E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) →
        (∀ s, (E.legs s).IsRotated ((D.legs s).map g)) →
        SliceSpace.of roundUnknot a b E = SliceSpace.of roundUnknot a b D := by
  have huniv : SliceSpace.sliceSet roundUnknot a b = Set.univ := Set.eq_univ_of_forall fun u =>
    mem_sliceSet_roundUnknot.2
      ⟨ha.trans (Real.neg_one_le_sin u), (Real.sin_le_one u).trans hb⟩
  have hval : ∀ s : SliceSpace.Site roundUnknot a b, s.1 = 0 := fun s =>
    (s.2.resolve_left fun h => not_isStart_of_eq_univ huniv h.2).1
  refine ⟨⟨⟨0, Or.inr ⟨rfl, huniv⟩⟩⟩, fun s t => Subtype.ext ((hval s).trans (hval t).symm),
    fun D E f g hgraph hlegs => of_eq_of_iso ⟨f, g, hgraph, fun s => ?_⟩⟩
  have hk : SliceSpace.kind roundUnknot a b s = SiteKind.circle := if_pos huniv
  rw [hk]
  exact hlegs s

/-- For heights `a ≤ -1` and `1 ≤ b`, when the slice is the whole round unknot, its component
is a circle. -/
theorem kind_round_whole (ha : a ≤ -1) (hb : 1 ≤ b) (s : SliceSpace.Site roundUnknot a b) :
    SliceSpace.kind roundUnknot a b s = SiteKind.circle :=
  if_pos (Set.eq_univ_of_forall fun u => mem_sliceSet_roundUnknot.2
    ⟨ha.trans (Real.neg_one_le_sin u), (Real.sin_le_one u).trans hb⟩)

/-- A slice of a Morse knot has finitely many components, as the source says. -/
theorem finite_site (hK : K.IsMorse) : Finite (SliceSpace.Site K a b) := by
  have hfin : ({u ∈ Set.Icc 0 (2 * Real.pi) | K.height 0 u = a} ∪
      {u ∈ Set.Icc 0 (2 * Real.pi) | K.height 0 u = b} ∪ {0}).Finite :=
    ((finite_level_inter_Icc hK a 0 (2 * Real.pi)).union
      (finite_level_inter_Icc hK b 0 (2 * Real.pi))).union (Set.finite_singleton 0)
  refine (hfin.subset (t := {s | (s ∈ Set.Ico 0 (2 * Real.pi) ∧ SliceSpace.IsStart K a b s) ∨
    (s = 0 ∧ SliceSpace.sliceSet K a b = Set.univ)}) ?_).to_subtype
  rintro s (⟨hs, hstart⟩ | ⟨rfl, -⟩)
  · rcases hstart.height_eq with h | h
    · exact Or.inl (Or.inl ⟨⟨hs.1, hs.2.le⟩, h⟩)
    · exact Or.inl (Or.inr ⟨⟨hs.1, hs.2.le⟩, h⟩)
  · exact Or.inr rfl

/-- The space of a slice depends only on the slice as a part of the knot: heights below the
least height or above the greatest height of the knot give the same space as these. -/
theorem sliceSpace_eq_of_sliceSet_eq {a' b' : ℝ}
    (h : SliceSpace.sliceSet K a b = SliceSpace.sliceSet K a' b') :
    SliceSpace K a b = SliceSpace K a' b' := by
  unfold SliceSpace SliceSpace.kind SliceSpace.Site SliceSpace.IsStart
  rw [h]

end SliceSpaceSanity

end Kontsevich

end
