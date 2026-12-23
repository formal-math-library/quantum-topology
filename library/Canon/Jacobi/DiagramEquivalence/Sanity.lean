import Canon.Jacobi.DiagramEquivalence
import Canon.Lemmas.Jacobi.Turn
import Canon.Lemmas.Jacobi.TwoChords

/-!
# Tests for the equivalence of Jacobi diagrams on a skeleton

Equivalence is an equivalence relation. EquivalentAt diagrams have the same numbers of vertices and
of legs on each component, the same degree, and the same class in every space of diagrams; the
diagrams that the spaces of diagrams identify from the start are equivalent, and so is a diagram
with the three half-edges at a vertex listed from another slot. The order of the legs along an
interval, their cyclic order along a circle and the cyclic order at a trivalent vertex are part
of a diagram: two chords side by side and two nested chords are equivalent on a circle and not
on an interval, two chords side by side and two crossing chords are not equivalent on a circle,
and the tripod on a circle is not equivalent to its mirror image, while with free legs it is.
The same is checked for skeletons of circles and intervals (`Equivalent`), where the
isomorphism also keeps each component.
-/

namespace Jacobi

namespace DiagramEquivalenceSanity

open TangleDiagram TangleSpace SmallDiagram

variable {S : Type}

/-! ### An equivalence relation -/

/-- Every diagram is equivalent to itself. -/
theorem equivalent_refl (κ : S → SiteKind) (D : TangleDiagram S) : EquivalentAt κ D D :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => 0,
    fun x => (congrArg D.graph.pair (turnMap_refl_zero x)).trans
      (turnMap_refl_zero (D.graph.pair x)).symm,
    fun _ => SiteKind.SameLegs.of_eq _ (List.map_id _).symm⟩

/-- Equivalence is symmetric: the inverse isomorphism. -/
theorem equivalent_symm {κ : S → SiteKind} {D E : TangleDiagram S} (h : EquivalentAt κ D E) :
    EquivalentAt κ E D := by
  obtain ⟨f, g, r, hpair, hlegs⟩ := h
  have hpair' : ∀ x, E.graph.pair (turnMap f g r x) = turnMap f g r (D.graph.pair x) := hpair
  refine ⟨f.symm, g.symm, fun w => -r (f.symm w), fun y => ?_, fun s => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, turnMap f g r x = y := ⟨_, turnMap_turnMap_symm f g r y⟩
    have key : D.graph.pair (turnMap f.symm g.symm (fun w => -r (f.symm w)) (turnMap f g r x))
        = turnMap f.symm g.symm (fun w => -r (f.symm w)) (E.graph.pair (turnMap f g r x)) := by
      rw [hpair', turnMap_symm_turnMap, turnMap_symm_turnMap]
    exact key
  · have key := ((hlegs s).map g.symm).symm
    simpa using key

/-- Equivalence is transitive: the composite isomorphism. -/
theorem equivalent_trans {κ : S → SiteKind} {D E F : TangleDiagram S} (h : EquivalentAt κ D E)
    (h' : EquivalentAt κ E F) : EquivalentAt κ D F := by
  obtain ⟨f, g, r, hpair, hlegs⟩ := h
  obtain ⟨f', g', r', hpair', hlegs'⟩ := h'
  have h₁ : ∀ x, E.graph.pair (turnMap f g r x) = turnMap f g r (D.graph.pair x) := hpair
  have h₂ : ∀ x, F.graph.pair (turnMap f' g' r' x) = turnMap f' g' r' (E.graph.pair x) := hpair'
  refine ⟨f.trans f', g.trans g', fun v => r v + r' (f v), fun x => ?_, fun s => ?_⟩
  · have key : F.graph.pair (turnMap (f.trans f') (g.trans g') (fun v => r v + r' (f v)) x)
        = turnMap (f.trans f') (g.trans g') (fun v => r v + r' (f v)) (D.graph.pair x) := by
      rw [← turnMap_turnMap, ← turnMap_turnMap, h₂, h₁]
    exact key
  · have key := (hlegs' s).trans ((hlegs s).map g')
    simpa using key

/-- Equivalence of diagrams on a skeleton is an equivalence relation. -/
theorem equivalence_equivalent (κ : S → SiteKind) : Equivalence (EquivalentAt κ) :=
  ⟨equivalent_refl κ, equivalent_symm, equivalent_trans⟩

/-! ### What equivalent diagrams share -/

/-- EquivalentAt diagrams have as many trivalent vertices and as many legs. -/
theorem card_eq_of_equivalent {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : EquivalentAt κ D E) :
    Fintype.card E.V = Fintype.card D.V ∧ Fintype.card E.L = Fintype.card D.L := by
  obtain ⟨f, g, -, -, -⟩ := h
  exact ⟨(Fintype.card_congr f).symm, (Fintype.card_congr g).symm⟩

/-- EquivalentAt diagrams have the same degree. -/
theorem degree_eq_of_equivalent {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : EquivalentAt κ D E) : E.degree = D.degree := by
  obtain ⟨h1, h2⟩ := card_eq_of_equivalent h
  unfold TangleDiagram.degree
  rw [h1, h2]

/-- EquivalentAt diagrams have as many legs on each component. -/
theorem numLegs_eq_of_equivalent {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : EquivalentAt κ D E) (s : S) : E.numLegs s = D.numLegs s := by
  obtain ⟨-, g, -, -, hlegs⟩ := h
  have key := (SiteKind.SameLegs.perm (hlegs s)).length_eq
  rwa [List.length_map] at key

/-- EquivalentAt diagrams have the same class in the space of diagrams, over any ring. -/
theorem of_eq_of_equivalent (k : Type*) [CommRing k] {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : EquivalentAt κ D E) : of k κ E = of k κ D := by
  obtain ⟨f, g, r, hpair, hlegs⟩ := h
  exact of_eq_of_turnMap f g r hpair hlegs

/-- On an interval the isomorphism carries the legs of the first diagram, in their order, to the
legs of the second; on a circle, to the legs of the second up to the choice of the cut. -/
theorem exists_legs_eq_of_equivalent {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : EquivalentAt κ D E) :
    ∃ g : D.L ≃ E.L, (∀ s, κ s = SiteKind.interval → E.legs s = (D.legs s).map g) ∧
      ∀ s, κ s = SiteKind.circle → (E.legs s).IsRotated ((D.legs s).map g) := by
  obtain ⟨-, g, -, -, hlegs⟩ := h
  refine ⟨g, fun s hs => ?_, fun s hs => ?_⟩
  · have key := hlegs s
    rw [hs] at key
    exact key
  · have key := hlegs s
    rw [hs] at key
    exact key

/-! ### EquivalentAt presentations -/

/-- Diagrams that differ by a renaming of the vertices and legs keeping every slot, and that
place the legs in the same way, are equivalent. -/
theorem equivalent_of_iso {κ : S → SiteKind} {D E : TangleDiagram S} (h : Iso κ D E) :
    EquivalentAt κ D E := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  refine ⟨f, g, fun _ => 0, fun x => ?_, hlegs⟩
  have key : E.graph.pair (turnMap f g (fun _ => 0) x)
      = turnMap f g (fun _ => 0) (D.graph.pair x) := by
    rw [turnMap_zero, turnMap_zero]
    exact Iso.pair_eq hgraph x
  exact key

/-- Listing the three half-edges at a trivalent vertex from the next slot keeps their cyclic
order: the diagram obtained by two exchanges of slots at `v` is equivalent to the given one. -/
theorem equivalent_swapSlots_swapSlots (κ : S → SiteKind) (D : TangleDiagram S) (v : D.V) :
    EquivalentAt κ D ((D.swapSlots v 1 2).swapSlots v 0 1) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun w => if w = v then 1 else 0, fun x => ?_,
    fun s => SiteKind.SameLegs.of_eq _ (List.map_id _).symm⟩
  have h1 := turnMap_single D v x
  have h2 := turnMap_single D v (D.graph.pair x)
  exact (congrArg _ h1).trans ((swapSlots_swapSlots_pair D v x).trans h2.symm)

/-! ### Chord diagrams with two chords -/

/-- On a circle, two chords side by side and two nested chords are equivalent: the circle is cut
at another point. -/
theorem equivalent_parallelChords_nestedChords :
    EquivalentAt (fun _ : Unit => SiteKind.circle) parallelChords nestedChords :=
  equivalent_of_iso iso_parallelChords_nestedChords

/-- On an interval, two chords side by side and two nested chords are not equivalent: the order
of the legs along an interval is kept. -/
theorem not_equivalent_parallelChords_nestedChords :
    ¬ EquivalentAt (fun _ : Unit => SiteKind.interval) parallelChords nestedChords := by
  rintro ⟨f, g, r, hpair, hlegs⟩
  have hl : ([0, 1, 2, 3] : List (Fin 4))
      = [g (0 : Fin 4), g (1 : Fin 4), g (2 : Fin 4), g (3 : Fin 4)] := hlegs ()
  have h0 : g (0 : Fin 4) = (0 : Fin 4) := (List.cons.inj hl).1.symm
  have h1 : g (1 : Fin 4) = (1 : Fin 4) := (List.cons.inj (List.cons.inj hl).2).1.symm
  have key : nestedChords.graph.pair (Sum.inr (g (0 : Fin 4))) = Sum.inr (g (1 : Fin 4)) :=
    hpair (Sum.inr (0 : Fin 4))
  rw [h0, h1] at key
  exact absurd key (by decide)

/-- On a circle, two chords side by side and two crossing chords are not equivalent: their
classes in the space of closed diagrams are different. -/
theorem not_equivalent_parallelChords_crossedChords :
    ¬ EquivalentAt (fun _ : Unit => SiteKind.circle) parallelChords crossedChords := fun h =>
  of_parallelChords_sub_of_crossedChords_ne_zero ℚ
    (sub_eq_zero.mpr (of_eq_of_equivalent ℚ h).symm)

/-! ### The tripod and its mirror image -/

/-- In the tripod with the slots `1` and `2` of its vertex exchanged, the half-edge in slot `j`
is joined to the leg that the exchange of `1` and `2` gives from `j`. -/
theorem tripod_swapSlots_pair (j : Fin 3) :
    (tripod.swapSlots () 1 2).graph.pair (Sum.inl ((), j))
      = Sum.inr (Equiv.swap (1 : Fin 3) 2 j) := by
  fin_cases j <;> rfl

/-- No turn of the three legs of the tripod followed by the exchange of two of them is a
rotation of the three legs. -/
theorem not_isRotated_swap_add (c : Fin 3) :
    ¬ List.IsRotated ([0, 1, 2] : List (Fin 3))
      [Equiv.swap (1 : Fin 3) 2 (0 + c), Equiv.swap (1 : Fin 3) 2 (1 + c),
        Equiv.swap (1 : Fin 3) 2 (2 + c)] := by
  revert c
  decide

/-- The cyclic order at a trivalent vertex is kept: the tripod with its legs on a circle is not
equivalent to its mirror image, the tripod with the cyclic order at its vertex reversed. -/
theorem not_equivalent_tripod_swapSlots :
    ¬ EquivalentAt (fun _ : Unit => SiteKind.circle) tripod (tripod.swapSlots () 1 2) := by
  rintro ⟨f, g, r, hpair, hlegs⟩
  have hg : ∀ i : Fin 3, g i = Equiv.swap (1 : Fin 3) 2 (i + r ()) := by
    intro i
    have key : (tripod.swapSlots () 1 2).graph.pair (Sum.inl ((), i + r ())) = Sum.inr (g i) :=
      hpair (Sum.inl ((), i))
    rw [tripod_swapSlots_pair] at key
    exact (Sum.inr_injective key).symm
  have hrot : List.IsRotated ([0, 1, 2] : List (Fin 3))
      [g (0 : Fin 3), g (1 : Fin 3), g (2 : Fin 3)] := hlegs ()
  rw [hg 0, hg 1, hg 2] at hrot
  exact not_isRotated_swap_add (r ()) hrot

/-- With free legs the tripod is equivalent to its mirror image: exchanging two legs undoes the
reversal of the cyclic order. -/
theorem equivalent_tripod_swapSlots :
    EquivalentAt (fun _ : Unit => SiteKind.asterisk) tripod (tripod.swapSlots () 1 2) := by
  refine ⟨Equiv.refl _, (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)), fun _ => 0, ?_, ?_⟩
  · rintro (⟨v, i⟩ | l)
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · intro s
    exact (by decide : List.Perm ([0, 1, 2] : List (Fin 3)) [0, 2, 1])

/-! ### Skeletons of circles and intervals -/

/-- On a given skeleton equivalence is an equivalence relation. -/
theorem equivalence_equivalentOn (circle : S → Bool) :
    Equivalence (Equivalent circle) :=
  equivalence_equivalent _

/-- Listing the half-edges at a vertex off the skeleton from the next slot gives an equivalent
diagram. -/
theorem equivalentOn_swapSlots_swapSlots (circle : S → Bool) (D : TangleDiagram S)
    (v : D.V) : Equivalent circle D ((D.swapSlots v 1 2).swapSlots v 0 1) :=
  equivalent_swapSlots_swapSlots _ D v

/-- EquivalentAt diagrams have the same degree and as many vertices on each component. -/
theorem degree_numLegs_eq_of_equivalentOn {circle : S → Bool} {D E : TangleDiagram S}
    (h : Equivalent circle D E) : E.degree = D.degree ∧ ∀ s, E.numLegs s = D.numLegs s :=
  ⟨degree_eq_of_equivalent h, numLegs_eq_of_equivalent h⟩

/-- EquivalentAt diagrams have the same class in the space of diagrams on their skeleton. -/
theorem of_eq_of_equivalentOn (k : Type*) [CommRing k] {circle : S → Bool}
    {D E : TangleDiagram S} (h : Equivalent circle D E) :
    of k (fun s => if circle s then SiteKind.circle else SiteKind.interval) E = of k _ D :=
  of_eq_of_equivalent k h

/-- On a circle, two chords side by side and two nested chords are equivalent. -/
theorem equivalentOn_parallelChords_nestedChords :
    Equivalent (fun _ : Unit => true) parallelChords nestedChords :=
  equivalent_parallelChords_nestedChords

/-- On an interval they are not. -/
theorem not_equivalentOn_parallelChords_nestedChords :
    ¬ Equivalent (fun _ : Unit => false) parallelChords nestedChords :=
  not_equivalent_parallelChords_nestedChords

/-- On a circle, two chords side by side and two crossing chords are not equivalent. -/
theorem not_equivalentOn_parallelChords_crossedChords :
    ¬ Equivalent (fun _ : Unit => true) parallelChords crossedChords :=
  not_equivalent_parallelChords_crossedChords

/-- The cyclic order at a vertex off the skeleton is kept. -/
theorem not_equivalentOn_tripod_swapSlots :
    ¬ Equivalent (fun _ : Unit => true) tripod (tripod.swapSlots () 1 2) :=
  not_equivalent_tripod_swapSlots

/-- A skeleton of two components with one chord, both ends on the component `b`. -/
def chordOn (b : Bool) : TangleDiagram Bool where
  V := Empty
  L := Fin 2
  graph := strut.graph
  legs := fun s => if s = b then [0, 1] else []
  legs_nodup := fun s => by split <;> decide
  legs_disjoint := fun s t h => by
    by_cases hs : s = b
    · simp [hs, show t ≠ b from fun e => h (hs.trans e.symm)]
    · simp [hs]
  legs_cover := fun l => ⟨b, by rw [if_pos rfl]; fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- The components are not exchanged, even if they are of one kind: a chord on one component is
not equivalent to a chord on the other. -/
theorem not_equivalentOn_chordOn (circle : Bool → Bool) :
    ¬ Equivalent circle (chordOn true) (chordOn false) := fun h => by
  have key := (degree_numLegs_eq_of_equivalentOn h).2 true
  exact absurd key (by decide)

end DiagramEquivalenceSanity

end Jacobi
