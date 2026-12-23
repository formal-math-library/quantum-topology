/-
Tests for tangle diagrams with projectors on some of their arcs.
-/
import Canon.BarNatan.OrientedTangle
import Canon.Khovanov.ColouredTangle.Sanity
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector.Sanity
import Canon.Models.FurtherTheorems.FramedTangle.Slide
import Canon.FurtherTheorems.FramedTangle

/-!
# Tests: tangle diagrams with projectors

An arc that ends at a crossing has exactly one next arc, and each crossing is passed twice.  The
successive arcs are listed for a strand with a curl and for two strands that cross.  Every arc may
have a projector or not, also a circle without crossings.  A slide keeps the number of projectors.

With projectors on all arcs the complex is the coloured complex, with projectors on no arc it is the
complex of the cable.  A projector may slide through a curl.  The set of arcs matters for the colour
two, but not for the colour one.
-/

namespace FurtherTheorems.FramedTangle

open CategoryTheory BarNatan ColouredTangleSanity

variable {s : List Bool}

section IsNextBox

variable {T : OrientedTangleDiagram s}

/-- A box stands at every point where an arc starts. -/
theorem exists_boxArc_iff {x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length} :
    (∃ j, T.boxArc j = some fun _ => x) ↔ T.start x = true := by
  refine ⟨?_, fun h => ⟨toLex (Sum.inl ⟨TangleDiagram.pointEquiv s.length T.numCrossings x, ?_⟩),
    congrArg (fun y => some fun _ => y) (Equiv.symm_apply_apply _ x)⟩⟩
  · rintro ⟨i | l, h⟩
    · exact congrFun (Option.some_inj.1 h) 0 ▸ i.2
    · cases h
  · rwa [Equiv.symm_apply_apply]

/-- No two boxes are on one arc. -/
theorem boxArc_inj {j k : T.ArcBox} {x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length}
    (h : T.boxArc j = some fun _ => x) (h' : T.boxArc k = some fun _ => x) : j = k :=
  congrArg Sigma.fst (T.isParallel_boxArc.isCut.1 ⟨j, 0⟩ ⟨k, 0⟩ x
    (ArcDiagram.cutPoint_eq_some_iff.2 ⟨_, h, rfl⟩)
    (ArcDiagram.cutPoint_eq_some_iff.2 ⟨_, h', rfl⟩))

/-- **A strand goes on behind every crossing**: an arc has a next one exactly if it ends at a
crossing, and not on the rim of the disk. -/
theorem exists_isNextBox_iff {j : T.ArcBox} :
    (∃ k, IsNextBox T j k) ↔
      ∃ x y, T.boxArc j = some (fun _ => x) ∧ T.arcs.pair x = Sum.inr y := by
  refine ⟨fun ⟨k, c, p, hj, _⟩ => ⟨_, ⟨c, p⟩, hj, T.arcs.pair_pair _⟩, ?_⟩
  rintro ⟨x, ⟨c, p⟩, hj, hx⟩
  have h : T.start (Sum.inr ⟨c, p + 2⟩) = true := by
    rw [T.start_opp, ← hx, T.start_pair, exists_boxArc_iff.1 ⟨j, hj⟩]
    rfl
  obtain ⟨k, hk⟩ := exists_boxArc_iff.2 h
  exact ⟨k, c, p, by rw [← hx, T.arcs.pair_pair, hj], hk⟩

/-- Only one arc follows an arc. -/
theorem IsNextBox.right_unique {j k k' : T.ArcBox} (h : IsNextBox T j k) (h' : IsNextBox T j k') :
    k = k' := by
  obtain ⟨c, p, hj, hk⟩ := h
  obtain ⟨c', p', hj', hk'⟩ := h'
  have e := congrArg T.arcs.pair (congrFun (Option.some_inj.1 (hj.symm.trans hj')) 0)
  rw [T.arcs.pair_pair, T.arcs.pair_pair] at e
  cases e
  exact boxArc_inj hk hk'

/-- An arc follows only one arc. -/
theorem IsNextBox.left_unique {j j' k : T.ArcBox} (h : IsNextBox T j k) (h' : IsNextBox T j' k) :
    j = j' := by
  obtain ⟨c, p, hj, hk⟩ := h
  obtain ⟨c', p', hj', hk'⟩ := h'
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1
    (Sum.inr_injective (congrFun (Option.some_inj.1 (hk.symm.trans hk')) 0))
  obtain rfl := add_right_cancel (eq_of_heq e)
  exact boxArc_inj hj hj'

/-- **Each crossing is passed twice**: there are twice as many pairs of successive arcs as
crossings. -/
theorem card_isNextBox (T : OrientedTangleDiagram s) :
    Nat.card {x : T.ArcBox × T.ArcBox // IsNextBox T x.1 x.2} = 2 * T.numCrossings := by
  have hp : ∀ p : Fin 4, p + 2 + 2 = p := by decide
  have key : ∀ y : Σ c, {p : Fin 4 // T.start (Sum.inr ⟨c, p⟩) = true},
      ∃ x : T.ArcBox × T.ArcBox, IsNextBox T x.1 x.2 ∧
        T.boxArc x.2 = some fun _ => Sum.inr ⟨y.1, y.2⟩ := by
    rintro ⟨c, p, h⟩
    obtain ⟨k, hk⟩ := exists_boxArc_iff.2 h
    obtain ⟨j, hj⟩ := exists_boxArc_iff.2
      (show T.start (T.arcs.pair (Sum.inr ⟨c, p + 2⟩)) = true by
        rw [T.start_pair, T.start_opp, h]
        rfl)
    exact ⟨(j, k), ⟨c, p + 2, hj, by rw [hp, hk]⟩, hk⟩
  choose f hf hf' using key
  have e : Function.Bijective fun y =>
      (⟨f y, hf y⟩ : {x : T.ArcBox × T.ArcBox // IsNextBox T x.1 x.2}) := by
    refine ⟨fun ⟨c, p, h⟩ ⟨c', p', h'⟩ e => ?_, fun ⟨⟨j, k⟩, h⟩ => ?_⟩
    · have h1 := hf' ⟨c, p, h⟩
      rw [congrArg (fun x => x.1.2) e, hf' ⟨c', p', h'⟩] at h1
      cases congrFun (Option.some_inj.1 h1) 0
      rfl
    · have ⟨c, p, _, hk⟩ := h
      let y : Σ c, {p : Fin 4 // T.start (Sum.inr ⟨c, p⟩) = true} :=
        ⟨c, p + 2, exists_boxArc_iff.1 ⟨k, hk⟩⟩
      have e := boxArc_inj (hf' y) hk
      exact ⟨y, Subtype.ext (Prod.ext ((hf y).left_unique (by rwa [e])) e)⟩
  have hc : ∀ c, Fintype.card {p : Fin 4 // T.start (Sum.inr ⟨c, p⟩) = true} = 2 := fun c =>
    (show ∀ f : Fin 4 → Bool, (∀ p, f (p + 2) = !f p) → Fintype.card {p : Fin 4 // f p = true} = 2
      by decide) _ (T.start_opp c)
  rw [← Nat.card_eq_of_bijective _ e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_congr rfl fun c _ => hc c]
  simp [mul_comm]

instance (T : OrientedTangleDiagram s) (j k : T.ArcBox) : Decidable (IsNextBox T j k) :=
  inferInstanceAs (Decidable (∃ (_ : Fin T.numCrossings) (_ : Fin 4), _ ∧ _))

set_option synthInstance.maxSize 1000 in
/-- A strand with a curl starts at the end `0`, leaves its crossing at the dart `2`, comes back and
leaves it for good at the dart `3`; the arcs from these three points follow each other in this
order, and no other arcs do. -/
theorem isNextBox_kink_iff (b : Bool) (j k : (OrientedTangleDiagram.kink b true).ArcBox) :
    IsNextBox (OrientedTangleDiagram.kink b true) j k ↔
      ((OrientedTangleDiagram.kink b true).boxArc j = some fun _ => Sum.inl ⟨0, by decide⟩) ∧
          ((OrientedTangleDiagram.kink b true).boxArc k =
            some fun _ => Sum.inr ⟨⟨0, by decide +revert⟩, 2⟩) ∨
        ((OrientedTangleDiagram.kink b true).boxArc j =
            some fun _ => Sum.inr ⟨⟨0, by decide +revert⟩, 2⟩) ∧
          (OrientedTangleDiagram.kink b true).boxArc k =
            some fun _ => Sum.inr ⟨⟨0, by decide +revert⟩, 3⟩ := by
  decide +kernel +revert

set_option synthInstance.maxSize 1000 in
/-- Two strands that cross: behind the crossing the strand from the end `0` goes on at the dart `2`
and that from the end `1` at the dart `3`, whichever of them is on top. -/
theorem isNextBox_crossing_iff (b : Bool) (j k : (crossing b).ArcBox) :
    IsNextBox (crossing b) j k ↔
      ((crossing b).boxArc j = some fun _ => Sum.inl ⟨0, by decide⟩) ∧
          ((crossing b).boxArc k = some fun _ => Sum.inr ⟨⟨0, by decide +revert⟩, 2⟩) ∨
        ((crossing b).boxArc j = some fun _ => Sum.inl ⟨1, by decide⟩) ∧
          (crossing b).boxArc k = some fun _ => Sum.inr ⟨⟨0, by decide +revert⟩, 3⟩ := by
  decide +kernel +revert

end IsNextBox

namespace ProjectorDiagram

section Slide

/-- Every arc of a diagram may have a projector or not. -/
theorem card_diagram_eq (T : OrientedTangleDiagram s) :
    Nat.card {D : ProjectorDiagram s // D.diagram = T} = 2 ^ Fintype.card T.ArcBox := by
  let e : {D : ProjectorDiagram s // D.diagram = T} ≃ Set T.ArcBox :=
    ⟨fun D => D.2 ▸ D.1.marked, fun S => ⟨⟨T, S⟩, rfl⟩, by rintro ⟨D, rfl⟩; rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set]

/-- A strand with a curl has three arcs, hence eight sets of projectors. -/
theorem card_diagram_eq_kink (b : Bool) :
    Nat.card {D : ProjectorDiagram [true, false] // D.diagram = OrientedTangleDiagram.kink b true} =
      2 ^ 3 :=
  (card_diagram_eq _).trans <| congrArg (2 ^ ·) ((by decide +kernel : ∀ b,
    Fintype.card (OrientedTangleDiagram.kink b true).ArcBox = 3) b)

/-- A circle without crossings is one arc: it has a projector or not. -/
theorem card_diagram_eq_circle :
    Nat.card {D : ProjectorDiagram [] //
      D.diagram = OrientedTangleDiagram.circles 1 fun _ => true} = 2 :=
  (card_diagram_eq _).trans <| congrArg (2 ^ ·) (by decide +kernel :
    Fintype.card (OrientedTangleDiagram.circles 1 fun _ => true).ArcBox = 1)

/-- A single projector slides from an arc to the next one. -/
theorem slide_singleton_iff {T : OrientedTangleDiagram s} {j k : T.ArcBox} :
    Slide ⟨T, {j}⟩ ⟨T, {k}⟩ ↔ IsNextBox T j k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · generalize hD : (⟨T, {j}⟩ : ProjectorDiagram s) = D at h
    generalize hD' : (⟨T, {k}⟩ : ProjectorDiagram s) = D' at h
    obtain @⟨T', j', k', h, S, -, -⟩ := h
    obtain ⟨rfl, hS⟩ := (ProjectorDiagram.mk.injEq ..).mp hD
    obtain ⟨-, hS'⟩ := (ProjectorDiagram.mk.injEq ..).mp hD'
    obtain rfl : j' = j := (eq_of_heq hS).ge (Set.mem_insert j' S)
    obtain rfl : k' = k := (eq_of_heq hS').ge (Set.mem_insert k' S)
    exact h
  · simpa using Slide.past h (Set.notMem_empty j) (Set.notMem_empty k)

/-- A slide does not change the number of projectors. -/
theorem Slide.ncard_eq {D D' : ProjectorDiagram s} (h : D.Slide D') :
    D'.marked.ncard = D.marked.ncard := by
  obtain @⟨T, j, k, -, S, hj, hk⟩ := h
  exact (Set.ncard_insert_of_notMem hk S.toFinite).trans
    (Set.ncard_insert_of_notMem hj S.toFinite).symm

end Slide

section Complex

variable (T : OrientedTangleDiagram s) (R : Type) [CommRing R] (m : ℕ)

/-- With projectors on all arcs it is the complex of the cable with the projector in every box. -/
theorem complex_univ {c : ComplexShape ℤ} (hc : StepsByOne c) :
    (complex R m hc ⟨T, Set.univ⟩).obj = T.boxedTangleComplexAlong R m hc
      (categorifiedProjector R hc m) (boundedAbove_categorifiedProjector R hc m) := by
  have h : holes R m hc ⟨T, Set.univ⟩ =
      T.colouredHoles R m (fun ov => readAlong hc (cabledCrossing R m ov))
        (categorifiedProjector R hc m) := by
    funext x
    rcases x with x | j
    · rfl
    · exact if_pos (Set.mem_univ j)
  unfold complex OrientedTangleDiagram.boxedTangleComplexAlong
    OrientedTangleDiagram.boxedBracketAlong
  congr!

/-- With projectors on all arcs and falling differentials it is the coloured complex, its degrees
negated. -/
theorem colouredTangleComplex_eq : T.colouredTangleComplex R m =
    (ChainComplex.cochainComplexEquivalence _).functor.obj
      (complex R m (Or.inr rfl) ⟨T, Set.univ⟩).obj :=
  congrArg _ (complex_univ T R m (Or.inr rfl)).symm

/-- With projectors on no arc and rising differentials it is the complex of the cable with `m`
vertical strands in every box. -/
theorem complex_empty (hc : StepsByOne (ComplexShape.up ℤ)) :
    (complex R m hc ⟨T, ∅⟩).obj = T.boxedTangleComplex R m
      (diagramComplex R (ComplexShape.up ℤ) (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m)))
      (boundedAbove_diagramComplex R _ _) := by
  have h : holes R m hc ⟨T, ∅⟩ =
      T.colouredHoles R m (cabledCrossing R m)
        (diagramComplex R (ComplexShape.up ℤ)
          (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))) := by
    funext x
    rcases x with x | j
    · exact readAlong_up hc _
    · exact if_neg (Set.notMem_empty j)
  unfold complex OrientedTangleDiagram.boxedTangleComplex OrientedTangleDiagram.boxedBracket
    OrientedTangleDiagram.boxedBracketAlong
  dsimp only
  rw [show (ComplexShape.up ℤ).next 0 = 1 from ComplexShape.next_eq' _ (by simp), one_mul]
  congr!

/-- **A projector slides through a curl**: a single projector may stand on any of the three arcs of
the strand. -/
theorem nonempty_homotopyEquiv_complex_kink {c : ComplexShape ℤ} (hc : StepsByOne c) (b : Bool)
    (j k : (OrientedTangleDiagram.kink b true).ArcBox) :
    Nonempty (HomotopyEquiv (complex R m hc ⟨OrientedTangleDiagram.kink b true, {j}⟩).obj
      (complex R m hc ⟨OrientedTangleDiagram.kink b true, {k}⟩).obj) := by
  have key : ∀ b, ∃ i : (OrientedTangleDiagram.kink b true).ArcBox, ∀ j,
      j = i ∨ IsNextBox _ j i ∨ IsNextBox _ i j := by
    decide +kernel
  obtain ⟨i, hi⟩ := key b
  have h : ∀ j, Nonempty (HomotopyEquiv
      (complex R m hc ⟨OrientedTangleDiagram.kink b true, {j}⟩).obj
      (complex R m hc ⟨OrientedTangleDiagram.kink b true, {i}⟩).obj) := fun j => by
    rcases hi j with rfl | h | h
    · exact ⟨.refl _⟩
    · exact nonempty_homotopyEquiv_of_slide hc (slide_singleton_iff.2 h)
    · exact (nonempty_homotopyEquiv_of_slide hc (slide_singleton_iff.2 h)).map .symm
  exact ⟨(h j).some.trans (h k).some.symm⟩

/-- Given complexes in the boxes and the cabled crossings in the other holes. -/
noncomputable def contents {c : ComplexShape ℤ} (hc : StepsByOne c)
    (C : T.ArcBox → HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) c) :
    ∀ x, HomologicalComplex (Mat_ (ShiftedDotted R (T.colouredSizes m x))) c
  | Sum.inl x => readAlong hc (cabledCrossing R m (T.oddOver x))
  | Sum.inr j => C j

theorem boundedAbove_contents {c : ComplexShape ℤ} (hc : StepsByOne c)
    {C : T.ArcBox → HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) c}
    (hC : ∀ j, boundedAbove (C j)) : ∀ x, boundedAbove (contents T R m hc C x)
  | Sum.inl x => boundedAbove_readAlong_cabledCrossing R hc m (T.oddOver x)
  | Sum.inr j => hC j

/-- **Any models will do**: with projectors, not all the same, on the arcs of `S` and complexes
equivalent to straight strands on the other arcs the complex is equivalent. -/
theorem nonempty_homotopyEquiv_contents {c : ComplexShape ℤ} (hc : StepsByOne c)
    {S : Set T.ArcBox} {C : T.ArcBox → HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) c}
    (hC : ∀ j, boundedAbove (C j)) (hS : ∀ j ∈ S, IsCategorifiedProjector hc (C j))
    (hS' : ∀ j ∉ S, Nonempty (HomotopyEquiv (C j)
      (diagramComplex R c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))))) :
    Nonempty (HomotopyEquiv
      (shiftedComplex
        (ShiftedDotted.shiftBy R (s.length * m)
          ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative)))
        (c.next 0 * -((m * m : ℤ) * T.numNegative)) hc
        ((T.colouredArcs m).aboveComplexOp (T.isDrawable_colouredArcs m) hc (contents T R m hc C)
          (boundedAbove_contents T R m hc hC)))
      (complex R m hc ⟨T, S⟩).obj) := by
  classical
  have h : ∀ (p : Prop) [Decidable p] (D : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) c),
      (p → IsCategorifiedProjector hc D) → (¬ p → Nonempty (HomotopyEquiv D
        (diagramComplex R c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))))) →
      Nonempty (HomotopyEquiv D (if p then categorifiedProjector R hc m else
        diagramComplex R c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m)))) := by
    intro p _ D h h'
    split_ifs with hp
    exacts [(h hp).nonempty_homotopyEquiv (isCategorifiedProjector_categorifiedProjector R hc m),
      h' hp]
  exact nonempty_homotopyEquiv_shiftedComplex _ _ hc (nonempty_homotopyEquiv_boundedAboveOperation
    _ _ (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (T.isDrawable_colouredArcs m)) hc fun
    | Sum.inl _ => ⟨.refl _⟩
    | Sum.inr j => h _ _ (hS j) (hS' j))

/-- **One strand needs no projector**: for the colour one the complex does not depend on the set of
arcs, up to homotopy equivalence. -/
theorem nonempty_homotopyEquiv_complex_one {c : ComplexShape ℤ} (hc : StepsByOne c)
    (S S' : Set T.ArcBox) :
    Nonempty (HomotopyEquiv (complex ℤ 1 hc ⟨T, S⟩).obj (complex ℤ 1 hc ⟨T, S'⟩).obj) := by
  have key : ∀ S, Nonempty (HomotopyEquiv _ (complex ℤ 1 hc ⟨T, S⟩).obj) := fun S =>
    nonempty_homotopyEquiv_contents T ℤ 1 hc
      (C := fun _ => diagramComplex ℤ c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1)))
      (fun _ => boundedAbove_diagramComplex ℤ c _)
      (fun _ _ => UniversalProjectorSanity.isCategorifiedProjector_id hc le_rfl)
      fun _ _ => ⟨.refl _⟩
  exact ⟨(key S).some.symm.trans (key S').some⟩

open Limits in
/-- **Two strands need one**: on a circle the complex with the projector has homology outside
degree `0`, and that of the plain cable has none. -/
theorem isEmpty_homotopyEquiv_complex_circle :
    IsEmpty (HomotopyEquiv
      (complex ℚ 2 (Or.inr rfl : StepsByOne (ComplexShape.down ℤ))
        ⟨OrientedTangleDiagram.circles 1 fun _ => true, ∅⟩).obj
      (complex ℚ 2 (Or.inr rfl : StepsByOne (ComplexShape.down ℤ))
        ⟨OrientedTangleDiagram.circles 1 fun _ => true, Set.univ⟩).obj) := by
  refine ⟨fun e => ?_⟩
  let hc : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
  have hn : loop.numNegative = 0 := by decide +kernel
  have hz : ∀ p ≠ 0, IsEmpty ((complex ℚ 2 hc ⟨loop, ∅⟩).obj.X p).ι := fun p hp => ⟨fun x => by
    obtain ⟨w, hw⟩ : AboveIndex (holes ℚ 2 hc ⟨loop, ∅⟩)
      (p - (ComplexShape.down ℤ).next 0 * -((2 * 2 : ℤ) * loop.numNegative)) := x
    rw [hn, Nat.cast_zero, mul_zero, neg_zero, mul_zero, sub_zero] at hw
    refine hp (hw.symm.trans (Finset.sum_eq_zero fun c _ => ?_))
    rcases c with c | j
    · exact c.elim0
    · have key : ∀ D, D = diagramComplex ℚ (ComplexShape.down ℤ)
          (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 2)) →
          ∀ x : ComplexSummand D, (x.1 : ℤ) = 0 := by
        rintro _ rfl ⟨⟨q, _⟩, x⟩
        obtain ⟨u, hu, -, h⟩ := diagramComplex_summands (R := ℚ) (ComplexShape.down ℤ)
          (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 2))
        exact (congrArg Sigma.fst (h ⟨q, x⟩)).trans hu
      exact key _ (if_neg (Set.notMem_empty j)) _⟩
  have : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  have key : ∀ K L : CochainComplex (Mat_ (ShiftedDotted ℚ 0)) ℤ, HomotopyEquiv K L →
      (∀ p ≠ 0, IsEmpty (K.X p).ι) → L ≠ loop.colouredTangleComplex ℚ 2 := by
    rintro K _ e hK rfl
    have := hK (((0 : ℕ) : ℤ) + 2) (by decide)
    have h := finrank_colouredTangleComplex_loop (k := 0) Even.zero
    have i := ((fieldTheory (2 * ((0 : ℕ) : ℤ) + 2)).mapHomotopyEquiv e).toHomologyIso
      (((0 : ℕ) : ℤ) + 2)
    have := ModuleCat.isZero_iff_subsingleton.1 (IsZero.of_iso
      (ShortComplex.isZero_homology_of_isZero_X₂ _
        ((fieldTheory _).map_isZero (isZero_mat_of_isEmpty _))) i.symm)
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans h)
  exact key _ _ e.cochainReading (fun p hp => hz (-p) (neg_ne_zero.2 hp))
    (colouredTangleComplex_eq loop ℚ 2).symm

end Complex

end ProjectorDiagram

end FurtherTheorems.FramedTangle
