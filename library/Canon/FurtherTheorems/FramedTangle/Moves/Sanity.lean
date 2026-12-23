/-
Tests for framed Reidemeister moves between oriented tangle diagrams.
-/
import Canon.BarNatan.OrientedTangle.Sanity
import Canon.Lemmas.FurtherTheorems.FramedTangle.FramedMoves
import Canon.Lemmas.FurtherTheorems.FramedTangle.SelfWrithe
import Canon.FurtherTheorems.FramedTangle.Moves

/-!
# Tests: framed Reidemeister moves

* Moves: the second and the third move; two curls of opposite signs on a strand can be removed,
  in either order, and so can two curls on opposite sides of the strand.
* What does not change: the tangle and the writhe.  Hence a curl cannot be removed, nor can two
  curls of the same sign, and a positive curl cannot be turned into a negative one.
* The framing of every single strand does not change either: two curls of opposite signs on
  different strands cannot be removed.
* Among the usual moves exactly those that keep the writhe are framed.
* Framed tangles can be placed into the holes of planar arc diagrams.
-/

namespace FurtherTheorems.FramedTangle

open BarNatan BarNatan.OrientedTangleDiagram BarNatan.OrientedTangleDiagramSanity
  BarNatan.OrientedTangleSanity

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} {T T' : OrientedTangleDiagram s}

/-- To draw the same framed tangle is an equivalence relation. -/
theorem equivalence_framedReidemeisterEquivalent (s : List Bool) :
    Equivalence (FramedReidemeisterEquivalent (s := s)) :=
  Relation.EqvGen.is_equivalence _

/-! ### Placing diagrams into holes -/

/-- A framed move in one hole is a framed move of the whole diagram, up to the records. -/
theorem FramedMove.framedReidemeisterEquivalent (D : OrientedPlanarArcCode (Fin d) ss s)
    (T T' : ∀ i, OrientedTangleDiagram (ss i)) (i : Fin d) {U U' : OrientedTangleDiagram s}
    (hU : D.IsActOriented T U) (hU' : D.IsActOriented T' U') (h : FramedMove (T i) (T' i))
    (hne : ∀ j, j ≠ i → T j = T' j) : FramedReidemeisterEquivalent U U' := by
  obtain ⟨m, J, hJ⟩ := D.exists_isRegionGluing T
  obtain ⟨m', J', hJ'⟩ := D.exists_isRegionGluing T'
  have h1 := FramedMove.act D T T' i J (Fintype.equivFin (D.SeamLoop T)).symm hJ J'
    (Fintype.equivFin (D.SeamLoop T')).symm hJ' h hne
  exact .trans _ _ _ (.rel _ _ (.inl (hU.iso_composite hJ _)))
    (.trans _ _ _ (.rel _ _ (.inr h1)) (.symm _ _ (.rel _ _ (.inl (hU'.iso_composite hJ' _)))))

/-- **Framed tangles in a hole**: the diagram in one hole can be replaced by any other diagram of
the same framed tangle. -/
theorem FramedReidemeisterEquivalent.update (D : OrientedPlanarArcCode (Fin d) ss s)
    (G : ∀ j, OrientedTangleDiagram (ss j)) (i : Fin d) {V V' : OrientedTangleDiagram (ss i)}
    (h : FramedReidemeisterEquivalent V V') {U U' : OrientedTangleDiagram s}
    (hU : D.IsActOriented (Function.update G i V) U)
    (hU' : D.IsActOriented (Function.update G i V') U') : FramedReidemeisterEquivalent U U' := by
  induction h generalizing U U' with
  | rel V V' hVV' =>
    rcases hVV' with hiso | hmove
    · refine .rel _ _ (.inl (hU.iso_congr hU' fun j => ?_))
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        exact hiso
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact OrientedTangleDiagram.Iso.refl _
    · refine FramedMove.framedReidemeisterEquivalent D _ _ i hU hU' ?_ fun j hj => ?_
      · rw [Function.update_self, Function.update_self]
        exact hmove
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  | refl V => exact .rel _ _ (.inl (hU.iso hU'))
  | symm V V' _ ih => exact .symm _ _ (ih hU' hU)
  | trans V W X _ _ ih ih' =>
    obtain ⟨U'', hU''⟩ := D.exists_isActOriented (Function.update G i W)
    exact .trans _ _ _ (ih hU hU'') (ih' hU'' hU')

/-! ### Moves -/

/-- **The usual moves that keep the writhe are framed**: a single move that keeps the writhe is a
second or a third move. -/
theorem framedReidemeisterEquivalent_iff_of_rMove (h : RMove T T') :
    FramedReidemeisterEquivalent T T' ↔
      (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative := by
  refine ⟨fun h => h.mk_eq_and_writhe_eq.2, fun hw => ?_⟩
  induction h with
  | r1 b a => exact absurd hw (by revert a b; decide)
  | r2 a c => exact .rel _ _ (.inr (.r2 a c))
  | r3 h a b c => exact .rel _ _ (.inr (.r3 h a b c))
  | symm _ ih => exact .symm _ _ (ih hw.symm)
  | relabel _ h ih =>
    have hh := FramedReidemeisterEquivalent.mk_eq_and_writhe_eq (.rel _ _ (.inl h))
    exact .trans _ _ _ (ih (hw.trans hh.2.symm)) (.rel _ _ (.inl h))
  | act D T T' i J ν hJ J' ν' hJ' h hne ih =>
    have h1 := numPositive_composite D T J ν hJ
    have h2 := numPositive_composite D T' J' ν' hJ'
    have h3 := OrientedTangleDiagram.sum_add_eq_sum_add (fun j => (T j).numPositive)
      (fun j => (T' j).numPositive) i fun j hj => congrArg _ (hne j hj)
    have h4 := OrientedTangleDiagram.sum_add_eq_sum_add (fun j => (T j).numNegative)
      (fun j => (T' j).numNegative) i fun j hj => congrArg _ (hne j hj)
    have e : Function.update T i (T' i) = T' := funext fun j => by
      by_cases hj : j = i
      · subst hj
        exact Function.update_self ..
      · rw [Function.update_of_ne hj, hne j hj]
    refine .update D T i (ih (by omega)) ?_ ?_
    · rw [Function.update_eq_self]
      exact OrientedPlanarArcCode.isActOriented_composite hJ ν
    · rw [e]
      exact OrientedPlanarArcCode.isActOriented_composite hJ' ν'

/-- Two diagrams from which one move makes a strand, one after the other on a strand, are removed
together by the framed first move, provided that they have one positive and one negative
crossing. -/
theorem framedMove_twoHoles {P Q U : OrientedTangleDiagram [true, false]}
    (hP : RMove P (strand true)) (hQ : RMove Q (strand true))
    (hp : P.numPositive + Q.numPositive = 1) (hn : P.numNegative + Q.numNegative = 1)
    (hU : twoHoles.IsActOriented ![P, Q] U) : FramedMove U (strand true) := by
  obtain ⟨V, hV⟩ := twoHoles.exists_isActOriented ![strand true, Q]
  obtain ⟨W, hW, hiso⟩ := exists_isActOriented_twoHoles_strand
  refine .r1 (Q := V) (.act_of_isActOriented twoHoles _ _ 0 _ _ hU hV hP fun j hj => ?_)
    (.relabel (.act_of_isActOriented twoHoles _ _ 1 _ _ hV hW hQ fun j hj => ?_) hiso) ?_ ?_
  · match j, hj with
    | 0, h => exact absurd rfl h
    | 1, _ => rfl
  · match j, hj with
    | 0, _ => rfl
    | 1, h => exact absurd rfl h
  · rw [(isActOriented_numNegative hU).2, Fin.sum_univ_two]
    exact hp
  · rw [(isActOriented_numNegative hU).1, Fin.sum_univ_two]
    exact hn

/-- **Two curls of opposite signs** on a strand are removed by the framed first move, whichever of
them comes first, and whether they lie on one side of the strand or on both. -/
theorem framedMove_opposite_kinks (b : Bool) {U : OrientedTangleDiagram [true, false]} :
    (twoHoles.IsActOriented ![kink b true, kink (!b) true] U → FramedMove U (strand true)) ∧
    (twoHoles.IsActOriented ![kinkLeft b, kink b true] U → FramedMove U (strand true)) :=
  ⟨framedMove_twoHoles (.r1 b true) (.r1 (!b) true) (by revert b; decide) (by revert b; decide),
    framedMove_twoHoles (rMove_kinkLeft b).1 (.r1 b true) (by revert b; decide)
      (by revert b; decide)⟩

/-! ### What does not change -/

/-- A curl cannot be removed from a strand. -/
theorem not_framedReidemeisterEquivalent_kink (a b : Bool) :
    ¬ FramedReidemeisterEquivalent (kink b a) (strand a) := fun h =>
  (by decide : ∀ b a, ((kink b a).numPositive : ℤ) - (kink b a).numNegative ≠
    (strand a).numPositive - (strand a).numNegative) b a h.mk_eq_and_writhe_eq.2

/-- Two curls of the same sign cannot be removed, and a negative curl is not a positive one,
although the strands are not knotted. -/
theorem not_framedReidemeisterEquivalent_twoKinks :
    (¬ FramedReidemeisterEquivalent twoKinks (strand true) ∧
      OrientedTangle.mk twoKinks = OrientedTangle.mk (strand true)) ∧
    ¬ FramedReidemeisterEquivalent (kink true true) (kink false true) ∧
      OrientedTangle.mk (kink true true) = OrientedTangle.mk (kink false true) :=
  ⟨⟨fun h => absurd h.mk_eq_and_writhe_eq.2 (by decide), orientedTangle_twoKinks⟩,
    fun h => absurd h.mk_eq_and_writhe_eq.2 (by decide),
    (orientedTangle_kink true true).1.trans (orientedTangle_kink false true).1.symm⟩

/-- The arcs of `sideBySide`: two parallel strands, each of which passes through one hole. -/
def sideBySideArcs : ArcDiagram (Fin 2) (fun _ => 2) 4 where
  pair := fun x => match x with
    | Sum.inl 0 => Sum.inr ⟨0, 0⟩
    | Sum.inl 1 => Sum.inr ⟨1, 0⟩
    | Sum.inl 2 => Sum.inr ⟨1, 1⟩
    | Sum.inl 3 => Sum.inr ⟨0, 1⟩
    | Sum.inr ⟨0, 0⟩ => Sum.inl 0
    | Sum.inr ⟨0, 1⟩ => Sum.inl 3
    | Sum.inr ⟨1, 0⟩ => Sum.inl 1
    | Sum.inr ⟨1, 1⟩ => Sum.inl 2
  loops := 0

/-- The disk with two holes and two parallel strands: the strand from the end `0` to the end `3`
runs through the hole `0`, the strand from the end `1` to the end `2` through the hole `1`. -/
def sideBySide : OrientedPlanarArcCode (Fin 2) (fun _ => [true, false])
    [true, true, false, false] :=
  .mk (.mk sideBySideArcs 3 (fun x => Sum.elim (![0, 1, 0, 2] : Fin 4 → Fin 3)
    (fun y => (![![2, 0], ![0, 1]] : Fin 2 → Fin 2 → Fin 3) y.1 y.2) x)
    (fun c => c.elim 2 ![2, 0]) Fin.elim0) Fin.elim0 (fun l => l.elim0)

/-- **Every strand keeps its framing**: of two parallel strands one has a positive curl and the
other a negative one.  Framed moves cannot remove these curls, although the tangle and the writhe
are those of two strands without crossings. -/
theorem not_framedReidemeisterEquivalent_sideBySide (b : Bool)
    {U V : OrientedTangleDiagram [true, true, false, false]}
    (hU : sideBySide.IsActOriented ![kink b true, kink (!b) true] U)
    (hV : sideBySide.IsActOriented (fun _ => strand true) V) :
    ¬ FramedReidemeisterEquivalent U V ∧ OrientedTangle.mk U = OrientedTangle.mk V ∧
      (U.numPositive : ℤ) - U.numNegative = V.numPositive - V.numNegative := by
  refine ⟨fun h => ?_, OrientedTangle.mk_eq_of_isActOriented hU hV fun i => ?_, ?_⟩
  · obtain ⟨κ, hκ, -, h1⟩ := hU.exists_colouring_of_pieces
      (fun x y ε => if x && y then ε else 0)
      (κD := fun x => Sum.elim (![true, false, false, true] : Fin 4 → Bool) (fun y => y.1 = 0) x)
      (κs := fun j _ => decide (j = 0)) (by decide) (fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩)
      fun _ _ => rfl
    obtain ⟨κ', hκ', -, h2⟩ := h.exists_isStrandColouring hκ
    obtain ⟨-, κs', -, -, -, -, h3⟩ := hV.exists_colouring
      (fun x y ε => if x && y then ε else 0) hκ'
    have h4 := (h1.symm.trans (h2.symm.trans h3)).trans
      (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun c _ => c.elim0)
    revert h4
    clear * -
    revert b
    decide
  · match i with
    | 0 => exact (orientedTangle_kink b true).1
    | 1 => exact (orientedTangle_kink (!b) true).1
  · rw [(isActOriented_numNegative hU).1, (isActOriented_numNegative hU).2,
      (isActOriented_numNegative hV).1, (isActOriented_numNegative hV).2]
    clear * -
    revert b
    decide

end FurtherTheorems.FramedTangle
