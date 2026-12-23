/-
Tests of the spaces of tangle diagrams and of tangles in a based disk.
-/
import Canon.BarNatan.TangleSpace
import Canon.Lemmas.BarNatan.QuotUpdate
import Canon.Lemmas.BarNatan.TangleKauffman
import Canon.Lemmas.BarNatan.TangleOrientable
import Canon.Lemmas.BarNatan.TangleRecord

/-!
# Tests of `BarNatan.TangleDiagram.RMove` and `BarNatan.TangleSpace`

The moves of tangle diagrams without directions:

* the three pictures in small disks are related by moves, forwards and backwards; a move can be
  made in a hole of a planar arc diagram, next to any diagram in another hole; a move between two
  diagrams is a move between any other records of them; forgetting the directions of an oriented
  move gives a move;
* the pictures in other positions: the curl on the other side of its strand and the second move
  with the other strand on top are other diagrams than the pictures, and are moves, made in a
  disk turned by a half turn;
* what a single move does: it changes the number of crossings by one or by two, or takes place
  among at least three crossings, and it changes neither the ends that the strands join nor the
  number of closed strands; so a strand is not related to itself, a crossing not to the crossing
  with the other strand on top, and the Hopf link not to the empty diagram; removing three curls
  is not one move.
* over and under in the moves: read off the pictures, the strand that stays on top in the second
  move is over at both crossings, and in both triangles of the third move the higher strand is
  over at each crossing; a move does not change the Kauffman bracket at a primitive sixth root
  of unity, which tells over from under.

The four spaces are `TangleSpace false (Sum.inl k)` (diagrams with `k` ends), `TangleSpace false
(Sum.inr s)` (oriented diagrams with ends as in `s`), `TangleSpace true (Sum.inl k)` (tangles) and
`TangleSpace true (Sum.inr s)` (oriented tangles).

* When two diagrams give the same point: in the spaces of diagrams iff they are records of one
  diagram, in the spaces of tangles iff a finite sequence of moves and of changes of the record
  leads from one to the other; the oriented tangles are `BarNatan.OrientedTangle`.
* The spaces of tangles are quotients of the spaces of diagrams, and forgetting the directions
  maps the oriented spaces to the spaces without directions; every diagram can be oriented.
* The local pictures of the three Reidemeister moves give equal tangles and different diagrams;
  a crossing and the crossing with the other strand on top are different diagrams; reversing a
  closed curve of the Hopf link gives another oriented diagram; a second record of the strand
  gives the same diagram.
* The number of crossings is defined on diagrams and not on tangles.  Tangles have strands that
  join ends, and closed strands: the two pairings of four ends are different tangles, a crossing
  is not a pairing, and the Hopf link is not the empty tangle.
* Tangles know over from under: a crossing and the crossing with the other strand on top are
  different tangles; two strands that cross twice with a different strand on top each time are
  not two strands that do not meet; the two triangles of the third move draw the same tangle
  only for the same heights of the three strands.
* Every planar arc diagram defines operations on the spaces of diagrams and on the spaces of
  tangles: the point drawn by a result of placing diagrams into its holes depends only on the
  points drawn by the pieces.
* A crossing and a pairing placed in the hole of a disk turned by a quarter turn give the
  crossing with the other strand on top and the other pairing: the base point tells a diagram
  from the diagram turned; two circles side by side and two nested circles are different
  diagrams.
-/

namespace BarNatan.TangleSpaceSanity

open BarNatan

/-! ### Moves of diagrams without directions -/

/-- The three pictures in small disks are related by moves: the curl, with either passage on
top, is removed and created, the two strands of which one passes over the other are separated,
and a strand is moved across the crossing of two others, for all heights of the three
strands. -/
theorem rMove_examples (b : Bool) (h : Equiv.Perm (Fin 3)) :
    (TangleDiagram.kink b).RMove TangleDiagram.strand ∧
    TangleDiagram.strand.RMove (TangleDiagram.kink b) ∧
    TangleDiagram.bigon.RMove TangleDiagram.parallel ∧
    (TangleDiagram.triangle h).RMove (TangleDiagram.triangle' h) :=
  ⟨.r1 b, (TangleDiagram.RMove.r1 b).symm, .r2, .r3 h⟩

/-- Forgetting the directions of the strands carries a Reidemeister move between oriented tangle
diagrams to a move between the diagrams without directions. -/
theorem rMove_of_oriented {s : List Bool} {U U' : OrientedTangleDiagram s} (h : U.RMove U') :
    U.toTangleDiagram.RMove U'.toTangleDiagram := by
  induction h with
  | r1 b a => exact .r1 b
  | r2 a c => exact .r2
  | r3 h a b c => exact .r3 h
  | symm _ ih => exact ih.symm
  | relabel _ hiso ih => exact ih.relabel hiso.toTangleDiagram
  | act D T T' i J ν hJ J' ν' hJ' _ hj ih =>
    exact .act D.toPlanarArcCode (fun j => (T j).toTangleDiagram)
      (fun j => (T' j).toTangleDiagram) i _ _
      (OrientedPlanarArcCode.isActOriented_composite hJ ν).isPlacement
      (OrientedPlanarArcCode.isActOriented_composite hJ' ν').isPlacement ih
      fun j hji => by rw [hj j hji]

/-- A move between two diagrams is a move between any other records of them. -/
theorem rMove_iso {k : ℕ} {T T' S S' : TangleDiagram k} (h : T.RMove T') (hT : T.Iso S)
    (hT' : T'.Iso S') : S.RMove S' :=
  ((h.relabel hT').symm.relabel hT).symm

/-- A move inside a larger diagram: the curl and the strand can be placed in the second of two
holes on a strand, whatever diagram `T` the first hole contains, and removing the curl there is
a move between any records of the two results. -/
theorem rMove_joinHoles (T : TangleDiagram 2) (b : Bool) :
    (∃ U, PlanarArcCode.joinHoles.IsPlacement ![T, TangleDiagram.kink b] U) ∧
    (∃ U', PlanarArcCode.joinHoles.IsPlacement ![T, TangleDiagram.strand] U') ∧
    ∀ U U' : TangleDiagram 2, PlanarArcCode.joinHoles.IsPlacement ![T, TangleDiagram.kink b] U →
      PlanarArcCode.joinHoles.IsPlacement ![T, TangleDiagram.strand] U' → U.RMove U' :=
  ⟨PlanarArcCode.joinHoles.exists_isPlacement _, PlanarArcCode.joinHoles.exists_isPlacement _,
    fun U U' hU hU' =>
      .act PlanarArcCode.joinHoles ![T, TangleDiagram.kink b] ![T, TangleDiagram.strand] 1 U U'
        hU hU' (.r1 b) fun j hj =>
          match j, hj with
          | 0, _ => rfl
          | 1, h => absurd rfl h⟩

/-! ### Moves in other positions of the small disk -/

/-- The wiring diagram with two ends and one hole with two marked points in which the end `0`
is joined to the marked point `1` of the hole and the end `1` to its marked point `0`. -/
def turnArcs : ArcDiagram (Fin 1) (fun _ => 2) 2 where
  pair := fun x => Sum.elim (fun q => Sum.inr ⟨0, Fin.rev q⟩) (fun y => Sum.inl (Fin.rev y.2)) x
  loops := 0

/-- The disk with two ends and one hole with two marked points that is turned by a half turn:
the base point of the hole lies on the side opposite to the base point of the disk. -/
def turn : PlanarArcCode (Fin 1) (fun _ => 2) 2 :=
  .mk turnArcs 2 (fun x => Sum.elim (fun q => q) (fun y => y.2) x) (fun c => c.elim 1 fun _ => 0)
    Fin.elim0

/-- A strand with a curl on the other side than in `BarNatan.TangleDiagram.kink`: the strand runs
from the end `0` through the crossing from the dart `0` to the dart `2`, comes back to it at the
dart `3` and leaves at the dart `1`.  The curl lies in the region `1`, on the side of the base
point, and the region `2` is its inside. -/
def kinkLeft (b : Bool) : TangleDiagram 2 :=
  TangleDiagram.ofTable 2 1 ![2, 3, 0, 1, 5, 4] (fun _ => b) 3 ![0, 1, 1, 0, 1, 2] 1

/-- The curl `kink b` seen in the disk turned by a half turn. -/
def turnKink (b : Bool) : TangleDiagram 2 :=
  TangleDiagram.ofTable 2 1 ![5, 2, 1, 4, 3, 0] (fun _ => b) 3 ![1, 0, 1, 0, 2, 0] 0

set_option maxRecDepth 100000 in
/-- Placing the curl into the disk turned by a half turn has a result that is a record of the
curl on the other side of the strand. -/
theorem exists_isPlacement_turn_kink (b : Bool) :
    ∃ U, turn.IsPlacement (fun _ => TangleDiagram.kink (!b)) U ∧ U.Iso (kinkLeft b) := by
  refine ⟨_, ⟨(turnKink (!b)).outside,
    ⟨ArcDiagram.ext (by revert b; decide) (by revert b; decide),
      Sum.elim (fun a : Fin 2 => (![1, 0] : Fin 2 → Fin 3) a)
        (fun y : (_ : Fin 1) × Fin 3 => y.2), ?_⟩, rfl⟩,
    Equiv.refl (Fin 1), fun _ => 1, Equiv.refl (Fin 0), Equiv.swap (0 : Fin 3) (1 : Fin 3), ?_⟩
  · refine ⟨fun r : Fin 3 => ⟨Sum.inr ⟨(0 : Fin 1), r⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      cases b <;> decide +kernel
  · cases b <;> decide +kernel

/-- A strand placed into the disk turned by a half turn gives the strand. -/
theorem exists_isPlacement_turn_strand :
    ∃ U, turn.IsPlacement (fun _ => TangleDiagram.strand) U ∧ U.Iso TangleDiagram.strand := by
  refine ⟨_, ⟨TangleDiagram.strand.outside,
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a) (fun y : (_ : Fin 1) × Fin 2 => Fin.rev y.2), ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 0), Equiv.refl (Fin 2), ?_⟩
  · refine ⟨fun r : Fin 2 => ⟨Sum.inl r, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      decide +kernel
  · decide +kernel

/-- The curl on the other side of its strand is removed and created by the first move, made in
a disk turned by a half turn. -/
theorem rMove_kinkLeft (b : Bool) :
    (kinkLeft b).RMove TangleDiagram.strand ∧ TangleDiagram.strand.RMove (kinkLeft b) := by
  obtain ⟨U, hU, hiso⟩ := exists_isPlacement_turn_kink b
  obtain ⟨U', hU', hiso'⟩ := exists_isPlacement_turn_strand
  have h1 : U.RMove U' :=
    .act turn (fun _ => TangleDiagram.kink (!b)) (fun _ => TangleDiagram.strand) 0 U U' hU hU'
      (.r1 (!b)) fun j hj => absurd (Subsingleton.elim j 0) hj
  have h2 : (kinkLeft b).RMove TangleDiagram.strand := ((h1.relabel hiso').symm.relabel hiso).symm
  exact ⟨h2, h2.symm⟩

/-- The number of marked points, ends and darts, that lie at the region of the base point of
the disk is the same in two records of one diagram. -/
theorem iso_card_base {k : ℕ} {T T' : TangleDiagram k} (h : T.Iso T') :
    Fintype.card {x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k // T.region x = T.base none} =
      Fintype.card
        {x : ArcEnd (Fin T'.numCrossings) (fun _ => 4) k // T'.region x = T'.base none} := by
  obtain ⟨e, r, -, eR, -, -, hregion, hbase, -⟩ := h
  refine Fintype.card_congr ((TangleDiagram.relabelEquiv e r).subtypeEquiv fun x => ?_)
  rw [show TangleDiagram.relabelEquiv e r x = TangleDiagram.relabel e r x from rfl, hregion, hbase]
  exact eR.injective.eq_iff.symm

/-- The curl on the other side of its strand is another diagram than the curl: one more of the
darts of its crossing lies at the region of the base point. -/
theorem kinkLeft_not_iso (b b' : Bool) : ¬ (kinkLeft b).Iso (TangleDiagram.kink b') := fun h => by
  have key := iso_card_base h
  revert key
  clear h
  revert b b'
  decide

/-- The wiring diagram with four ends and one hole with four marked points in which the end `q`
is joined to the marked point `q + 2` of the hole. -/
def turn4Arcs : ArcDiagram (Fin 1) (fun _ => 4) 4 where
  pair := fun x => Sum.elim (fun q => Sum.inr ⟨0, q + 2⟩) (fun y => Sum.inl (y.2 + 2)) x
  loops := 0

/-- The disk with four ends and one hole with four marked points that is turned by a half
turn. -/
def turn4 : PlanarArcCode (Fin 1) (fun _ => 4) 4 :=
  .mk turn4Arcs 4 (fun x => Sum.elim (fun q => q) (fun y => y.2 + 1) x)
    (fun c => c.elim 3 fun _ => 1) Fin.elim0

/-- The picture of the second move with the other strand on top: the strand between the ends
`0` and `3` passes under the strand between the ends `1` and `2` and back. -/
def bigonUnder : TangleDiagram 4 :=
  TangleDiagram.ofTable 4 2 ![4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3] ![true, false] 5
    ![0, 1, 2, 3, 3, 0, 1, 4, 3, 4, 1, 2] 3

/-- The picture of the second move seen in the disk turned by a half turn. -/
def turnBigon : TangleDiagram 4 :=
  TangleDiagram.ofTable 4 2 ![10, 11, 4, 5, 2, 3, 9, 8, 7, 6, 0, 1] ![false, true] 5
    ![2, 3, 0, 1, 3, 0, 1, 4, 3, 4, 1, 2] 1

set_option maxRecDepth 100000 in
/-- Placing the picture of the second move into the disk turned by a half turn has a result
that is a record of the picture with the other strand on top. -/
theorem exists_isPlacement_turn4_bigon :
    ∃ U, turn4.IsPlacement (fun _ => TangleDiagram.bigon) U ∧ U.Iso bigonUnder := by
  refine ⟨_, ⟨turnBigon.outside,
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 4 => (![2, 3, 0, 1] : Fin 4 → Fin 5) a)
        (fun y : (_ : Fin 1) × Fin 5 => y.2), ?_⟩, rfl⟩,
    Equiv.swap (0 : Fin 2) (1 : Fin 2), fun _ => 2, Equiv.refl (Fin 0),
    (⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩ : Fin 5 ≃ Fin 5), ?_⟩
  · refine ⟨fun r : Fin 5 => ⟨Sum.inr ⟨(0 : Fin 1), r⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
/-- Two parallel strands placed into the disk turned by a half turn give two parallel
strands. -/
theorem exists_isPlacement_turn4_parallel :
    ∃ U, turn4.IsPlacement (fun _ => TangleDiagram.parallel) U ∧ U.Iso TangleDiagram.parallel := by
  refine ⟨_, ⟨TangleDiagram.parallel.outside,
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 4 => (![0, 1, 0, 2] : Fin 4 → Fin 3) a)
        (fun y : (_ : Fin 1) × Fin 3 => (![0, 2, 1] : Fin 3 → Fin 3) y.2), ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 0), Equiv.refl (Fin 3), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · decide +kernel

/-- The second move with the other strand on top is a move: it is the second move made in a
disk turned by a half turn. -/
theorem rMove_bigonUnder : bigonUnder.RMove TangleDiagram.parallel := by
  obtain ⟨U, hU, hiso⟩ := exists_isPlacement_turn4_bigon
  obtain ⟨U', hU', hiso'⟩ := exists_isPlacement_turn4_parallel
  have h1 : U.RMove U' :=
    .act turn4 (fun _ => TangleDiagram.bigon) (fun _ => TangleDiagram.parallel) 0 U U' hU hU' .r2
      fun j hj => absurd (Subsingleton.elim j 0) hj
  exact ((h1.relabel hiso').symm.relabel hiso).symm

/-- The picture with the other strand on top is another diagram than the picture of the second
move: in the latter the strand from the end `0` first passes over, in the former under. -/
theorem bigonUnder_not_iso : ¬ bigonUnder.Iso TangleDiagram.bigon := fun h => by
  have h1 : TangleDiagram.bigon.IsOverAt 0 := by
    unfold TangleDiagram.IsOverAt
    decide
  have h2 : ¬ bigonUnder.IsOverAt 0 := by
    unfold TangleDiagram.IsOverAt
    decide
  exact h2 ((h.isOverAt_iff 0).2 h1)

/-! ### What a single move does -/

/-- What a single move does to the number of crossings: the first move changes it by one, the
second by two, and the third keeps it and takes place among at least three crossings. -/
theorem rMove_numCrossings {k : ℕ} {T T' : TangleDiagram k} (h : T.RMove T') :
    T.numCrossings = T'.numCrossings + 1 ∨ T.numCrossings = T'.numCrossings + 2 ∨
    T'.numCrossings = T.numCrossings + 1 ∨ T'.numCrossings = T.numCrossings + 2 ∨
    (T.numCrossings = T'.numCrossings ∧ 3 ≤ T.numCrossings) := by
  induction h with
  | r1 b => exact Or.inl (show (1 : ℕ) = 0 + 1 from rfl)
  | r2 => exact Or.inr (Or.inl (show (2 : ℕ) = 0 + 2 from rfl))
  | r3 h => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨show (3 : ℕ) = 3 from rfl, le_refl 3⟩)))
  | symm _ ih => omega
  | relabel _ hiso ih =>
    have h1 := hiso.numCrossings_eq
    omega
  | act D T T' i U U' hU hU' _ hj ih =>
    have h1 := hU.numCrossings_add hU' hj
    have h2 := hU.numCrossings_le i
    omega

/-- A move changes neither the ends that the strands join nor the number of closed strands. -/
theorem rMove_strandPair {k : ℕ} {T T' : TangleDiagram k} (h : T.RMove T') :
    T.strandPair = T'.strandPair ∧ T.numClosed = T'.numClosed := by
  induction h with
  | r1 b =>
    exact ⟨(TangleDiagram.ModelMove.r1 b).strandPair_eq,
      (TangleDiagram.ModelMove.r1 b).numClosed_eq⟩
  | r2 => exact ⟨TangleDiagram.ModelMove.r2.strandPair_eq, TangleDiagram.ModelMove.r2.numClosed_eq⟩
  | r3 h =>
    exact ⟨(TangleDiagram.ModelMove.r3 h).strandPair_eq,
      (TangleDiagram.ModelMove.r3 h).numClosed_eq⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | relabel _ hiso ih =>
    exact ⟨ih.1.trans (funext hiso.codeIso.strandPair_eq), ih.2.trans hiso.codeIso.numClosed_eq⟩
  | act D T T' i U U' hU hU' _ hj ih =>
    have h1 : ∀ j p, (T j).strandPair p = (T' j).strandPair p := fun j p => by
      by_cases hji : j = i
      · subst hji
        rw [ih.1]
      · rw [hj j hji]
    have h2 : ∀ j, (T j).numClosed = (T' j).numClosed := fun j => by
      by_cases hji : j = i
      · subst hji
        exact ih.2
      · rw [hj j hji]
    exact ⟨hU.strandPair_congr hU' h1, hU.numClosed_congr hU' h1 h2⟩

set_option maxRecDepth 100000 in
/-- Diagrams that are not related by a single move: a strand and itself; two curls; a crossing
and the crossing with the other strand on top; a crossing and the two strands of which one
passes over the other and back, whose strands join other ends; the Hopf link and the empty
diagram, which has no closed strand. -/
theorem not_rMove_examples (b b' o : Bool) :
    ¬ TangleDiagram.strand.RMove TangleDiagram.strand ∧
    ¬ (TangleDiagram.kink b).RMove (TangleDiagram.kink b') ∧
    ¬ (TangleDiagram.crossing true).RMove (TangleDiagram.crossing false) ∧
    ¬ (TangleDiagram.crossing o).RMove TangleDiagram.bigon ∧
    ¬ OrientedTangleDiagram.hopfCode.RMove TangleDiagram.empty := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := rMove_numCrossings h
    have h2 : TangleDiagram.strand.numCrossings = 0 := rfl
    omega
  · have h1 := rMove_numCrossings h
    have h2 : (TangleDiagram.kink b).numCrossings = 1 := rfl
    have h3 : (TangleDiagram.kink b').numCrossings = 1 := rfl
    omega
  · have h1 := rMove_numCrossings h
    have h2 : (TangleDiagram.crossing true).numCrossings = 1 := rfl
    have h3 : (TangleDiagram.crossing false).numCrossings = 1 := rfl
    omega
  · have h1 := congrFun (rMove_strandPair h).1 0
    rw [TangleDiagram.strandPair_values.2.2.2.2.1 o,
      (TangleDiagram.ModelMove.r2.strandPair_eq), TangleDiagram.strandPair_values.1] at h1
    exact absurd h1 (by decide)
  · have h1 := (rMove_strandPair h).2
    have h2 : OrientedTangleDiagram.hopfCode.numClosed = 2 := by decide +kernel
    rw [h2, TangleDiagram.strandPair_values.2.2.2.2.2] at h1
    exact absurd h1 (by decide)

/-- Three moves are not one move: a strand with three curls, two of them placed in the second
of two holes on the strand, and the strand without curls are results of placing diagrams in
the two holes, and removing all three curls is not a single move between any records of them,
although the diagram in each hole changes by a move or stays. -/
theorem not_rMove_threeKinks :
    (∃ X U U' : TangleDiagram 2,
      PlanarArcCode.joinHoles.IsPlacement (fun _ => TangleDiagram.kink true) X ∧
      PlanarArcCode.joinHoles.IsPlacement ![TangleDiagram.kink true, X] U ∧
      PlanarArcCode.joinHoles.IsPlacement (fun _ => TangleDiagram.strand) U') ∧
    ∀ X U U' : TangleDiagram 2,
      PlanarArcCode.joinHoles.IsPlacement (fun _ => TangleDiagram.kink true) X →
      PlanarArcCode.joinHoles.IsPlacement ![TangleDiagram.kink true, X] U →
      PlanarArcCode.joinHoles.IsPlacement (fun _ => TangleDiagram.strand) U' → ¬ U.RMove U' := by
  refine ⟨?_, fun X U U' hX hU hU' h => ?_⟩
  · obtain ⟨X, hX⟩ := PlanarArcCode.joinHoles.exists_isPlacement fun _ => TangleDiagram.kink true
    obtain ⟨U, hU⟩ := PlanarArcCode.joinHoles.exists_isPlacement ![TangleDiagram.kink true, X]
    obtain ⟨U', hU'⟩ := PlanarArcCode.joinHoles.exists_isPlacement fun _ => TangleDiagram.strand
    exact ⟨X, U, U', hX, hU, hU'⟩
  · have h1 := rMove_numCrossings h
    have h2 : X.numCrossings = 1 + 1 := hX.numCrossings_eq.trans (Fin.sum_univ_two _)
    have h3 : U.numCrossings = 1 + X.numCrossings :=
      hU.numCrossings_eq.trans (Fin.sum_univ_two _)
    have h4 : U'.numCrossings = 0 + 0 := hU'.numCrossings_eq.trans (Fin.sum_univ_two _)
    omega

/-! ### Over and under in the moves -/

/-- The over strands of the pictures of the second and the third move, read off the diagrams.
In the picture of the second move the strand between the ends `0` and `3` is over at the first
crossing that it meets from either end, and the strand between the ends `1` and `2` is under.
In both triangles of the third move, the strand from an end is over at the first crossing that
it meets iff it is higher than the strand that it meets there: before the move the strand from
the end `0` first meets the strand from the end `2`, after the move the strand from the end
`1`, and so on around the triangle. -/
theorem isOverAt_pictures (h : Equiv.Perm (Fin 3)) :
    (TangleDiagram.bigon.IsOverAt 0 ∧ ¬ TangleDiagram.bigon.IsOverAt 1 ∧
      ¬ TangleDiagram.bigon.IsOverAt 2 ∧ TangleDiagram.bigon.IsOverAt 3) ∧
    (((TangleDiagram.triangle h).IsOverAt 0 ↔ h 2 < h 0) ∧
      ((TangleDiagram.triangle h).IsOverAt 1 ↔ h 2 < h 1) ∧
      ((TangleDiagram.triangle h).IsOverAt 2 ↔ h 1 < h 2) ∧
      ((TangleDiagram.triangle h).IsOverAt 3 ↔ h 1 < h 0) ∧
      ((TangleDiagram.triangle h).IsOverAt 4 ↔ h 0 < h 1) ∧
      ((TangleDiagram.triangle h).IsOverAt 5 ↔ h 0 < h 2)) ∧
    ((TangleDiagram.triangle' h).IsOverAt 0 ↔ h 1 < h 0) ∧
      ((TangleDiagram.triangle' h).IsOverAt 1 ↔ h 0 < h 1) ∧
      ((TangleDiagram.triangle' h).IsOverAt 2 ↔ h 0 < h 2) ∧
      ((TangleDiagram.triangle' h).IsOverAt 3 ↔ h 2 < h 0) ∧
      ((TangleDiagram.triangle' h).IsOverAt 4 ↔ h 2 < h 1) ∧
      ((TangleDiagram.triangle' h).IsOverAt 5 ↔ h 1 < h 2) := by
  revert h
  decide +kernel

/-- A move does not change the Kauffman bracket at a primitive sixth root of unity: the sum
over the states of the diagram, each weighted by `A` to the number of its `0`-smoothings minus
the number of its `1`-smoothings, of the pairing of the ends by the arcs of the smoothing; which
smoothing of a crossing is the `0`-smoothing depends on the over strand. -/
theorem rMove_kauffmanSum {k : ℕ} {T T' : TangleDiagram k} (h : T.RMove T') :
    T.kauffmanSum = T'.kauffmanSum := by
  induction h with
  | r1 b => exact TangleDiagram.kauffmanSum_kink b
  | r2 => exact TangleDiagram.kauffmanSum_bigon
  | r3 h => exact TangleDiagram.kauffmanSum_triangle h
  | symm _ ih => exact ih.symm
  | relabel _ hiso ih => exact ih.trans hiso.codeIso.kauffmanSum_eq
  | act D T T' i U U' hU hU' _ hj ih =>
    exact hU.kauffmanSum_congr hU' fun j => by
      by_cases hji : j = i
      · subst hji
        exact ih
      · rw [hj j hji]

/-! ### When two diagrams give the same point -/

/-- In the space of diagrams with `k` ends, two records give the same point iff they are records
of one diagram. -/
theorem mk_false_eq_iff {k : ℕ} (T T' : TangleDiagram k) :
    TangleSpace.mk false T = TangleSpace.mk false T' ↔ T.Iso T' := by
  refine ⟨fun h => ?_, fun h => Quot.sound (Or.inl h)⟩
  have h1 : Relation.EqvGen (fun T T' : TangleDiagram k =>
      T.Iso T' ∨ (false = true ∧ T.RMove T')) T T' := Quot.eq.1 h
  exact TangleDiagram.iso_equivalence.eqvGen_iff.1
    (h1.mono fun _ _ h => h.elim id fun h => absurd h.1 (by decide))

/-- In the space of oriented diagrams with ends as in `s`, two records give the same point iff
they are records of one oriented diagram. -/
theorem mkOriented_false_eq_iff {s : List Bool} (U U' : OrientedTangleDiagram s) :
    TangleSpace.mkOriented false U = TangleSpace.mkOriented false U' ↔ U.Iso U' := by
  refine ⟨fun h => ?_, fun h => Quot.sound (Or.inl h)⟩
  have h1 : Relation.EqvGen (fun T T' : OrientedTangleDiagram s =>
      T.Iso T' ∨ (false = true ∧ T.RMove T')) U U' := Quot.eq.1 h
  have he : Equivalence (OrientedTangleDiagram.Iso (s := s)) :=
    ⟨OrientedTangleDiagram.Iso.refl, OrientedTangleDiagram.Iso.symm,
      OrientedTangleDiagram.Iso.trans⟩
  exact he.eqvGen_iff.1 (h1.mono fun _ _ h => h.elim id fun h => absurd h.1 (by decide))

/-- Two diagrams draw the same tangle iff a finite sequence of Reidemeister moves and of changes
of the record leads from one to the other. -/
theorem mk_true_eq_iff {k : ℕ} (T T' : TangleDiagram k) :
    TangleSpace.mk true T = TangleSpace.mk true T' ↔
      Relation.ReflTransGen (fun T T' : TangleDiagram k => T.Iso T' ∨ T.RMove T') T T' := by
  have : Std.Symm (fun T T' : TangleDiagram k => T.Iso T' ∨ T.RMove T') :=
    ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩
  rw [← Relation.EqvGen.eqvGen_eq_reflTransGen]
  have hr : (fun T T' : TangleDiagram k => T.Iso T' ∨ (true = true ∧ T.RMove T')) =
      fun T T' : TangleDiagram k => T.Iso T' ∨ T.RMove T' := by
    funext T T'
    simp
  rw [← hr]
  exact Quot.eq

/-- Two oriented diagrams draw the same oriented tangle iff they do so in
`BarNatan.OrientedTangle`. -/
theorem mkOriented_true_eq_iff {s : List Bool} (U U' : OrientedTangleDiagram s) :
    TangleSpace.mkOriented true U = TangleSpace.mkOriented true U' ↔
      OrientedTangle.mk U = OrientedTangle.mk U' := by
  have hr : (fun T T' : OrientedTangleDiagram s => T.Iso T' ∨ (true = true ∧ T.RMove T')) =
      fun T T' : OrientedTangleDiagram s => T.Iso T' ∨ T.RMove T' := by
    funext T T'
    simp
  constructor
  · intro h
    have h1 : Relation.EqvGen (fun T T' : OrientedTangleDiagram s =>
        T.Iso T' ∨ (true = true ∧ T.RMove T')) U U' := Quot.eq.1 h
    rw [hr] at h1
    exact Quot.eq.2 h1
  · intro h
    have h1 : Relation.EqvGen (fun T T' : OrientedTangleDiagram s =>
        T.Iso T' ∨ T.RMove T') U U' := Quot.eq.1 h
    rw [← hr] at h1
    exact Quot.eq.2 h1

/-- The space of oriented tangles with ends as in `s` is the type `BarNatan.OrientedTangle s`. -/
theorem tangleSpace_true_inr (s : List Bool) : TangleSpace true (Sum.inr s) = OrientedTangle s :=
  congrArg Quot (funext fun T => funext fun T' => propext (by simp))

/-- Every point of the spaces without directions is drawn by a diagram. -/
theorem exists_mk (moves : Bool) {k : ℕ} (x : TangleSpace moves (Sum.inl k)) :
    ∃ T : TangleDiagram k, TangleSpace.mk moves T = x :=
  Quot.exists_rep x

/-- Every point of the oriented spaces is drawn by an oriented diagram. -/
theorem exists_mkOriented (moves : Bool) {s : List Bool} (x : TangleSpace moves (Sum.inr s)) :
    ∃ U : OrientedTangleDiagram s, TangleSpace.mkOriented moves U = x :=
  Quot.exists_rep x

/-! ### Quotients and forgetting directions -/

/-- The tangles with `k` ends are a quotient of the diagrams with `k` ends: the tangle drawn by
a diagram depends only on the diagram up to planar isotopy, and every tangle is drawn. -/
theorem exists_quotient_map (k : ℕ) :
    ∃ π : TangleSpace false (Sum.inl k) → TangleSpace true (Sum.inl k),
      Function.Surjective π ∧ ∀ T, π (TangleSpace.mk false T) = TangleSpace.mk true T := by
  refine ⟨Quot.map id fun T T' h => h.elim Or.inl fun h => absurd h.1 (by decide), fun x => ?_,
    fun T => rfl⟩
  obtain ⟨T, rfl⟩ := exists_mk true x
  exact ⟨TangleSpace.mk false T, rfl⟩

/-- The oriented tangles are a quotient of the oriented diagrams. -/
theorem exists_quotient_map_oriented (s : List Bool) :
    ∃ π : TangleSpace false (Sum.inr s) → TangleSpace true (Sum.inr s),
      Function.Surjective π ∧
        ∀ U, π (TangleSpace.mkOriented false U) = TangleSpace.mkOriented true U := by
  refine ⟨Quot.map id fun T T' h => h.elim Or.inl fun h => absurd h.1 (by decide), fun x => ?_,
    fun T => rfl⟩
  obtain ⟨U, rfl⟩ := exists_mkOriented true x
  exact ⟨TangleSpace.mkOriented false U, rfl⟩

/-- Forgetting the directions of the strands maps oriented diagrams to diagrams and oriented
tangles to tangles. -/
theorem exists_forget (moves : Bool) (s : List Bool) :
    ∃ φ : TangleSpace moves (Sum.inr s) → TangleSpace moves (Sum.inl s.length),
      ∀ U, φ (TangleSpace.mkOriented moves U) = TangleSpace.mk moves U.toTangleDiagram :=
  ⟨Quot.map OrientedTangleDiagram.toTangleDiagram fun _ _ h =>
    h.elim (fun h => Or.inl h.toTangleDiagram) fun h => Or.inr ⟨h.1, rMove_of_oriented h.2⟩,
    fun _ => rfl⟩

/-- Every diagram without directions, and every tangle, can be oriented: it is obtained from an
oriented one, with some string of in and out symbols at the ends, by forgetting the
directions. -/
theorem exists_oriented (moves : Bool) {k : ℕ} (x : TangleSpace moves (Sum.inl k)) :
    ∃ (s : List Bool) (hs : s.length = k) (U : OrientedTangleDiagram s),
      TangleSpace.mk moves (hs ▸ U.toTangleDiagram) = x := by
  obtain ⟨T, rfl⟩ := exists_mk moves x
  obtain ⟨s, hs, U, hU⟩ := T.exists_oriented
  exact ⟨s, hs, U, by rw [hU]⟩

/-! ### The pictures of the Reidemeister moves -/

/-- The local pictures of the three Reidemeister moves draw equal tangles: a strand with a curl
and a strand; two strands of which one passes over the other and back and two parallel strands;
the two positions of a strand moved across a crossing, for all heights of the three strands. -/
theorem tangle_moves (b : Bool) (h : Equiv.Perm (Fin 3)) :
    TangleSpace.mk true (TangleDiagram.kink b) = TangleSpace.mk true TangleDiagram.strand ∧
    TangleSpace.mk true TangleDiagram.bigon = TangleSpace.mk true TangleDiagram.parallel ∧
    TangleSpace.mk true (TangleDiagram.triangle h) =
      TangleSpace.mk true (TangleDiagram.triangle' h) :=
  ⟨Quot.sound (Or.inr ⟨rfl, .r1 b⟩), Quot.sound (Or.inr ⟨rfl, .r2⟩),
    Quot.sound (Or.inr ⟨rfl, .r3 h⟩)⟩

/-- The same for oriented tangles, with the strands directed in any way. -/
theorem orientedTangle_moves (b a c : Bool) :
    TangleSpace.mkOriented true (OrientedTangleDiagram.kink b a) =
      TangleSpace.mkOriented true (OrientedTangleDiagram.strand a) ∧
    TangleSpace.mkOriented true (OrientedTangleDiagram.bigon a c) =
      TangleSpace.mkOriented true (OrientedTangleDiagram.parallel a c) :=
  ⟨Quot.sound (Or.inr ⟨rfl, .r1 b a⟩), Quot.sound (Or.inr ⟨rfl, .r2 a c⟩)⟩

/-- The pictures before and after the first and the second move are different diagrams: they
have different numbers of crossings. -/
theorem diagram_moves_ne (b : Bool) :
    TangleSpace.mk false (TangleDiagram.kink b) ≠ TangleSpace.mk false TangleDiagram.strand ∧
    TangleSpace.mk false TangleDiagram.bigon ≠ TangleSpace.mk false TangleDiagram.parallel :=
  ⟨fun h => absurd (show 1 = 0 from ((mk_false_eq_iff _ _).1 h).numCrossings_eq) (by decide),
    fun h => absurd (show 2 = 0 from ((mk_false_eq_iff _ _).1 h).numCrossings_eq) (by decide)⟩

/-- The pictures before and after the third move are different diagrams: after the move one more
marked point lies at the region of the base point. -/
theorem diagram_triangle_ne (h : Equiv.Perm (Fin 3)) :
    TangleSpace.mk false (TangleDiagram.triangle h) ≠
      TangleSpace.mk false (TangleDiagram.triangle' h) := fun hh => by
  have key := iso_card_base ((mk_false_eq_iff _ _).1 hh)
  revert key
  clear hh
  revert h
  decide

/-- The same for oriented diagrams. -/
theorem orientedDiagram_moves_ne (b a c : Bool) :
    TangleSpace.mkOriented false (OrientedTangleDiagram.kink b a) ≠
      TangleSpace.mkOriented false (OrientedTangleDiagram.strand a) ∧
    TangleSpace.mkOriented false (OrientedTangleDiagram.bigon a c) ≠
      TangleSpace.mkOriented false (OrientedTangleDiagram.parallel a c) :=
  ⟨fun h => absurd (show 1 = 0 from ((mkOriented_false_eq_iff _ _).1 h).numNegative_eq.1)
      (by decide),
    fun h => absurd (show 2 = 0 from ((mkOriented_false_eq_iff _ _).1 h).numNegative_eq.1)
      (by decide)⟩

/-! ### Diagrams -/

/-- A second record of the strand, with the regions numbered the other way round, is another
record and gives the same diagram. -/
theorem diagram_strandRenumbered :
    TangleDiagram.strandRenumbered ≠ TangleDiagram.strand ∧
    TangleSpace.mk false TangleDiagram.strandRenumbered =
      TangleSpace.mk false TangleDiagram.strand :=
  ⟨TangleDiagram.iso_strandRenumbered.1,
    ((mk_false_eq_iff _ _).2 TangleDiagram.iso_strandRenumbered.2).symm⟩

/-- A crossing and the crossing with the other strand on top are different diagrams. -/
theorem diagram_crossing_ne :
    TangleSpace.mk false (TangleDiagram.crossing true) ≠
      TangleSpace.mk false (TangleDiagram.crossing false) :=
  fun h => TangleDiagram.not_iso_crossing ((mk_false_eq_iff _ _).1 h)

/-- The base point of the disk places the closed curves: two circles side by side and two
circles of which one lies inside the other are different diagrams, although either picture has
two closed curves and three regions. -/
theorem diagram_circlePair_ne :
    TangleSpace.mk false (TangleDiagram.circlePair false) ≠
      TangleSpace.mk false (TangleDiagram.circlePair true) := fun h => by
  have key : ∀ (eL : Fin 2 ≃ Fin 2) (eR : Fin 3 ≃ Fin 3), (0 : Fin 3) = eR 0 →
      ¬ ∀ l : Fin 2, (![s(0, 1), s(1, 2)] : Fin 2 → Sym2 (Fin 3)) (eL l) =
        ((![s(0, 1), s(0, 2)] : Fin 2 → Sym2 (Fin 3)) l).map eR := by
    intro eL eR h0 hs
    have h1 := hs (eL.symm 1)
    rw [eL.apply_symm_apply] at h1
    have h3 : (0 : Fin 3) ∈
        ((![s(0, 1), s(0, 2)] : Fin 2 → Sym2 (Fin 3)) (eL.symm 1)).map eR := by
      rw [Sym2.mem_map]
      refine ⟨0, ?_, h0.symm⟩
      generalize eL.symm 1 = l
      fin_cases l <;> simp
    rw [← h1] at h3
    simp at h3
  obtain ⟨-, -, eL, eR, -, -, -, hbase, hsides⟩ := (mk_false_eq_iff _ _).1 h
  exact key eL eR hbase hsides

/-- The Hopf link and the Hopf link with one closed curve reversed are the same diagram without
directions and different oriented diagrams. -/
theorem orientedDiagram_hopf_ne :
    TangleSpace.mk false OrientedTangleDiagram.hopf.toTangleDiagram =
      TangleSpace.mk false OrientedTangleDiagram.hopfRev.toTangleDiagram ∧
    TangleSpace.mkOriented false OrientedTangleDiagram.hopf ≠
      TangleSpace.mkOriented false OrientedTangleDiagram.hopfRev :=
  ⟨rfl, fun h => OrientedTangleDiagram.hopf_not_iso.2 ((mkOriented_false_eq_iff _ _).1 h)⟩

/-- The number of crossings is a function on the space of diagrams. -/
theorem exists_numCrossings (k : ℕ) :
    ∃ f : TangleSpace false (Sum.inl k) → ℕ,
      ∀ T, f (TangleSpace.mk false T) = T.numCrossings :=
  ⟨Quot.lift TangleDiagram.numCrossings fun T T' h =>
    (h.elim id fun h => absurd h.1 (by decide)).numCrossings_eq, fun T => rfl⟩

/-- The number of crossings is not a function on the space of tangles. -/
theorem not_exists_numCrossings :
    ¬ ∃ f : TangleSpace true (Sum.inl 2) → ℕ,
      ∀ T, f (TangleSpace.mk true T) = T.numCrossings := fun ⟨f, hf⟩ => by
  have h1 := hf (TangleDiagram.kink true)
  rw [(tangle_moves true 1).1, hf] at h1
  exact absurd h1 (by decide)

/-! ### Tangles -/

/-- A tangle has strands that join its ends in pairs, and a number of closed strands. -/
theorem exists_strandPair (k : ℕ) :
    ∃ f : TangleSpace true (Sum.inl k) → (Fin k → Fin k) × ℕ,
      ∀ T, f (TangleSpace.mk true T) = (T.strandPair, T.numClosed) :=
  ⟨Quot.lift (fun T => (T.strandPair, T.numClosed)) fun T T' h => by
    rcases h with h | h
    · exact Prod.ext (funext h.codeIso.strandPair_eq) h.codeIso.numClosed_eq
    · exact Prod.ext (rMove_strandPair h.2).1 (rMove_strandPair h.2).2, fun T => rfl⟩

/-- The strands of the pictures: the two pairings of four ends without crossings, which have no
closed strands, and two strands that cross once. -/
theorem strandPair_values :
    TangleDiagram.parallel.strandPair = ![3, 2, 1, 0] ∧ TangleDiagram.parallel.numClosed = 0 ∧
    TangleDiagram.parallelTurned.strandPair = ![1, 0, 3, 2] ∧
    TangleDiagram.parallelTurned.numClosed = 0 ∧
    (∀ o, (TangleDiagram.crossing o).strandPair = ![2, 3, 0, 1]) :=
  ⟨TangleDiagram.strandPair_values.1, TangleDiagram.strandPair_values.2.1,
    TangleDiagram.strandPair_values.2.2.1, TangleDiagram.strandPair_values.2.2.2.1,
    TangleDiagram.strandPair_values.2.2.2.2.1⟩

/-- The two pairings of four ends are different tangles, although a quarter turn of the disk
carries one picture to the other: the base point tells them apart.  Two strands that cross once
draw neither. -/
theorem tangle_pairing_ne (o : Bool) :
    TangleSpace.mk true TangleDiagram.parallel ≠ TangleSpace.mk true TangleDiagram.parallelTurned ∧
    TangleSpace.mk true (TangleDiagram.crossing o) ≠ TangleSpace.mk true TangleDiagram.parallel ∧
    TangleSpace.mk true (TangleDiagram.crossing o) ≠
      TangleSpace.mk true TangleDiagram.parallelTurned := by
  obtain ⟨f, hf⟩ := exists_strandPair 4
  have hv := strandPair_values
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun x => (f x).1 0) h
    simp only [hf, hv.1, hv.2.2.1] at h1
    exact absurd h1 (by decide)
  · have h1 := congrArg (fun x => (f x).1 0) h
    simp only [hf, hv.1, hv.2.2.2.2 o] at h1
    exact absurd h1 (by decide)
  · have h1 := congrArg (fun x => (f x).1 0) h
    simp only [hf, hv.2.2.1, hv.2.2.2.2 o] at h1
    exact absurd h1 (by decide)

set_option maxRecDepth 100000 in
/-- The Hopf link, which has two closed strands, is not the empty tangle. -/
theorem tangle_hopf_ne :
    TangleSpace.mk true OrientedTangleDiagram.hopfCode ≠
      TangleSpace.mk true TangleDiagram.empty := by
  obtain ⟨f, hf⟩ := exists_strandPair 0
  intro h
  have h1 := congrArg (fun x => (f x).2) h
  simp only [hf] at h1
  have h2 : OrientedTangleDiagram.hopfCode.numClosed = 2 := by decide +kernel
  rw [h2, TangleDiagram.strandPair_values.2.2.2.2.2] at h1
  exact absurd h1 (by decide)

/-- The Kauffman bracket at a primitive sixth root of unity is a function on the space of
tangles. -/
theorem exists_kauffmanSum (k : ℕ) :
    ∃ f : TangleSpace true (Sum.inl k) → (Fin k → Fin k) → ZMod 7,
      ∀ T, f (TangleSpace.mk true T) = T.kauffmanSum :=
  ⟨Quot.lift TangleDiagram.kauffmanSum fun T T' h => by
    rcases h with h | h
    · exact h.codeIso.kauffmanSum_eq
    · exact rMove_kauffmanSum h.2, fun T => rfl⟩

/-- Tangles know over from under: a crossing and the crossing with the other strand on top are
different tangles, and two strands that cross twice, with a different strand on top each time,
are not the tangle of two strands that do not meet. -/
theorem tangle_crossing_ne :
    TangleSpace.mk true (TangleDiagram.crossing true) ≠
      TangleSpace.mk true (TangleDiagram.crossing false) ∧
    TangleSpace.mk true TangleDiagram.clasp ≠ TangleSpace.mk true TangleDiagram.parallel := by
  obtain ⟨f, hf⟩ := exists_kauffmanSum 4
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun x => f x ![1, 0, 3, 2]) h
    simp only [hf, TangleDiagram.kauffmanSum_crossing] at h1
    exact absurd h1 (by decide)
  · have h1 := congrArg (fun x => f x ![3, 2, 1, 0]) h
    simp only [hf, TangleDiagram.kauffmanSum_clasp.1, TangleDiagram.kauffmanSum_clasp.2] at h1
    exact absurd h1 (by decide)

/-- The third move needs the heights of its three strands: the triangle before the move with
the heights `h` and the triangle after the move with the heights `h'` draw the same tangle
exactly if `h = h'`.  So no crossing of either picture can be changed. -/
theorem tangle_triangle_eq_iff (h h' : Equiv.Perm (Fin 3)) :
    TangleSpace.mk true (TangleDiagram.triangle h) =
      TangleSpace.mk true (TangleDiagram.triangle' h') ↔ h = h' := by
  constructor
  · intro e
    obtain ⟨f, hf⟩ := exists_kauffmanSum 6
    have h1 := congrArg f e
    rw [hf, hf, ← TangleDiagram.kauffmanSum_triangle h'] at h1
    exact TangleDiagram.kauffmanSum_triangle_injective h1
  · rintro rfl
    exact (tangle_moves true h).2.2

/-! ### A crossing and a pairing in the hole of a planar arc diagram -/

/-- The wiring diagram with four ends and one hole with four marked points in which the end `q`
is joined to the marked point `q + 1` of the hole. -/
def quarterArcs : ArcDiagram (Fin 1) (fun _ => 4) 4 where
  pair := fun x => Sum.elim (fun q => Sum.inr ⟨0, q + 1⟩) (fun y => Sum.inl (y.2 + 3)) x
  loops := 0

/-- The disk with four ends and one hole with four marked points that is turned by a quarter
turn. -/
def quarter : PlanarArcCode (Fin 1) (fun _ => 4) 4 :=
  .mk quarterArcs 4 (fun x => Sum.elim (fun q => q) (fun y => y.2 + 2) x)
    (fun c => c.elim 3 fun _ => 2) Fin.elim0

/-- The crossing `crossing o` seen in the disk turned by a quarter turn: the end `q` is joined to
the dart `q + 1`. -/
def quarterCrossing (o : Bool) : TangleDiagram 4 :=
  TangleDiagram.ofTable 4 1 ![5, 6, 7, 4, 3, 0, 1, 2] (fun _ => o) 4 ![0, 1, 2, 3, 2, 3, 0, 1] 3

set_option maxRecDepth 100000 in
/-- Placing a crossing into the disk turned by a quarter turn has a result that is a record of
the crossing with the other strand on top. -/
theorem exists_isPlacement_quarter_crossing (o : Bool) :
    ∃ U, quarter.IsPlacement (fun _ => TangleDiagram.crossing o) U ∧
      U.Iso (TangleDiagram.crossing (!o)) := by
  refine ⟨_, ⟨(quarterCrossing o).outside,
    ⟨ArcDiagram.ext (by revert o; decide) (by revert o; decide),
      Sum.elim (fun a : Fin 4 => a)
        (fun y : (_ : Fin 1) × Fin 4 => (![3, 0, 1, 2] : Fin 4 → Fin 4) y.2), ?_⟩, rfl⟩,
    Equiv.refl (Fin 1), fun _ => 3, Equiv.refl (Fin 0), Equiv.refl (Fin 4), ?_⟩
  · refine ⟨fun r : Fin 4 => ⟨Sum.inl r, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      cases o <;> decide +kernel
  · cases o <;> decide +kernel

set_option maxRecDepth 100000 in
/-- Placing the pairing `parallel` into the disk turned by a quarter turn has a result that is a
record of the pairing `parallelTurned`. -/
theorem exists_isPlacement_quarter_parallel :
    ∃ U, quarter.IsPlacement (fun _ => TangleDiagram.parallel) U ∧
      U.Iso TangleDiagram.parallelTurned := by
  refine ⟨_, ⟨TangleDiagram.parallelTurned.outside,
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 4 => (![0, 1, 2, 1] : Fin 4 → Fin 3) a)
        (fun y : (_ : Fin 1) × Fin 3 => (![1, 0, 2] : Fin 3 → Fin 3) y.2), ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 0), Equiv.refl (Fin 3), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · decide +kernel

/-- **A planar arc diagram defines operations on the spaces of diagrams and of tangles**: a map
from the points of the spaces of its holes to the points of the space of the disk that sends
the points drawn by diagrams `T i` to the point drawn by every result of placing the `T i` into
the holes.  So the point drawn by a result depends only on the points drawn by the pieces:
on the diagrams, and with the moves on the tangles. -/
theorem exists_operation (moves : Bool) {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcCode (Fin d) ks k) :
    ∃ op : (∀ i, TangleSpace moves (Sum.inl (ks i))) → TangleSpace moves (Sum.inl k),
      ∀ (T : ∀ i, TangleDiagram (ks i)) (U : TangleDiagram k), D.IsPlacement T U →
        op (fun i => TangleSpace.mk moves (T i)) = TangleSpace.mk moves U := by
  have key : ∀ {T T' : ∀ i, TangleDiagram (ks i)} {U U' : TangleDiagram k}, D.IsPlacement T U →
      D.IsPlacement T' U' → (∀ i, TangleSpace.mk moves (T i) = TangleSpace.mk moves (T' i)) →
      TangleSpace.mk moves U = TangleSpace.mk moves U' := fun hU hU' h =>
    quot_mk_eq_of_update (A := D.IsPlacement)
      (r := fun i (T T' : TangleDiagram (ks i)) => T.Iso T' ∨ (moves = true ∧ T.RMove T'))
      (q := fun T T' : TangleDiagram k => T.Iso T' ∨ (moves = true ∧ T.RMove T'))
      D.exists_isPlacement (fun _ _ _ h h' => Or.inl (h.iso h'))
      (fun G i V V' U U' hr hU hU' => by
        rcases hr with hiso | ⟨hm, hmove⟩
        · refine Or.inl (hU.iso_congr hU' fun j => ?_)
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, Function.update_self]
            exact hiso
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
            exact TangleDiagram.Iso.refl _
        · refine Or.inr ⟨hm, TangleDiagram.RMove.act D _ _ i U U' hU hU' ?_ fun j hj => ?_⟩
          · rw [Function.update_self, Function.update_self]
            exact hmove
          · rw [Function.update_of_ne hj, Function.update_of_ne hj])
      hU hU' h
  exact ⟨fun x => TangleSpace.mk moves
      (Classical.choose (D.exists_isPlacement fun i => Quot.out (x i))),
    fun T U hU => key (Classical.choose_spec
      (D.exists_isPlacement fun i => Quot.out (TangleSpace.mk moves (T i)))) hU
      fun i => Quot.out_eq _⟩

/-- A crossing and a pairing placed in the hole of a planar arc diagram, a disk turned by a
quarter turn: both have results, the crossing becomes the crossing with the other strand on top,
which is another diagram, and the pairing `parallel` becomes the pairing `parallelTurned`, which
is another tangle.  The base point tells a diagram from the diagram turned. -/
theorem diagram_quarter (o : Bool) :
    (∃ U, quarter.IsPlacement (fun _ => TangleDiagram.crossing o) U) ∧
    (∃ V, quarter.IsPlacement (fun _ => TangleDiagram.parallel) V) ∧
    ∀ U V : TangleDiagram 4, quarter.IsPlacement (fun _ => TangleDiagram.crossing o) U →
      quarter.IsPlacement (fun _ => TangleDiagram.parallel) V →
      TangleSpace.mk false U = TangleSpace.mk false (TangleDiagram.crossing (!o)) ∧
      TangleSpace.mk false U ≠ TangleSpace.mk false (TangleDiagram.crossing o) ∧
      TangleSpace.mk false V = TangleSpace.mk false TangleDiagram.parallelTurned ∧
      TangleSpace.mk true V ≠ TangleSpace.mk true TangleDiagram.parallel := by
  obtain ⟨U₀, hU₀, hiso⟩ := exists_isPlacement_quarter_crossing o
  obtain ⟨V₀, hV₀, hiso'⟩ := exists_isPlacement_quarter_parallel
  refine ⟨⟨U₀, hU₀⟩, ⟨V₀, hV₀⟩, fun U V hU hV => ?_⟩
  have h1 : U.Iso (TangleDiagram.crossing (!o)) := (hU.iso hU₀).trans hiso
  have h2 : V.Iso TangleDiagram.parallelTurned := (hV.iso hV₀).trans hiso'
  refine ⟨(mk_false_eq_iff _ _).2 h1, fun h => ?_, (mk_false_eq_iff _ _).2 h2, fun h => ?_⟩
  · have h3 : (TangleDiagram.crossing (!o)).Iso (TangleDiagram.crossing o) :=
      h1.symm.trans ((mk_false_eq_iff _ _).1 h)
    cases o
    · exact TangleDiagram.not_iso_crossing h3
    · exact TangleDiagram.not_iso_crossing h3.symm
  · have h3 : TangleSpace.mk true V = TangleSpace.mk true TangleDiagram.parallelTurned :=
      Quot.sound (Or.inl h2)
    exact (tangle_pairing_ne true).1 (h.symm.trans h3)

end BarNatan.TangleSpaceSanity
