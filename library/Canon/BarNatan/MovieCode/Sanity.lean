/-
Tests for the movie of link codes that underlies a movie of oriented tangle diagrams.
-/
import Canon.BarNatan.MovieCode
import Canon.BarNatan.Movie.Sanity
import Canon.Knot.Movie.Sanity

namespace BarNatan.MovieCodeSanity

open OrientedTangleDiagram (strand kink flat turnback)
open MovieSanity (alone aroundPair aroundRegion loop solo noPieces single empty circle Numbering
  actStep counts counts_frame)

attribute [local instance] movieQuiver Knot.movieQuiver

/-! ### Reading a step of codes -/

section Reading

variable {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y)

/-- The step keeps every crossing as it is: a dart before the step is related to the dart with
the same number at the crossing with the same number after it, and to no other dart. -/
abbrev KeepsDarts : Prop := ∀ x y, s.dart x y ↔ (y.1 : ℕ) = x.1 ∧ y.2 = x.2

/-- The step relates no dart before it to a dart after it. -/
abbrev KeepsNoDart : Prop := ∀ x y, ¬ s.dart x y

/-- The step relates no closed curve without crossings before it to a closed curve without
crossings after it. -/
abbrev KeepsNoLoop : Prop := ∀ n n', ¬ s.loop n n'

/-- The closed curve without crossings with the number `n` before the step is related to the
closed curve without crossings with the number `f n` after it, and to no other. -/
abbrev LoopsMove (f : ℕ → ℕ) : Prop := ∀ n n', s.loop n n' ↔ (n' : ℕ) = f n

/-- A closed curve without crossings before the step is related to the darts after it whose
number at their crossing satisfies `p`, and to no other dart. -/
abbrev LoopsJoin (p : ZMod 4 → Prop) : Prop := ∀ n y, s.loopDart n y ↔ p y.2

/-- The darts before the step whose number at their crossing satisfies `p` are related to the
closed curves without crossings after it, and no other dart is. -/
abbrev DartsLeave (p : ZMod 4 → Prop) : Prop := ∀ x n', s.dartLoop x n' ↔ p x.2

end Reading

/-! ### The kinds of the elementary string interactions -/

/-- The kinds of the nine elementary string interactions: the three Reidemeister moves and
their inverses are Reidemeister moves, whatever the crossing of the curl, the heights and the
directions of the strands; a birth is a birth, a death a death and a saddle a saddle. -/
theorem kind_examples (a b c : Bool) (h : Equiv.Perm (Fin 3)) :
    (LocalStep.r1 b a).kind = .reidemeister ∧ (LocalStep.r1Inv b a).kind = .reidemeister ∧
    (LocalStep.r2 a c).kind = .reidemeister ∧ (LocalStep.r2Inv a c).kind = .reidemeister ∧
    (LocalStep.r3 h a b c).kind = .reidemeister ∧
    (LocalStep.r3Inv h a b c).kind = .reidemeister ∧
    (LocalStep.birth b).kind = .birth ∧ (LocalStep.death b).kind = .death ∧
    (LocalStep.saddle a).kind = .saddle :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The kind of an elementary string interaction can be read off its two pictures: it is a
Reidemeister move exactly when one of the pictures has a crossing, a birth exactly when the
second picture has more closed curves without crossings than the first, a death exactly when it
has fewer, and a saddle exactly when neither picture has a crossing and both have as many
closed curves; it is never an isotopy of the plane. -/
theorem kind_iff {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L') :
    (σ.kind = .reidemeister ↔ L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) ∧
    (σ.kind = .birth ↔ L.arcs.loops < L'.arcs.loops) ∧
    (σ.kind = .death ↔ L'.arcs.loops < L.arcs.loops) ∧
    (σ.kind = .saddle ↔
      L.numCrossings = 0 ∧ L'.numCrossings = 0 ∧ L.arcs.loops = L'.arcs.loops) ∧
    σ.kind ≠ .isotopy := by
  cases σ <;> decide +revert

/-! ### The first Reidemeister move on a closed curl -/

/-- The wiring diagram of a planar arc diagram: its arcs between marked points and the number
of its closed arcs. -/
abbrev wires {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss []) :
    ArcDiagram (Fin d) (fun i => (ss i).length) ([] : List Bool).length :=
  D.toPlanarArcCode.toArcDiagram

/-- The strand, directed from the end `0` to the end `1`. -/
abbrev arc : OrientedTangleDiagram [true, false] := strand true

/-- The curl, directed from the end `0` to the end `1`. -/
abbrev curl (b : Bool) : OrientedTangleDiagram [true, false] := kink b true

/-- The planar arc diagram that closes a strand up. -/
abbrev hoop : OrientedPlanarArcCode (Fin (0 + 1)) (alone [true, false]) [] := loop true

/-- The first Reidemeister move on the closed curl, for any numberings of the two records: the
curl is removed, and a circle is left. -/
def uncurlStep (b : Bool) (N : Numbering hoop (solo (curl b))) (N' : Numbering hoop (solo arc)) :
    MovieStep N.frame N'.frame :=
  actStep hoop (.r1 b true) noPieces N N'

/-- The closed curl has one crossing and no closed curve without crossings; the closed strand
has no crossing and is one closed curve. -/
theorem count_closed : ∀ b,
    counts hoop (solo (curl b)) = (1, 0) ∧ counts hoop (solo arc) = (0, 1) := by
  decide +kernel

/-- Two marked points of `D` and of the pieces placed into its holes lie on the same curve made
of arcs of `D`, arcs of the pieces and seams. -/
abbrev OnCurve {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0)
    (P : ∀ i, TangleDiagram (ks i))
    (z w : ArcDiagram.SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4)) :
    Prop :=
  (curveSetoid (ArcDiagram.substArc_involutive D fun i => (P i).arcs)
    (ArcDiagram.substSeam_involutive (ι := Fin d) (ks := ks) (k := 0)
      (κ := fun i => Fin (P i).numCrossings) (ls := fun _ _ => 4))).r z w

/-- The marked point `z₀` of `D` lies on every closed curve made of arcs of `D` and of the
pieces: every marked point on a curve without ends lies on the curve through `z₀`. -/
abbrev OnEveryLoop {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0)
    (P : ∀ i, TangleDiagram (ks i)) (z₀ : ArcEnd (Fin d) ks 0) : Prop :=
  ∀ z, (∀ x, OnCurve D P x z → ArcDiagram.substSeam x ≠ x) → OnCurve D P z (Sum.inl z₀)

/-- If a composite diagram has exactly one closed curve made of arcs of `D` and of the pieces,
and `z₀` is a marked point of `D` on it, then, whatever the numbering, that closed curve is
related to a dart exactly when a marked point of `D` on the curve lies on the strand of the
dart. -/
theorem loopOnStrand_iff {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0)
    (P P' : ∀ i, TangleDiagram (ks i))
    (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)
    (through : Bool) (n : Fin (D.subst fun i => (P i).arcs).loops)
    (y : Fin (∑ i, (P' i).numCrossings) × ZMod 4)
    (hcard : Fintype.card (D.SubstLoop fun i => (P i).arcs) = 1) (z₀ : ArcEnd (Fin d) ks 0)
    (hc : OnEveryLoop D P z₀) (hn : (n : ℕ) = D.loops + ∑ i, (P i).arcs.loops) :
    D.LoopOnStrand P P' ν through n y ↔
      ∃ z : ArcEnd (Fin d) ks 0, OnCurve D P (Sum.inl z) (Sum.inl z₀) ∧
        D.OnStrand P' through (Sum.inl z) (ArcDiagram.dartPoint P' y) := by
  constructor
  · rintro ⟨q, z, -, hz, h⟩
    exact ⟨z, hc _ fun x hx => (ν q).2 x ((Quotient.sound (s := curveSetoid _ _) hx).trans hz),
      h⟩
  · rintro ⟨z, hz, h⟩
    obtain ⟨w, hw⟩ := Quotient.exists_rep (ν ⟨0, by omega⟩).1
    refine ⟨⟨0, by omega⟩, z, by simpa using hn, ?_, h⟩
    rw [← hw]
    have hw' := hc w fun x hx =>
      (ν ⟨0, by omega⟩).2 x ((Quotient.sound (s := curveSetoid _ _) hx).trans hw)
    exact Quotient.sound (s := curveSetoid _ _)
      ((curveSetoid _ _).trans hz ((curveSetoid _ _).symm hw'))

set_option synthInstance.maxSize 1024 in
/-- The closed strand is one closed curve, through the marked point `0` of the hole; with the
strands followed through the crossings, that marked point lies on the strand of every dart of
the closed curl, and with the strands ending at the crossings only on the strands of the darts
`0` and `3`. -/
theorem onStrand_closed : (Fintype.card ((wires hoop).SubstLoop fun j =>
        (pieces arc noPieces j).arcs) = 1 ∧
      OnEveryLoop (wires hoop) (pieces arc noPieces) (Sum.inr ⟨0, (0 : Fin 2)⟩) ∧
      0 = (wires hoop).loops + ∑ i, (pieces arc noPieces i).arcs.loops) ∧
    ∀ (b : Bool) (x : Fin (∑ j, (pieces (curl b) noPieces j).numCrossings) × ZMod 4),
      (∃ z, OnCurve (wires hoop) (pieces arc noPieces) (Sum.inl z)
          (Sum.inl (Sum.inr ⟨0, (0 : Fin 2)⟩)) ∧
        (wires hoop).OnStrand (pieces (curl b) noPieces) true (Sum.inl z)
          (ArcDiagram.dartPoint (pieces (curl b) noPieces) x)) ∧
      ((∃ z, OnCurve (wires hoop) (pieces arc noPieces) (Sum.inl z)
          (Sum.inl (Sum.inr ⟨0, (0 : Fin 2)⟩)) ∧
        (wires hoop).OnStrand (pieces (curl b) noPieces) false (Sum.inl z)
          (ArcDiagram.dartPoint (pieces (curl b) noPieces) x)) ↔ x.2 = 0 ∨ x.2 = 3) := by
  decide +kernel

/-- The first Reidemeister move that removes the curl of the closed curl, whatever the
numberings of the regions and of the closed curves: it is a Reidemeister move; no dart is kept,
and there is no closed curve without crossings before it; every dart of the crossing is related
to the circle that is left, since the whole curve through the crossing has become that
circle. -/
theorem toKnot_uncurl (b : Bool) (N : Numbering hoop (solo (curl b)))
    (N' : Numbering hoop (solo arc)) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (uncurlStep b N N')).toKnot = (Knot.Movie.nil _).snoc s ∧
      s.kind = .reidemeister ∧ KeepsNoDart s ∧ KeepsNoLoop s ∧
      LoopsJoin s (fun _ => False) ∧ DartsLeave s (fun _ => True) := by
  have hc := (counts_frame N).trans (count_closed b).1
  have hc' := (counts_frame N').trans (count_closed b).2
  refine ⟨(uncurlStep b N N').toKnot, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact (Fin.cast (Prod.mk.inj hc').1 y.1).elim0
  · intro n n'
    exact (Fin.cast (Prod.mk.inj hc).2 n).elim0
  · intro n y
    exact (Fin.cast (Prod.mk.inj hc).2 n).elim0
  · intro x n'
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := onStrand_closed
    exact iff_of_true ((loopOnStrand_iff (wires hoop) (pieces arc noPieces)
      (pieces (curl b) noPieces) N'.seam true n'
      x h1 _ h2 ((Nat.lt_one_iff.1 (lt_of_lt_of_eq n'.isLt
        (Prod.mk.inj hc').2)).trans h3)).2 (h4 b x).1) trivial

/-- The first Reidemeister move on the circle, for any numberings of the two records: a curl is
added. -/
def curlStep (b : Bool) (N : Numbering hoop (solo arc)) (N' : Numbering hoop (solo (curl b))) :
    MovieStep N.frame N'.frame :=
  actStep hoop (.r1Inv b true) noPieces N N'

/-- The first Reidemeister move that adds a curl to the circle, whatever the numberings of the
regions and of the closed curves: it is a Reidemeister move; no dart and no closed curve
without crossings is kept; the circle is related to all four darts of the new crossing, which
lie on it. -/
theorem toKnot_curl (b : Bool) (N : Numbering hoop (solo arc))
    (N' : Numbering hoop (solo (curl b))) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (curlStep b N N')).toKnot = (Knot.Movie.nil _).snoc s ∧
      s.kind = .reidemeister ∧ KeepsNoDart s ∧ KeepsNoLoop s ∧
      LoopsJoin s (fun _ => True) ∧ DartsLeave s (fun _ => False) := by
  have hc := (counts_frame N).trans (count_closed b).2
  have hc' := (counts_frame N').trans (count_closed b).1
  refine ⟨(curlStep b N N').toKnot, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact (Fin.cast (Prod.mk.inj hc).1 x.1).elim0
  · intro n n'
    exact (Fin.cast (Prod.mk.inj hc').2 n').elim0
  · intro n y
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := onStrand_closed
    exact iff_of_true ((loopOnStrand_iff (wires hoop) (pieces arc noPieces)
      (pieces (curl b) noPieces) N.seam true n y
      h1 _ h2 ((Nat.lt_one_iff.1 (lt_of_lt_of_eq n.isLt
        (Prod.mk.inj hc).2)).trans h3)).2 (h4 b y).1) trivial
  · intro x n'
    exact (Fin.cast (Prod.mk.inj hc').2 n').elim0

/-! ### A saddle next to a crossing -/

/-- The strings of the holes of an arc diagram with the hole `0` and one more hole, which
carries an incoming and an outgoing marked point. -/
abbrev beside (s₀ : List Bool) : Fin (1 + 1) → List Bool :=
  withActiveString s₀ fun _ : Fin 1 => [true, false]

/-- The family of pieces outside the hole `0` that consists of one diagram with two ends. -/
abbrev onePiece (K : OrientedTangleDiagram [true, false]) :
    ∀ j : Fin 1, OrientedTangleDiagram ((fun _ : Fin 1 => [true, false]) j) :=
  fun _ => K

/-- The arcs of an arc diagram without outer marked points that has the hole `0` and one more
hole with two marked points, given by a table: the marked points of the hole `0` are the left
summands and those of the other hole the right summands. -/
def besidePair {s₀ : List Bool} (f : Fin s₀.length ⊕ Fin 2 → Fin s₀.length ⊕ Fin 2) :
    ArcEnd (Fin (1 + 1)) (fun j => (beside s₀ j).length) ([] : List Bool).length →
      ArcEnd (Fin (1 + 1)) (fun j => (beside s₀ j).length) ([] : List Bool).length
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ =>
    Sum.elim (fun p' => Sum.inr ⟨0, p'⟩) (fun p' => Sum.inr ⟨1, p'⟩) (f (Sum.inl p))
  | Sum.inr ⟨⟨1, _⟩, p⟩ =>
    Sum.elim (fun p' => Sum.inr ⟨0, p'⟩) (fun p' => Sum.inr ⟨1, p'⟩) (f (Sum.inr p))
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

/-- The regions at the marked points of a planar arc diagram without outer marked points that
has the hole `0` and one more hole with two marked points, given by a table: the piece of the
boundary of a hole that ends at a marked point, counterclockwise, borders the region that the
table gives for that point. -/
def besideRegion {s₀ : List Bool} {n : ℕ} (f : Fin s₀.length ⊕ Fin 2 → Fin n) :
    ArcEnd (Fin (1 + 1)) (fun j => (beside s₀ j).length) ([] : List Bool).length → Fin n
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => f (Sum.inl p)
  | Sum.inr ⟨⟨1, _⟩, p⟩ => f (Sum.inr p)
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

/-- The planar arc diagram with a hole `0` carrying four marked points and a second hole
carrying two: an arc joins the points `0` and `3` of the hole `0`, and two arcs join its points
`1` and `2` to the two points of the second hole.  The region `0` lies between the first arc
and the hole `0`, the region `1` between the other two arcs, and the region `2` borders the
outer circle. -/
def mergeInto : OrientedPlanarArcCode (Fin (1 + 1)) (beside [true, false, true, false]) [] :=
  .mk (.mk { pair := besidePair (s₀ := [true, false, true, false])
               (Sum.elim ![Sum.inl 3, Sum.inr 0, Sum.inr 1, Sum.inl 0] ![Sum.inl 1, Sum.inl 2])
             loops := 0 } 3
    (besideRegion (s₀ := [true, false, true, false]) (Sum.elim ![0, 2, 1, 2] ![1, 2]))
    (fun c => c.elim 2 ![0, 1]) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The saddle that merges a circle into the closed curl, for any numberings of the two
records: one of the two parallel strands is closed up to a circle, the other one by the curl,
and they are reconnected. -/
def mergeStep (b : Bool)
    (N : Numbering mergeInto (withActive (flat true) (onePiece (curl b))))
    (N' : Numbering mergeInto (withActive (turnback true) (onePiece (curl b)))) :
    MovieStep N.frame N'.frame :=
  actStep mergeInto (.saddle true) (onePiece (curl b)) N N'

/-- Before the saddle the diagram has one crossing and one closed curve without crossings, the
circle; after it, one crossing and no such curve. -/
theorem count_merge : ∀ b,
    counts mergeInto (withActive (flat true) (onePiece (curl b))) = (1, 1) ∧
    counts mergeInto (withActive (turnback true) (onePiece (curl b))) = (1, 0) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The darts of the curl beside the saddle are kept: a dart before the saddle is related to the
same dart of the same crossing after it, and to no other. -/
theorem actDart_merge : ∀ (b : Bool)
    (x : Fin (∑ j, (pieces (flat true) (onePiece (curl b)) j).numCrossings) × ZMod 4)
    (y : Fin (∑ j, (pieces (turnback true) (onePiece (curl b)) j).numCrossings) × ZMod 4),
    actDart (flat true) (turnback true) (onePiece (curl b)) x y ↔
      (y.1 : ℕ) = x.1 ∧ y.2 = x.2 := by
  unfold actDart
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- Before the saddle the composite has one closed curve made of arcs, the circle, which passes
through the marked point `0` of the hole `0`; after the saddle the marked points of that circle
lie on the arc of the curl between its darts `0` and `3`, and not on the arc between its darts
`1` and `2`. -/
theorem onStrand_merge : ∀ b : Bool,
    (Fintype.card ((wires mergeInto).SubstLoop fun j =>
        (pieces (flat true) (onePiece (curl b)) j).arcs) = 1 ∧
      OnEveryLoop (wires mergeInto) (pieces (flat true) (onePiece (curl b)))
        (Sum.inr ⟨0, (0 : Fin 4)⟩) ∧
      0 = (wires mergeInto).loops + ∑ i, (pieces (flat true) (onePiece (curl b)) i).arcs.loops) ∧
    ∀ y : Fin (∑ j, (pieces (turnback true) (onePiece (curl b)) j).numCrossings) × ZMod 4,
      (∃ z, OnCurve (wires mergeInto) (pieces (flat true) (onePiece (curl b))) (Sum.inl z)
          (Sum.inl (Sum.inr ⟨0, (0 : Fin 4)⟩)) ∧
        (wires mergeInto).OnStrand (pieces (turnback true) (onePiece (curl b))) false (Sum.inl z)
          (ArcDiagram.dartPoint (pieces (turnback true) (onePiece (curl b))) y)) ↔
      y.2 = 0 ∨ y.2 = 3 := by
  decide +kernel

/-- The saddle that merges a circle into the closed curl, whatever the numberings of the
regions and of the closed curves: it is a saddle; every dart of the curl is kept; the circle is
no longer a closed curve without crossings, and it is related to the darts `0` and `3` of the
crossing, the two ends of the arc of the curl to which it has been joined, and not to the darts
`1` and `2`. -/
theorem toKnot_merge (b : Bool)
    (N : Numbering mergeInto (withActive (flat true) (onePiece (curl b))))
    (N' : Numbering mergeInto (withActive (turnback true) (onePiece (curl b)))) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (mergeStep b N N')).toKnot = (Knot.Movie.nil _).snoc s ∧ s.kind = .saddle ∧
      KeepsDarts s ∧ KeepsNoLoop s ∧ LoopsJoin s (fun p => p = 0 ∨ p = 3) ∧
      DartsLeave s (fun _ => False) := by
  have hc := (counts_frame N).trans (count_merge b).1
  have hc' := (counts_frame N').trans (count_merge b).2
  refine ⟨(mergeStep b N N').toKnot, rfl, rfl, actDart_merge b, ?_, ?_, ?_⟩
  · intro n n'
    exact (Fin.cast (Prod.mk.inj hc').2 n').elim0
  · intro n y
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := onStrand_merge b
    exact (loopOnStrand_iff (wires mergeInto) (pieces (flat true) (onePiece (curl b)))
      (pieces (turnback true) (onePiece (curl b))) N.seam false n y h1 _ h2
      ((Nat.lt_one_iff.1 (lt_of_lt_of_eq n.isLt (Prod.mk.inj hc).2)).trans h3)).trans (h4 y)
  · intro x n'
    exact (Fin.cast (Prod.mk.inj hc').2 n').elim0

/-- The planar arc diagram with a hole `0` carrying four marked points and a second hole
carrying two: an arc joins the points `0` and `1` of the hole `0`, and two arcs join its points
`2` and `3` to the two points of the second hole.  The region `0` lies between the first arc
and the hole `0`, the region `1` between the other two arcs, and the region `2` borders the
outer circle. -/
def splitOff : OrientedPlanarArcCode (Fin (1 + 1)) (beside [true, false, true, false]) [] :=
  .mk (.mk { pair := besidePair (s₀ := [true, false, true, false])
               (Sum.elim ![Sum.inl 1, Sum.inl 0, Sum.inr 1, Sum.inr 0] ![Sum.inl 3, Sum.inl 2])
             loops := 0 } 3
    (besideRegion (s₀ := [true, false, true, false]) (Sum.elim ![2, 0, 2, 1] ![2, 1]))
    (fun _ => 2) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The saddle that splits a circle off the closed curl, for any numberings of the two records:
the two parallel strands, which lie on the outer arc of the closed curl, are reconnected. -/
def splitStep (b : Bool)
    (N : Numbering splitOff (withActive (flat true) (onePiece (curl b))))
    (N' : Numbering splitOff (withActive (turnback true) (onePiece (curl b)))) :
    MovieStep N.frame N'.frame :=
  actStep splitOff (.saddle true) (onePiece (curl b)) N N'

/-- Before the saddle the diagram has one crossing and no closed curve without crossings; after
it, one crossing and one such curve, the circle. -/
theorem count_split : ∀ b,
    counts splitOff (withActive (flat true) (onePiece (curl b))) = (1, 0) ∧
    counts splitOff (withActive (turnback true) (onePiece (curl b))) = (1, 1) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- After the saddle the composite has one closed curve made of arcs, the circle, which passes
through the marked point `0` of the hole `0`; before the saddle the marked points of that circle
lie on the arc of the curl between its darts `0` and `3`, and not on the arc between its darts
`1` and `2`. -/
theorem onStrand_split : ∀ b : Bool,
    (Fintype.card ((wires splitOff).SubstLoop fun j =>
        (pieces (turnback true) (onePiece (curl b)) j).arcs) = 1 ∧
      OnEveryLoop (wires splitOff) (pieces (turnback true) (onePiece (curl b)))
        (Sum.inr ⟨0, (0 : Fin 4)⟩) ∧
      0 = (wires splitOff).loops +
        ∑ i, (pieces (turnback true) (onePiece (curl b)) i).arcs.loops) ∧
    ∀ x : Fin (∑ j, (pieces (flat true) (onePiece (curl b)) j).numCrossings) × ZMod 4,
      (∃ z, OnCurve (wires splitOff) (pieces (turnback true) (onePiece (curl b))) (Sum.inl z)
          (Sum.inl (Sum.inr ⟨0, (0 : Fin 4)⟩)) ∧
        (wires splitOff).OnStrand (pieces (flat true) (onePiece (curl b))) false (Sum.inl z)
          (ArcDiagram.dartPoint (pieces (flat true) (onePiece (curl b))) x)) ↔
      x.2 = 0 ∨ x.2 = 3 := by
  decide +kernel

/-- The saddle that splits a circle off the closed curl, whatever the numberings of the regions
and of the closed curves: it is a saddle; there is no closed curve without crossings before it,
and the new circle is related to the darts `0` and `3` of the crossing, the two ends of the arc
of the curl off which it has been split, and not to the darts `1` and `2`. -/
theorem toKnot_split (b : Bool)
    (N : Numbering splitOff (withActive (flat true) (onePiece (curl b))))
    (N' : Numbering splitOff (withActive (turnback true) (onePiece (curl b)))) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (splitStep b N N')).toKnot = (Knot.Movie.nil _).snoc s ∧ s.kind = .saddle ∧
      KeepsNoLoop s ∧ LoopsJoin s (fun _ => False) ∧
      DartsLeave s (fun p => p = 0 ∨ p = 3) := by
  have hc := (counts_frame N).trans (count_split b).1
  have hc' := (counts_frame N').trans (count_split b).2
  refine ⟨(splitStep b N N').toKnot, rfl, rfl, ?_, ?_, ?_⟩
  · intro n n'
    exact (Fin.cast (Prod.mk.inj hc).2 n).elim0
  · intro n y
    exact (Fin.cast (Prod.mk.inj hc).2 n).elim0
  · intro x n'
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := onStrand_split b
    exact (loopOnStrand_iff (wires splitOff) (pieces (turnback true) (onePiece (curl b)))
      (pieces (flat true) (onePiece (curl b))) N'.seam false n' x h1 _ h2
      ((Nat.lt_one_iff.1 (lt_of_lt_of_eq n'.isLt (Prod.mk.inj hc').2)).trans h3)).trans (h4 x)

/-! ### A birth beside closed curves -/

/-- A strand across a disk together with a circle without crossings beside it: the circle lies
in the region `0` of the strand, the region `2` is its inside, and it runs counterclockwise. -/
def strandCircle : OrientedTangleDiagram [true, false] :=
  { arc with
    toTangleDiagram :=
      { numCrossings := 0
        arcs := { TangleDiagram.strand.arcs with loops := 1 }
        oddOver := Fin.elim0
        regions := 3
        region := Sum.elim ![0, 1] fun y => y.1.elim0
        base := fun _ => 1
        sides := fun _ => s(0, 2)
        isRegions := by
          unfold ArcDiagram.IsRegions
          decide +kernel }
    left := fun _ => 2
    left_mem := fun _ => Sym2.mem_mk_right _ _ }

/-- The planar arc diagram with a hole `0` without marked points and a second hole carrying two
marked points, which are joined by an arc, and with one closed arc.  The region `0` lies between
the arc and the second hole, the region `1` contains the hole `0` and borders the outer circle,
and the region `2` is the inside of the closed arc, which runs counterclockwise. -/
def besideLoops : OrientedPlanarArcCode (Fin (1 + 1)) (beside []) [] :=
  .mk (.mk { pair := besidePair (s₀ := []) (Sum.elim (fun q => q.elim0) ![Sum.inr 1, Sum.inr 0])
             loops := 1 } 3
    (besideRegion (s₀ := []) (Sum.elim (fun q => q.elim0) ![1, 0])) (fun _ => 1)
    (fun _ => s(1, 2))) (fun _ => (2 : Fin 3)) fun _ => Sym2.mem_mk_right _ _

/-- The birth of a circle beside three closed curves without crossings, for any numberings of
the two records: a closed arc of the arc diagram, a circle of the piece in the second hole, and
the strand of that piece closed up. -/
def birthStep (c : Bool)
    (N : Numbering besideLoops (withActive empty (onePiece strandCircle)))
    (N' : Numbering besideLoops (withActive (circle c) (onePiece strandCircle))) :
    MovieStep N.frame N'.frame :=
  actStep besideLoops (.birth c) (onePiece strandCircle) N N'

/-- If, before and after an interaction in the hole `0`, the composite diagram has exactly one
closed curve made of arcs of `D` and of the pieces, which passes through the marked point `z₀`
of `D` and through no marked point of the hole `0`, then, whatever the numberings, that closed
curve before the interaction is related to that closed curve after it. -/
theorem actLoop_iff {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
      ([] : List Bool).length)
    (L L' : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))
    (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
      D.SubstLoop fun j => (pieces L T j).arcs)
    (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
      D.SubstLoop fun j => (pieces L' T j).arcs)
    (n : Fin (D.subst fun j => (pieces L T j).arcs).loops)
    (n' : Fin (D.subst fun j => (pieces L' T j).arcs).loops)
    (z₀ : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0)
    (h : Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs) = 1)
    (h' : Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs) = 1)
    (hc : OnEveryLoop D (pieces L T) z₀) (hc' : OnEveryLoop D (pieces L' T) z₀)
    (h0 : ∀ p, ¬ OnCurve D (pieces L T) (Sum.inl (Sum.inr ⟨0, p⟩)) (Sum.inl z₀)) :
    actLoop D L L' T ν ν' n n' ↔
      ((n : ℕ) < D.loops ∧ (n' : ℕ) = n) ∨
      (∃ (j : Fin d) (m : Fin (T j).arcs.loops),
        (n : ℕ) = D.loops +
            (finSigmaFinEquiv (⟨j.succ, m⟩ : Σ i, Fin (pieces L T i).arcs.loops) : ℕ) ∧
          (n' : ℕ) = D.loops +
            (finSigmaFinEquiv (⟨j.succ, m⟩ : Σ i, Fin (pieces L' T i).arcs.loops) : ℕ)) ∨
      ((n : ℕ) = D.loops + ∑ i, (pieces L T i).arcs.loops ∧
        (n' : ℕ) = D.loops + ∑ i, (pieces L' T i).arcs.loops) := by
  have key : ∀ (P : ∀ i, TangleDiagram ((fun j => (withActiveString s₀ ss j).length) i))
      (μ : Fin (Fintype.card (D.SubstLoop fun j => (P j).arcs)) ≃
        D.SubstLoop fun j => (P j).arcs) (q : Fin (Fintype.card (D.SubstLoop fun j => (P j).arcs)))
      (_ : OnEveryLoop D P z₀), (μ q).1 = Quotient.mk _ (Sum.inl z₀) := by
    intro P μ q hP
    obtain ⟨w, hw⟩ := Quotient.exists_rep (μ q).1
    rw [← hw]
    exact Quotient.sound (s := curveSetoid _ _)
      (hP w fun x hx => (μ q).2 x ((Quotient.sound (s := curveSetoid _ _) hx).trans hw))
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨q, q', z, hn, hn', -, -, -⟩
    have hq : (q : ℕ) = 0 := by have := q.isLt; omega
    have hq' : (q' : ℕ) = 0 := by have := q'.isLt; omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨hn, hn'⟩
    refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, z₀, by simpa using hn, by simpa using hn',
      (key _ ν _ hc).symm, (key _ ν' _ hc').symm, fun p hp => h0 p ?_⟩
    exact Quotient.exact (s := curveSetoid _ _) (hp.trans (key _ ν _ hc))

/-- Before the birth the diagram consists of three closed curves without crossings, and after
it of four. -/
theorem count_birth (c : Bool) :
    counts besideLoops (withActive empty (onePiece strandCircle)) = (0, 3) ∧
    counts besideLoops (withActive (circle c) (onePiece strandCircle)) = (0, 4) := by
  cases c <;> decide +kernel

set_option synthInstance.maxSize 4096 in
/-- Before and after the birth the composite has one closed curve made of arcs, the closed
strand, which passes through the marked point `0` of the second hole and through no marked point
of the hole `0`; and the three kinds of closed curves are numbered in the order: the closed arc
of the arc diagram, the circles of the pieces, the closed strand. -/
theorem loops_birth (c : Bool) :
    Fintype.card ((wires besideLoops).SubstLoop fun j =>
        (pieces empty (onePiece strandCircle) j).arcs) = 1 ∧
      Fintype.card ((wires besideLoops).SubstLoop fun j =>
        (pieces (circle c) (onePiece strandCircle) j).arcs) = 1 ∧
      OnEveryLoop (wires besideLoops) (pieces empty (onePiece strandCircle))
        (Sum.inr ⟨1, (0 : Fin 2)⟩) ∧
      OnEveryLoop (wires besideLoops) (pieces (circle c) (onePiece strandCircle))
        (Sum.inr ⟨1, (0 : Fin 2)⟩) ∧
      ∀ p, ¬ OnCurve (wires besideLoops) (pieces empty (onePiece strandCircle))
        (Sum.inl (Sum.inr ⟨0, p⟩)) (Sum.inl (Sum.inr ⟨1, (0 : Fin 2)⟩)) := by
  cases c <;> decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The closed curves without crossings before and after the birth are numbered in the order:
the closed arc of the arc diagram, the circles of the pieces, the closed strand; the first keeps
its number `0`, and the numbers of the circle of the second piece and of the closed strand go up
by one. -/
theorem index_birth (c : Bool) :
    ∀ (n : Fin ((wires besideLoops).subst fun j =>
        (pieces empty (onePiece strandCircle) j).arcs).loops)
      (n' : Fin ((wires besideLoops).subst fun j =>
        (pieces (circle c) (onePiece strandCircle) j).arcs).loops),
      (((n : ℕ) < (wires besideLoops).loops ∧ (n' : ℕ) = n) ∨
        (∃ (j : Fin 1) (m : Fin (onePiece strandCircle j).arcs.loops),
          (n : ℕ) = (wires besideLoops).loops + (finSigmaFinEquiv (⟨j.succ, m⟩ :
            Σ i, Fin (pieces empty (onePiece strandCircle) i).arcs.loops) : ℕ) ∧
          (n' : ℕ) = (wires besideLoops).loops + (finSigmaFinEquiv (⟨j.succ, m⟩ :
            Σ i, Fin (pieces (circle c) (onePiece strandCircle) i).arcs.loops) : ℕ)) ∨
        ((n : ℕ) = (wires besideLoops).loops +
            ∑ i, (pieces empty (onePiece strandCircle) i).arcs.loops ∧
          (n' : ℕ) = (wires besideLoops).loops +
            ∑ i, (pieces (circle c) (onePiece strandCircle) i).arcs.loops)) ↔
      (n' : ℕ) = if (n : ℕ) = 0 then 0 else (n : ℕ) + 1 := by
  cases c <;> decide +kernel

/-- The birth of a circle beside three closed curves without crossings, whatever the numberings
of the regions and of the closed curves: it is a birth; the three closed curves are kept, the
closed arc with the number `0` keeping its number and the other two moving up by one, since the
new circle gets the number `1`; so the new circle is related to nothing. -/
theorem toKnot_birth (c : Bool)
    (N : Numbering besideLoops (withActive empty (onePiece strandCircle)))
    (N' : Numbering besideLoops (withActive (circle c) (onePiece strandCircle))) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (birthStep c N N')).toKnot = (Knot.Movie.nil _).snoc s ∧ s.kind = .birth ∧
      LoopsMove s (fun n => if n = 0 then 0 else n + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := loops_birth c
  have h6 := index_birth c
  have key : ∀ n n', (birthStep c N N').toKnot.loop n n' ↔
      (n' : ℕ) = if (n : ℕ) = 0 then 0 else (n : ℕ) + 1 := fun n n' =>
    (actLoop_iff (wires besideLoops) empty (circle c)
      (onePiece strandCircle) N.seam N'.seam n n' _
      h1 h2 h3 h4 h5).trans (h6 n n')
  exact ⟨(birthStep c N N').toKnot, rfl, rfl, key⟩

/-- The family of pieces outside the hole `0` that consists of two strands turning back in the
one other hole. -/
abbrev backPiece :
    ∀ j : Fin 1, OrientedTangleDiagram ((fun _ : Fin 1 => [true, false, true, false]) j) :=
  fun _ => turnback true

/-- The arcs of `twoLoops`: the marked points `0`, `1` and the marked points `2`, `3` of the
second hole are joined. -/
def twoPair :
    ArcEnd (Fin (1 + 1))
        (fun j => (withActiveString [] (fun _ : Fin 1 => [true, false, true, false]) j).length)
        ([] : List Bool).length →
      ArcEnd (Fin (1 + 1))
        (fun j => (withActiveString [] (fun _ : Fin 1 => [true, false, true, false]) j).length)
        ([] : List Bool).length
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => p.elim0
  | Sum.inr ⟨⟨1, _⟩, p⟩ => Sum.inr ⟨1, (![1, 0, 3, 2] : Fin 4 → Fin 4) p⟩
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

/-- The planar arc diagram with an empty hole `0` and a second hole with four marked points, the
points `0`, `1` and the points `2`, `3` joined by an arc.  The hole `0` lies in the region `2`,
which borders the outer circle. -/
def twoLoops : OrientedPlanarArcCode (Fin (1 + 1))
    (withActiveString [] fun _ : Fin 1 => [true, false, true, false]) [] :=
  .mk (.mk { pair := twoPair
             pair_pair := by decide
             pair_ne := by decide
             loops := 0 } 3
    (fun
      | Sum.inl q => q.elim0
      | Sum.inr ⟨⟨0, _⟩, p⟩ => p.elim0
      | Sum.inr ⟨⟨1, _⟩, p⟩ => (![2, 0, 2, 1] : Fin 4 → Fin 3) p
      | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega))
    (fun _ => 2) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The birth of a circle beside two circles through the second hole, for any numberings of the
two records. -/
def birthTwoStep (c : Bool) (N : Numbering twoLoops (withActive empty backPiece))
    (N' : Numbering twoLoops (withActive (circle c) backPiece)) : MovieStep N.frame N'.frame :=
  actStep twoLoops (.birth c) backPiece N N'

set_option synthInstance.maxSize 4096 in
/-- Beside the empty hole there are two circles made of arcs, and after the birth the same two,
none of them through the hole `0`. -/
theorem loops_birthTwo : ∀ c,
    counts twoLoops (withActive empty backPiece) = (0, 2) ∧
    Fintype.card ((wires twoLoops).SubstLoop fun j => (pieces empty backPiece j).arcs) = 2 ∧
    (wires twoLoops).loops + ∑ i, (pieces empty backPiece i).arcs.loops = 0 ∧
    ∀ l : (wires twoLoops).SubstLoop fun j => (pieces empty backPiece j).arcs,
      ∃ (l' : (wires twoLoops).SubstLoop fun j => (pieces (circle c) backPiece j).arcs) (z : _),
        Quotient.mk _ (Sum.inl z) = l.1 ∧ Quotient.mk _ (Sum.inl z) = l'.1 ∧
          ∀ p, Quotient.mk _ (Sum.inl (Sum.inr ⟨0, p⟩)) ≠ l.1 := by
  decide +kernel

/-- The birth of a circle beside two circles made of arcs, whatever the numberings of the regions
and of the closed curves: each of the two circles, the second as well as the first, is kept. -/
theorem toKnot_birthTwo (c : Bool) (N : Numbering twoLoops (withActive empty backPiece))
    (N' : Numbering twoLoops (withActive (circle c) backPiece)) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (birthTwoStep c N N')).toKnot = (Knot.Movie.nil _).snoc s ∧
      N.frame.toCode.1.loops = 2 ∧ ∀ n, ∃ n', s.loop n n' := by
  obtain ⟨hc, hcard, h0, h⟩ := loops_birthTwo c
  have hl : N.frame.toCode.1.loops = 2 := (Prod.mk.inj ((counts_frame N).trans hc)).2
  refine ⟨(birthTwoStep c N N').toKnot, rfl, hl, fun n => ?_⟩
  have hn : (n : ℕ) < Fintype.card ((wires twoLoops).SubstLoop fun j =>
      (pieces empty backPiece j).arcs) := lt_of_lt_of_eq n.isLt (hl.trans hcard.symm)
  obtain ⟨l', z, hz, hz', hp⟩ := h (N.seam ⟨n, hn⟩)
  obtain ⟨q', rfl⟩ := N'.seam.surjective l'
  have hq' : (wires twoLoops).loops + ∑ i, (pieces (circle c) backPiece i).arcs.loops + q' <
      ((wires twoLoops).subst fun j => (pieces (circle c) backPiece j).arcs).loops :=
    Nat.add_lt_add_left q'.isLt _
  exact ⟨⟨_, hq'⟩, .inr (.inr ⟨⟨n, hn⟩, q', z,
    (Nat.zero_add _).symm.trans (congrArg (· + _) h0.symm), rfl, hz, hz', hp⟩)⟩

set_option synthInstance.maxSize 4096 in
/-- After the birth the new circle comes first, and each of the two circles made of arcs was there
before it. -/
theorem loops_birthTwo_later : ∀ c,
    counts twoLoops (withActive (circle c) backPiece) = (0, 3) ∧
    Fintype.card ((wires twoLoops).SubstLoop fun j => (pieces (circle c) backPiece j).arcs) = 2 ∧
    (wires twoLoops).loops + ∑ i, (pieces (circle c) backPiece i).arcs.loops = 1 ∧
    ∀ l' : (wires twoLoops).SubstLoop fun j => (pieces (circle c) backPiece j).arcs,
      ∃ (l : (wires twoLoops).SubstLoop fun j => (pieces empty backPiece j).arcs) (z : _),
        Quotient.mk _ (Sum.inl z) = l.1 ∧ Quotient.mk _ (Sum.inl z) = l'.1 ∧
          ∀ p, Quotient.mk _ (Sum.inl (Sum.inr ⟨0, p⟩)) ≠ l.1 := by
  decide +kernel

/-- The birth of a circle beside two circles made of arcs, whatever the numberings of the regions
and of the closed curves: of the three circles after it only the new one, with the number `0`, was
not there before. -/
theorem toKnot_birthTwo_later (c : Bool) (N : Numbering twoLoops (withActive empty backPiece))
    (N' : Numbering twoLoops (withActive (circle c) backPiece)) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (birthTwoStep c N N')).toKnot = (Knot.Movie.nil _).snoc s ∧
      N'.frame.toCode.1.loops = 3 ∧
      ∀ n' : Fin N'.frame.toCode.1.loops, (n' : ℕ) ≠ 0 → ∃ n, s.loop n n' := by
  obtain ⟨hc, hcard, h1, h⟩ := loops_birthTwo_later c
  have hl : N'.frame.toCode.1.loops = 3 := (Prod.mk.inj ((counts_frame N').trans hc)).2
  refine ⟨(birthTwoStep c N N').toKnot, rfl, hl, fun n' hn' => ?_⟩
  have hq : (n' : ℕ) - 1 < Fintype.card ((wires twoLoops).SubstLoop fun j =>
      (pieces (circle c) backPiece j).arcs) := by
    have := n'.isLt.trans_eq hl
    omega
  obtain ⟨l, z, hz, hz', hp⟩ := h (N'.seam ⟨n' - 1, hq⟩)
  obtain ⟨q, rfl⟩ := N.seam.surjective l
  have hq' : (wires twoLoops).loops + ∑ i, (pieces empty backPiece i).arcs.loops + q <
      ((wires twoLoops).subst fun j => (pieces empty backPiece j).arcs).loops :=
    Nat.add_lt_add_left q.isLt _
  refine ⟨⟨_, hq'⟩, .inr (.inr ⟨q, ⟨n' - 1, hq⟩, z, rfl, ?_, hz, hz', hp⟩)⟩
  exact (Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.2 hn')).symm.trans
    (congrArg (· + _) h1.symm)

/-! ### The first Reidemeister move beside a second curl -/

/-- The planar arc diagram with a hole `0` and a second hole, each carrying two marked points:
an arc joins the point `1` of the hole `0` to the point `0` of the second hole, and an arc joins
the point `1` of the second hole to the point `0` of the hole `0`, so that strands placed into
the two holes are closed up to one curve.  The region `1` lies between the two arcs and the
holes, and the region `0` borders the outer circle. -/
def inSeries : OrientedPlanarArcCode (Fin (1 + 1)) (beside [true, false]) [] :=
  .mk (.mk { pair := besidePair (s₀ := [true, false])
               (Sum.elim ![Sum.inr 1, Sum.inr 0] ![Sum.inl 1, Sum.inl 0])
             loops := 0 } 2
    (besideRegion (s₀ := [true, false]) (Sum.elim ![0, 1] ![0, 1]))
    (fun _ => 0) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The first Reidemeister move on a curl that is closed up through a second curl, for any
numberings of the two records: the curl in the hole `0` is removed, and the other one stays. -/
def uncurlBesideStep (b b' : Bool)
    (N : Numbering inSeries (withActive (curl b) (onePiece (curl b'))))
    (N' : Numbering inSeries (withActive arc (onePiece (curl b')))) :
    MovieStep N.frame N'.frame :=
  actStep inSeries (.r1 b true) (onePiece (curl b')) N N'

/-- Before the move the diagram has two crossings and after it one; it has no closed curve
without crossings. -/
theorem count_uncurlBeside : ∀ b b',
    counts inSeries (withActive (curl b) (onePiece (curl b'))) = (2, 0) ∧
    counts inSeries (withActive arc (onePiece (curl b'))) = (1, 0) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The darts of the curl that stays are kept under the new number of its crossing: before the
move it is the crossing `1`, which comes after the crossing of the curl in the hole `0`, and
after the move it is the crossing `0`.  The darts of the crossing that is removed are related
to no dart. -/
theorem actDart_uncurlBeside : ∀ (b b' : Bool)
    (x : Fin (∑ j, (pieces (curl b) (onePiece (curl b')) j).numCrossings) × ZMod 4)
    (y : Fin (∑ j, (pieces arc (onePiece (curl b')) j).numCrossings) × ZMod 4),
    actDart (curl b) arc (onePiece (curl b')) x y ↔
      (x.1 : ℕ) = 1 ∧ (y.1 : ℕ) = 0 ∧ y.2 = x.2 := by
  unfold actDart
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- When a curl is added beside another one, the darts of the curl that was there are kept
under the new number of its crossing: before the move it is the crossing `0` and after the move
the crossing `1`.  The darts of the new crossing are related to no dart. -/
theorem actDart_curlBeside : ∀ (b b' : Bool)
    (x : Fin (∑ j, (pieces arc (onePiece (curl b')) j).numCrossings) × ZMod 4)
    (y : Fin (∑ j, (pieces (curl b) (onePiece (curl b')) j).numCrossings) × ZMod 4),
    actDart arc (curl b) (onePiece (curl b')) x y ↔
      (x.1 : ℕ) = 0 ∧ (y.1 : ℕ) = 1 ∧ y.2 = x.2 := by
  unfold actDart
  decide +kernel

/-- The first Reidemeister move that removes one of two curls on a closed curve, whatever the
crossings of the two curls and the numberings of the regions: it is a Reidemeister move; the
four darts of the curl that is removed are related to no dart, and the dart `p` of the other
curl, whose crossing has the number `1` before the move, is related to the dart `p` of the only
crossing after the move, which has the number `0`, and to no other dart.  There is no closed
curve without crossings before or after the move. -/
theorem toKnot_uncurl_beside (b b' : Bool)
    (N : Numbering inSeries (withActive (curl b) (onePiece (curl b'))))
    (N' : Numbering inSeries (withActive arc (onePiece (curl b')))) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (uncurlBesideStep b b' N N')).toKnot = (Knot.Movie.nil _).snoc s ∧
      s.kind = .reidemeister ∧
      (∀ x y, s.dart x y ↔ (x.1 : ℕ) = 1 ∧ (y.1 : ℕ) = 0 ∧ y.2 = x.2) ∧ KeepsNoLoop s ∧
      LoopsJoin s (fun _ => False) ∧ DartsLeave s (fun _ => False) := by
  have hc := (counts_frame N).trans (count_uncurlBeside b b').1
  have hc' := (counts_frame N').trans (count_uncurlBeside b b').2
  refine ⟨(uncurlBesideStep b b' N N').toKnot, rfl, rfl, actDart_uncurlBeside b b', ?_, ?_, ?_⟩
  · intro n n'
    exact (Fin.cast (Prod.mk.inj hc).2 n).elim0
  · intro n y
    exact (Fin.cast (Prod.mk.inj hc).2 n).elim0
  · intro x n'
    exact (Fin.cast (Prod.mk.inj hc').2 n').elim0

/-- The first Reidemeister move that adds a curl beside another one, for any numberings of the two
records. -/
def curlBesideStep (b b' : Bool)
    (N : Numbering inSeries (withActive arc (onePiece (curl b'))))
    (N' : Numbering inSeries (withActive (curl b) (onePiece (curl b')))) :
    MovieStep N.frame N'.frame :=
  actStep inSeries (.r1Inv b true) (onePiece (curl b')) N N'

/-- The first Reidemeister move that adds a curl beside another one, whatever the crossings of the
two curls and the numberings of the regions: the dart `p` of the curl that was there, whose
crossing has the number `0` before the move, is related to the dart `p` of the crossing `1` after
the move and to no other dart; in particular to none of the new crossing. -/
theorem toKnot_curl_beside (b b' : Bool)
    (N : Numbering inSeries (withActive arc (onePiece (curl b'))))
    (N' : Numbering inSeries (withActive (curl b) (onePiece (curl b')))) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (curlBesideStep b b' N N')).toKnot = (Knot.Movie.nil _).snoc s ∧
      s.kind = .reidemeister ∧
      ∀ x y, s.dart x y ↔ (x.1 : ℕ) = 0 ∧ (y.1 : ℕ) = 1 ∧ y.2 = x.2 :=
  ⟨(curlBesideStep b b' N N').toKnot, rfl, rfl, actDart_curlBeside b b'⟩

/-! ### A saddle on a circle -/

/-- The planar arc diagram with one hole carrying four marked points and two arcs, one from the
point `0` to the point `1` and one from the point `2` to the point `3`. -/
abbrev ring : OrientedPlanarArcCode (Fin (0 + 1)) (alone [true, false, true, false]) [] :=
  MovieSanity.ring true

/-- The saddle that splits a circle into two, for any numberings of the two records: the two
parallel strands, closed up around the ring to one circle, are reconnected. -/
def cutStep (N : Numbering ring (solo (flat true))) (N' : Numbering ring (solo (turnback true))) :
    MovieStep N.frame N'.frame :=
  actStep ring (.saddle true) noPieces N N'

/-- The saddle that splits a circle into two, whatever the numberings of the regions and of the
closed curves: it is a saddle, there is one circle before it and there are two after it, and
the circle before the saddle is related to neither of them, since it passes through the small
disk. -/
theorem toKnot_cut (N : Numbering ring (solo (flat true)))
    (N' : Numbering ring (solo (turnback true))) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (cutStep N N')).toKnot = (Knot.Movie.nil _).snoc s ∧ s.kind = .saddle ∧
      N.frame.toCode.1.loops = 1 ∧ N'.frame.toCode.1.loops = 2 ∧ KeepsNoLoop s := by
  have hc : counts ring (solo (flat true)) = (0, 1) ∧
      counts ring (solo (turnback true)) = (0, 2) := by decide +kernel
  refine ⟨(cutStep N N').toKnot, rfl, rfl, (Prod.mk.inj ((counts_frame N).trans hc.1)).2,
    (Prod.mk.inj ((counts_frame N').trans hc.2)).2, ?_⟩
  rintro n n' (⟨h, -⟩ | ⟨j, -⟩ | ⟨q, q', z, -, -, hz, -, hp⟩)
  · exact Nat.not_lt_zero _ h
  · exact j.elim0
  · rcases z with q | ⟨i, p⟩
    · exact q.elim0
    · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      exact hp p hz

/-! ### The second Reidemeister move on a circle -/

/-- Two strands side by side across a disk with four ends, the first directed from the end `0`
to the end `3` and the second from the end `2` to the end `1`. -/
abbrev apart : OrientedTangleDiagram [true, false, true, false] :=
  OrientedTangleDiagram.parallel true false

/-- The same two strands after the first has been pushed over the second: two crossings. -/
abbrev poked : OrientedTangleDiagram [true, false, true, false] :=
  OrientedTangleDiagram.bigon true false

/-- The inverse of the second Reidemeister move on a circle, for any numberings of the two
records: of the two strands, closed up around the ring to one circle, one is pushed over the
other. -/
def pokeStep (N : Numbering ring (solo apart)) (N' : Numbering ring (solo poked)) :
    MovieStep N.frame N'.frame :=
  actStep ring (.r2Inv true false) noPieces N N'

/-- The second Reidemeister move on the closed curve with two crossings, for any numberings of
the two records: the two strands are separated, and a circle is left. -/
def unpokeStep (N : Numbering ring (solo poked)) (N' : Numbering ring (solo apart)) :
    MovieStep N.frame N'.frame :=
  actStep ring (.r2 true false) noPieces N N'

/-- The two strands closed up around the ring are a circle without crossings; after one has been
pushed over the other the closed curve has two crossings. -/
theorem count_poke :
    counts ring (solo apart) = (0, 1) ∧ counts ring (solo poked) = (2, 0) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The two strands closed up around the ring are one closed curve, through the marked point `0`
of the hole; with the strands followed through the crossings, that marked point lies on the
strand of every dart of the two crossings. -/
theorem onStrand_poke : (Fintype.card ((wires ring).SubstLoop fun j =>
        (pieces apart noPieces j).arcs) = 1 ∧
      OnEveryLoop (wires ring) (pieces apart noPieces) (Sum.inr ⟨0, (0 : Fin 4)⟩) ∧
      0 = (wires ring).loops + ∑ i, (pieces apart noPieces i).arcs.loops) ∧
    ∀ x : Fin (∑ j, (pieces poked noPieces j).numCrossings) × ZMod 4,
      ∃ z, OnCurve (wires ring) (pieces apart noPieces) (Sum.inl z)
          (Sum.inl (Sum.inr ⟨0, (0 : Fin 4)⟩)) ∧
        (wires ring).OnStrand (pieces poked noPieces) true (Sum.inl z)
          (ArcDiagram.dartPoint (pieces poked noPieces) x) := by
  decide +kernel

/-- The inverse of the second Reidemeister move on a circle, whatever the numberings of the
regions and of the closed curves: it is a Reidemeister move; there is one closed curve without
crossings before it and none after it; no dart and no closed curve without crossings is kept,
and the circle is related to all eight darts of the two new crossings, which lie on it. -/
theorem toKnot_poke (N : Numbering ring (solo apart)) (N' : Numbering ring (solo poked)) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (pokeStep N N')).toKnot = (Knot.Movie.nil _).snoc s ∧ s.kind = .reidemeister ∧
      N.frame.toCode.1.loops = 1 ∧ N'.frame.toCode.1.loops = 0 ∧
      KeepsNoDart s ∧ KeepsNoLoop s ∧ LoopsJoin s (fun _ => True) ∧
      DartsLeave s (fun _ => False) := by
  have hc := (counts_frame N).trans count_poke.1
  have hc' := (counts_frame N').trans count_poke.2
  refine ⟨(pokeStep N N').toKnot, rfl, rfl, (Prod.mk.inj hc).2, (Prod.mk.inj hc').2, ?_, ?_, ?_,
    ?_⟩
  · intro x y h
    exact (Fin.cast (Prod.mk.inj hc).1 x.1).elim0
  · intro n n'
    exact (Fin.cast (Prod.mk.inj hc').2 n').elim0
  · intro n y
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := onStrand_poke
    exact iff_of_true ((loopOnStrand_iff (wires ring) (pieces apart noPieces)
      (pieces poked noPieces) N.seam true n y
      h1 _ h2 ((Nat.lt_one_iff.1 (lt_of_lt_of_eq n.isLt
        (Prod.mk.inj hc).2)).trans h3)).2 (h4 y)) trivial
  · intro x n'
    exact (Fin.cast (Prod.mk.inj hc').2 n').elim0

/-- The planar arc diagram with one hole carrying four marked points and two arcs, one from the
point `0` to the point `3` and one from the point `1` to the point `2`: it closes the two strands
side by side up to two circles. -/
abbrev band : OrientedPlanarArcCode (Fin (0 + 1)) (alone [true, false, true, false]) [] :=
  MovieSanity.band true

/-- The inverse of the second Reidemeister move on two circles side by side, for any numberings
of the two records: one circle is pushed over the other. -/
def pokeTwoStep (N : Numbering band (solo apart)) (N' : Numbering band (solo poked)) :
    MovieStep N.frame N'.frame :=
  actStep band (.r2Inv true false) noPieces N N'

set_option synthInstance.maxSize 1024 in
/-- The two strands closed up side by side are two closed curves; with the strands followed
through the crossings, each of them lies on the strand of a dart of the two crossings. -/
theorem onStrand_pokeTwo : counts band (solo apart) = (0, 2) ∧
    Fintype.card ((wires band).SubstLoop fun j => (pieces apart noPieces j).arcs) = 2 ∧
    (wires band).loops + ∑ i, (pieces apart noPieces i).arcs.loops = 0 ∧
    ∀ l : (wires band).SubstLoop fun j => (pieces apart noPieces j).arcs,
      ∃ x : Fin (∑ j, (pieces poked noPieces j).numCrossings) × ZMod 4, ∃ z,
        Quotient.mk _ (Sum.inl z) = l.1 ∧
          (wires band).OnStrand (pieces poked noPieces) true (Sum.inl z)
            (ArcDiagram.dartPoint (pieces poked noPieces) x) := by
  decide +kernel

/-- The inverse of the second Reidemeister move on two circles side by side, whatever the
numberings of the regions and of the closed curves: there are two closed curves without
crossings before it, and each of them, the second as well as the first, is related to a dart
after it. -/
theorem toKnot_pokeTwo (N : Numbering band (solo apart)) (N' : Numbering band (solo poked)) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (pokeTwoStep N N')).toKnot = (Knot.Movie.nil _).snoc s ∧
      N.frame.toCode.1.loops = 2 ∧ ∀ n, ∃ y, s.loopDart n y := by
  obtain ⟨hc, hcard, h0, h⟩ := onStrand_pokeTwo
  have hl : N.frame.toCode.1.loops = 2 := (Prod.mk.inj ((counts_frame N).trans hc)).2
  refine ⟨(pokeTwoStep N N').toKnot, rfl, hl, fun n => ?_⟩
  have hn : (n : ℕ) < Fintype.card ((wires band).SubstLoop fun j =>
      (pieces apart noPieces j).arcs) := lt_of_lt_of_eq n.isLt (hl.trans hcard.symm)
  obtain ⟨x, z, hz, hx⟩ := h (N.seam ⟨n, hn⟩)
  exact ⟨x, ⟨n, hn⟩, z, (Nat.zero_add _).symm.trans (congrArg (· + _) h0.symm), hz, hx⟩

/-- The second Reidemeister move that separates the two strands of the closed curve with two
crossings, whatever the numberings of the regions and of the closed curves: it is a Reidemeister
move; there is no closed curve without crossings before it and one after it; no dart is kept,
and every dart of the two crossings is related to the circle that is left, since the whole
curve through the crossings has become that circle. -/
theorem toKnot_unpoke (N : Numbering ring (solo poked)) (N' : Numbering ring (solo apart)) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (unpokeStep N N')).toKnot = (Knot.Movie.nil _).snoc s ∧ s.kind = .reidemeister ∧
      N.frame.toCode.1.loops = 0 ∧ N'.frame.toCode.1.loops = 1 ∧
      KeepsNoDart s ∧ KeepsNoLoop s ∧ LoopsJoin s (fun _ => False) ∧
      DartsLeave s (fun _ => True) := by
  have hc := (counts_frame N).trans count_poke.2
  have hc' := (counts_frame N').trans count_poke.1
  refine ⟨(unpokeStep N N').toKnot, rfl, rfl, (Prod.mk.inj hc).2, (Prod.mk.inj hc').2, ?_, ?_, ?_,
    ?_⟩
  · intro x y h
    exact (Fin.cast (Prod.mk.inj hc').1 y.1).elim0
  · intro n n'
    exact (Fin.cast (Prod.mk.inj hc).2 n).elim0
  · intro n y
    exact (Fin.cast (Prod.mk.inj hc).2 n).elim0
  · intro x n'
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := onStrand_poke
    exact iff_of_true ((loopOnStrand_iff (wires ring) (pieces apart noPieces)
      (pieces poked noPieces) N'.seam true n' x
      h1 _ h2 ((Nat.lt_one_iff.1 (lt_of_lt_of_eq n'.isLt
        (Prod.mk.inj hc').2)).trans h3)).2 (h4 x)) trivial

/-! ### The third Reidemeister move -/

/-- The three strands around a triangle, each directed from the end `i` to the end `i + 3`. -/
abbrev triangle (h : Equiv.Perm (Fin 3)) :
    OrientedTangleDiagram [true, true, true, false, false, false] :=
  OrientedTangleDiagram.triangle h true true true

/-- The three strands after one of them has been moved across the crossing of the other two,
each directed from the end `i` to the end `i + 3`. -/
abbrev triangle' (h : Equiv.Perm (Fin 3)) :
    OrientedTangleDiagram [true, true, true, false, false, false] :=
  OrientedTangleDiagram.triangle' h true true true

/-- The planar arc diagram with one hole carrying six marked points and three arcs, from the
point `0` to the point `5`, from `1` to `4` and from `2` to `3`, each of the first two going
around the next.  The region `0` lies between the innermost arc and the hole, the regions `1`
and `2` between two consecutive arcs, and the region `3` borders the outer circle. -/
def hexRing :
    OrientedPlanarArcCode (Fin (0 + 1)) (alone [true, true, true, false, false, false]) [] :=
  .mk (.mk { pair := aroundPair (s₀ := [true, true, true, false, false, false])
               ![5, 4, 3, 2, 1, 0]
             loops := 0 } 4
    (aroundRegion (s₀ := [true, true, true, false, false, false]) ![3, 2, 1, 0, 1, 2])
    (fun _ => 3) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The third Reidemeister move on the three strands closed up around the hexagonal ring, for
any numberings of the two records. -/
def slideStep (h : Equiv.Perm (Fin 3)) (N : Numbering hexRing (solo (triangle h)))
    (N' : Numbering hexRing (solo (triangle' h))) : MovieStep N.frame N'.frame :=
  actStep hexRing (.r3 h true true true) noPieces N N'

set_option synthInstance.maxSize 1024 in
/-- The darts of the three crossings of a third Reidemeister move are kept: the dart `p` of the
crossing of two strands before the move is related to the dart `p` of the crossing of the same
two strands after it, which has the same number, and to no other dart. -/
theorem actDart_slide : ∀ (h : Equiv.Perm (Fin 3))
    (x : Fin (∑ j, (pieces (triangle h) noPieces j).numCrossings) × ZMod 4)
    (y : Fin (∑ j, (pieces (triangle' h) noPieces j).numCrossings) × ZMod 4),
    actDart (triangle h) (triangle' h) noPieces x y ↔ (y.1 : ℕ) = x.1 ∧ y.2 = x.2 := by
  unfold actDart
  decide +kernel

/-- The third Reidemeister move on the closed triangle, whatever the heights of the strands and
the numberings of the regions and of the closed curves: it is a Reidemeister move, and every
dart is kept, with the number of its crossing and its own number. -/
theorem toKnot_slide (h : Equiv.Perm (Fin 3)) (N : Numbering hexRing (solo (triangle h)))
    (N' : Numbering hexRing (solo (triangle' h))) :
    ∃ s : Knot.MovieStep N.frame.toCode N'.frame.toCode,
      (single (slideStep h N N')).toKnot = (Knot.Movie.nil _).snoc s ∧
      s.kind = .reidemeister ∧ KeepsDarts s :=
  ⟨(slideStep h N N').toKnot, rfl, rfl, actDart_slide h⟩

/-! ### The steps exist -/

/-- The tests of this file that hold for all numberings of two records are not empty: every
composite diagram has a numbering, so each of the three first Reidemeister moves above exists for
some numberings, and the movie of codes that underlies the movie made of that step alone has one
step. -/
theorem exists_toKnot_curls (b b' : Bool) :
    (∃ N N', (single (uncurlStep b N N')).toKnot.length = 1) ∧
    (∃ N N', (single (curlStep b N N')).toKnot.length = 1) ∧
    (∃ N N', (single (uncurlBesideStep b b' N N')).toKnot.length = 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · obtain ⟨N⟩ := MovieSanity.nonempty_numbering _ _
    obtain ⟨N'⟩ := MovieSanity.nonempty_numbering _ _
    exact ⟨N, N', rfl⟩

/-- Likewise the two saddles beside a crossing and the saddle on a circle exist for some
numberings. -/
theorem exists_toKnot_saddles (b : Bool) :
    (∃ N N', (single (mergeStep b N N')).toKnot.length = 1) ∧
    (∃ N N', (single (splitStep b N N')).toKnot.length = 1) ∧
    (∃ N N', (single (cutStep N N')).toKnot.length = 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · obtain ⟨N⟩ := MovieSanity.nonempty_numbering _ _
    obtain ⟨N'⟩ := MovieSanity.nonempty_numbering _ _
    exact ⟨N, N', rfl⟩

/-- Likewise the birth beside closed curves and the second and third Reidemeister moves on a
circle exist for some numberings. -/
theorem exists_toKnot_ring (c : Bool) (h : Equiv.Perm (Fin 3)) :
    (∃ N N', (single (birthStep c N N')).toKnot.length = 1) ∧
    (∃ N N', (single (pokeStep N N')).toKnot.length = 1) ∧
    (∃ N N', (single (unpokeStep N N')).toKnot.length = 1) ∧
    (∃ N N', (single (slideStep h N N')).toKnot.length = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · obtain ⟨N⟩ := MovieSanity.nonempty_numbering _ _
    obtain ⟨N'⟩ := MovieSanity.nonempty_numbering _ _
    exact ⟨N, N', rfl⟩

/-! ### Relabellings -/

/-- A relabelling step is an isotopy of the plane: the dart `p` of the crossing `c` is related
to the dart `p + r c` of the crossing `e c` and to no other dart, the closed curve `n` to the
closed curve `π n` and to no other, and no closed curve to a dart. -/
theorem toKnot_relabel {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (h : X.IsRelabelling Y e r π) :
    ∃ s : Knot.MovieStep X.toCode Y.toCode,
      (single (MovieStep.relabel e r π h)).toKnot = (Knot.Movie.nil _).snoc s ∧
      s.kind = .isotopy ∧
      (∀ x y, s.dart x y ↔ y.1 = e x.1 ∧ y.2 = x.2 + ((r x.1 : ℕ) : ZMod 4)) ∧
      (∀ n n', s.loop n n' ↔ n' = π n) ∧ LoopsJoin s (fun _ => False) ∧
      DartsLeave s (fun _ => False) := by
  refine ⟨(MovieStep.relabel e r π h).toKnot, rfl, rfl, fun x y => ?_,
    fun _ _ => eq_comm, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  rw [show ((r x.1 : ℕ) : ZMod 4) = r x.1 from Fin.cast_val_eq_self _]
  exact ⟨fun h' => ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩, fun h' => Prod.ext h'.1 h'.2⟩

/-! ### Movies -/

/-- The kinds of the steps of a movie of codes, in their order. -/
def kinds {X : Σ P : Diagram.PD, P.Orientation} :
    ∀ {Y : Σ P : Diagram.PD, P.Orientation}, Knot.Movie X Y → List Knot.MoveKind
  | _, @Quiver.Path.nil _ Knot.movieQuiver _ => []
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s => kinds m ++ [s.kind]

/-- The Euler characteristic of the surface that a movie of codes sweeps out, read off the
kinds of its steps: the number of births and deaths minus the number of saddles. -/
def euler (l : List Knot.MoveKind) : ℤ :=
  (l.count .birth : ℤ) + l.count .death - l.count .saddle

/-- The movie of codes underlying a movie has as many steps as the movie. -/
theorem length_toKnot {X Y : OrientedTangleDiagram []} (m : Movie X Y) :
    m.toKnot.length = m.length := by
  induction m with
  | nil => rfl
  | cons m σ ih => exact congrArg (· + 1) ih

/-- The kinds of the steps of the movies of the sphere, the torus and the disk: a sphere is a
birth and a death, a torus a birth, two saddles and a death with relabellings in between, which
are isotopies of the plane, and a disk a death; and the Euler characteristics read off the
kinds are `2`, `0` and `1`. -/
theorem kinds_toKnot (a b : Bool) :
    kinds (MovieSanity.sphere b).toKnot = [.birth, .death] ∧
    kinds (MovieSanity.torus a).toKnot =
      [.birth, .isotopy, .saddle, .isotopy, .saddle, .isotopy, .death] ∧
    kinds (MovieSanity.disk b).toKnot = [.death] ∧
    euler (kinds (MovieSanity.sphere b).toKnot) = 2 ∧
    euler (kinds (MovieSanity.torus a).toKnot) = 0 ∧
    euler (kinds (MovieSanity.disk b).toKnot) = 1 := by
  have h1 : kinds (MovieSanity.sphere b).toKnot = [.birth, .death] := rfl
  have h2 : kinds (MovieSanity.torus a).toKnot =
      [.birth, .isotopy, .saddle, .isotopy, .saddle, .isotopy, .death] := rfl
  have h3 : kinds (MovieSanity.disk b).toKnot = [.death] := rfl
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide

/-- The movie without steps presents exactly the cobordisms isotopic to the product of the link
of its single frame, with no other frame listed. -/
theorem represents_toKnot_nil (X : OrientedTangleDiagram []) (F₀ F₁ : Knot.Frame X.toCode)
    (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y))
    (S : Knot.LinkCobordism F₀.link F₁.link) :
    (Movie.nil X).toKnot.Represents F₀ J F₁ S ↔
      J = [] ∧ ∃ h : F₀ = F₁, S.IsotopicB (h ▸ Knot.LinkCobordism.cylinder F₀.link) :=
  Knot.Movie.represents_nil F₀ F₁ J S

/-- A movie of one step presents a cobordism, with its two end frames, exactly when no frame is
listed between them and the cobordism shows the code step underlying that step: apart from
planar isotopies, it is an elementary cobordism of that code step. -/
theorem represents_toKnot_single {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (F₀ : Knot.Frame X.toCode) (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y))
    (F₁ : Knot.Frame Y.toCode) (S : Knot.LinkCobordism F₀.link F₁.link) :
    (single σ).toKnot.Represents F₀ J F₁ S ↔ J = [] ∧ σ.toKnot.IsShownBy F₀ F₁ S :=
  Knot.Movie.represents_single σ.toKnot F₀ J F₁ S

/-- A movie with at least one step, followed by one more step, presents a cobordism exactly when
the last frame listed with it is a frame `G` of the last but one diagram and the cobordism is
isotopic to the stack of a cobordism that the movie presents up to `G`, with the frames listed
before `G`, and of a cobordism that shows the code step underlying the last step. -/
theorem represents_toKnot_snoc {W X Y Z : OrientedTangleDiagram []} (m : Movie W X)
    (σ' : MovieStep X Y) (σ : MovieStep Y Z) (F₀ : Knot.Frame W.toCode)
    (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y))
    (F₁ : Knot.Frame Z.toCode) (S : Knot.LinkCobordism F₀.link F₁.link) :
    ((m.snoc σ').snoc σ).toKnot.Represents F₀ J F₁ S ↔
      ∃ (J' : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y))
        (G : Knot.Frame Y.toCode) (S₁ : Knot.LinkCobordism F₀.link G.link)
        (E : Knot.LinkCobordism G.link F₁.link) (s : Knot.MovieStep Y.toCode Z.toCode),
        (single σ).toKnot = (Knot.Movie.nil _).snoc s ∧ J = J' ++ [⟨Y.toCode, G⟩] ∧
          (m.snoc σ').toKnot.Represents F₀ J' G S₁ ∧ s.IsShownBy G F₁ E ∧
          S.IsotopicB (S₁.stack E) := by
  refine (Knot.Movie.represents_snoc_snoc m.toKnot σ'.toKnot σ.toKnot F₀ J F₁ S).trans ⟨?_, ?_⟩
  · rintro ⟨J', G, S₁, E, hJ, h1, h2, h3⟩
    exact ⟨J', G, S₁, E, σ.toKnot, rfl, hJ, h1, h2, h3⟩
  · rintro ⟨J', G, S₁, E, s, hs, hJ, h1, h2, h3⟩
    obtain rfl : σ.toKnot = s := eq_of_heq (Quiver.Path.cons.inj hs).2.2
    exact ⟨J', G, S₁, E, hJ, h1, h2, h3⟩

/-- Movies are concatenated where the last diagram of the first is the first diagram of the
second: the movie of codes that underlies the concatenation is the concatenation of the two
movies of codes, and the kinds of its steps are those of the first movie followed by those of
the second. -/
theorem toKnot_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (m' : Movie Y Z) :
    Movie.toKnot (m.comp m') = m.toKnot.comp m'.toKnot ∧
      kinds (Movie.toKnot (m.comp m')) = kinds m.toKnot ++ kinds m'.toKnot := by
  induction m' with
  | nil => exact ⟨rfl, (List.append_nil _).symm⟩
  | cons m' σ ih =>
    refine ⟨congrArg (fun p => Knot.Movie.snoc p σ.toKnot) ih.1, ?_⟩
    change kinds (Movie.toKnot (m.comp m')) ++ [σ.toKnot.kind] =
      kinds m.toKnot ++ (kinds (Movie.toKnot m') ++ [σ.toKnot.kind])
    rw [ih.2, List.append_assoc]

/-- Concatenated movies present stacked cobordisms: if a movie with steps presents `S` and a
second movie with steps,
which starts at the last diagram of the first, presents `S'` from the last frame of the first,
then the concatenation presents the stack of `S` and `S'`, with the frames listed with the
first movie, the frame at which the two are joined, and the frames listed with the second. -/
theorem represents_toKnot_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y)
    (m' : Movie Y Z) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
    (F₂ : Knot.Frame Z.toCode)
    (J J' : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y))
    (S : Knot.LinkCobordism F₀.link F₁.link) (S' : Knot.LinkCobordism F₁.link F₂.link)
    (hm : m.toKnot.Represents F₀ J F₁ S) (hm' : m'.toKnot.Represents F₁ J' F₂ S')
    (hpos : 0 < @Quiver.Path.length _ Knot.movieQuiver _ _ m.toKnot)
    (hpos' : 0 < @Quiver.Path.length _ Knot.movieQuiver _ _ m'.toKnot) :
    (Movie.toKnot (m.comp m')).Represents F₀ (J ++ ⟨Y.toCode, F₁⟩ :: J') F₂ (S.stack S') := by
  rw [(toKnot_comp m m').1]
  exact hm.comp hm' hpos hpos'

end BarNatan.MovieCodeSanity
