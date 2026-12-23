/-
The movie of codes of link diagrams that underlies a movie of oriented tangle diagrams without
ends, by which such a movie presents a link cobordism.
-/
import Canon.BarNatan.Movie
import Canon.BarNatan.LinkCode
import Canon.Knot.Movie

/-!
# Movies of tangle diagrams as movies of link cobordisms

A movie of oriented link diagrams, each given as a tangle diagram in a disk without ends, is a
movie in the sense of `Knot.Movie`: a chain of codes `Diagram.PD` with a step between any two
consecutive codes, which records the kind of the change and which darts and closed curves
without crossings persist, join or split.  Through it a movie presents a link cobordism
(`Knot.Movie.Represents`).

For an elementary string interaction in the hole `0` of an arc diagram `D`, everything outside
that hole persists; inside it the crossings of a third Reidemeister move persist, and all other
crossings and circles are created or destroyed.

## Main definitions

* `BarNatan.LocalStep.kind`: the kind of an elementary string interaction.
* `BarNatan.TangleDiagram.LeadsTo`: the end of the disk to which a strand leads.
* `BarNatan.ArcDiagram.OnStrand`: two marked points of a composite diagram lie on one strand.
* `BarNatan.MovieStep.toKnot`: the step between link codes that underlies a step of a movie.
* `BarNatan.Movie.toKnot`: the movie of link codes that underlies a movie.
-/

namespace BarNatan

/-- The marked point at which one arrives by following a strand of a tangle diagram from the
marked point `x`: along the arc that starts at `x` and then, `n` times, straight through the
crossing where one has arrived and along the arc that starts on the other side, as long as the
strand has not left the disk.  It is an end of the disk once the strand has left the disk, and
a dart as long as it has not. -/
def TangleDiagram.follow {k : ℕ} (T : TangleDiagram k) (n : ℕ)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k) :
    ArcEnd (Fin T.numCrossings) (fun _ => 4) k :=
  (Sum.elim Sum.inl fun y => T.arcs.pair (Sum.inr ⟨y.1, y.2 + 2⟩))^[n] (T.arcs.pair x)

/-- The strand of a tangle diagram that is followed from the marked point `x`, along the arc
that starts at `x` and straight through every crossing that it meets, leaves the disk at the
end `q`.  A strand passes at most twice through each crossing. -/
def TangleDiagram.LeadsTo {k : ℕ} (T : TangleDiagram k)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k) (q : Fin k) : Prop :=
  T.follow (2 * T.numCrossings) x = Sum.inl q

/-- The dart `p` of the crossing `c` of `L` and the dart `p'` of the crossing `c'` of `L'` are
the same end of a strand at the crossing of the same two strands, for two tangle diagrams in
the same disk: the strands through these darts lead to the same end of the disk, and so do the
strands through the next darts counterclockwise.  In a third Reidemeister move this matches
the darts of the three crossings before the move with those after it; in the other elementary
string interactions one of the two diagrams has no crossing. -/
def TangleDiagram.SameEnd {k : ℕ} (L L' : TangleDiagram k) (c : Fin L.numCrossings) (p : Fin 4)
    (c' : Fin L'.numCrossings) (p' : Fin 4) : Prop :=
  ∃ q q', L.LeadsTo (Sum.inr ⟨c, p⟩) q ∧ L'.LeadsTo (Sum.inr ⟨c', p'⟩) q ∧
    L.LeadsTo (Sum.inr ⟨c, p + 1⟩) q' ∧ L'.LeadsTo (Sum.inr ⟨c', p' + 1⟩) q'

instance TangleDiagram.decidableLeadsTo {k : ℕ} (T : TangleDiagram k)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k) (q : Fin k) : Decidable (T.LeadsTo x q) :=
  inferInstanceAs (Decidable (_ = _))

instance TangleDiagram.decidableSameEnd {k : ℕ} (L L' : TangleDiagram k)
    (c : Fin L.numCrossings) (p : Fin 4) (c' : Fin L'.numCrossings) (p' : Fin 4) :
    Decidable (L.SameEnd L' c p c' p') := by
  delta TangleDiagram.SameEnd
  infer_instance

instance TangleDiagram.decidableSameEndZMod {k : ℕ} (L L' : TangleDiagram k)
    (c : Fin L.numCrossings) (p : ZMod 4) (c' : Fin L'.numCrossings) (p' : ZMod 4) :
    Decidable (L.SameEnd L' c p c' p') :=
  TangleDiagram.decidableSameEnd L L' c p c' p'

/-- The **kind** of an elementary string interaction: a Reidemeister move (one of the three
moves, in either direction), the birth of a circle (a cup), the death of a circle (a cap), or a
saddle.

See more: bar-natan-tangles-cobordisms p.30 -/
def LocalStep.kind : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s}, LocalStep L L' →
    Knot.MoveKind
  | _, _, _, .birth _ => .birth
  | _, _, _, .death _ => .death
  | _, _, _, .saddle _ => .saddle
  | _, _, _, _ => .reidemeister

namespace ArcDiagram

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0)
  (P P' : ∀ i, TangleDiagram (ks i))

/-- The marked point of a piece at which a dart of a composite tangle diagram sits, the
crossings of the composite being those of the piece `0`, followed by those of the piece `1`,
and so on: the dart `p` of the crossing with the number of the pair `(i, c)` is the dart `p` of
the crossing `c` of the piece `i`. -/
def dartPoint (y : Fin (∑ i, (P i).numCrossings) × ZMod 4) :
    SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4) :=
  Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1, Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩⟩

/-- The seam along which the pieces are placed into the holes of a diagram, extended across the
crossings when `through` is true: a dart is then identified with the opposite dart of its
crossing, so that the strands run straight through the crossings. -/
def strandSeam (through : Bool) :
    SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4) →
      SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4)
  | Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩ =>
    Sum.inr ⟨i, Sum.inr ⟨c, (if through then (p : Fin 4) + 2 else p : Fin 4)⟩⟩
  | z => substSeam z

theorem strandSeam_involutive (through : Bool) : Function.Involutive (strandSeam P through) := by
  rintro ((q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩)
  · rfl
  · rfl
  · rfl
  · cases through
    · rfl
    · have h : ∀ p : Fin 4, p + 2 + 2 = p := by decide
      exact congrArg (fun p : Fin 4 => (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩ :
        SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4))) (h p)

/-- Two marked points of `D` and of the pieces placed into its holes lie on the same strand of
the composite diagram: they are joined by a chain of arcs of `D`, arcs of the pieces and seams.
If `through` is true the strands are also followed straight through the crossings, so that a
strand is a whole component of the link diagram; if not, a strand ends at the crossings. -/
def OnStrand (through : Bool)
    (z w : SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4)) : Prop :=
  (curveSetoid (substArc_involutive D fun i => (P i).arcs) (strandSeam_involutive P through)).r
    z w

instance decidableOnStrand (through : Bool)
    (z w : SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4)) :
    Decidable (D.OnStrand P through z w) := by
  delta OnStrand
  infer_instance

/-- The closed curve number `n` of the composite of `D` with the pieces `P`, one of the curves
made of arcs of `D` and of the pieces, which come after the closed arcs of `D` and of the
pieces in the order `ν`, passes through a marked point of `D` that lies on the strand of the
dart `y` in the composite of `D` with the pieces `P'`. -/
def LoopOnStrand (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃
      D.SubstLoop fun i => (P i).arcs) (through : Bool)
    (n : Fin (D.subst fun i => (P i).arcs).loops) (y : Fin (∑ i, (P' i).numCrossings) × ZMod 4) :
    Prop :=
  ∃ (q : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs))) (z : ArcEnd (Fin d) ks 0),
    (n : ℕ) = D.loops + ∑ i, (P i).arcs.loops + q ∧ Quotient.mk _ (Sum.inl z) = (ν q).1 ∧
      D.OnStrand P' through (Sum.inl z) (dartPoint P' y)

end ArcDiagram

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (L L' : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- A dart before an elementary string interaction in the hole `0` of `D` and the dart that it
is after it: a dart of a crossing outside the hole `0` and the same dart of the same crossing,
or two darts of crossings in the hole `0` that are the same end of a strand at the crossing of
the same two strands. -/
def actDart (x : Fin (∑ j, (pieces L T j).numCrossings) × ZMod 4)
    (y : Fin (∑ j, (pieces L' T j).numCrossings) × ZMod 4) : Prop :=
  (∃ (j : Fin d) (c : Fin (T j).numCrossings),
      (x.1 : ℕ) = finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (pieces L T i).numCrossings) ∧
        (y.1 : ℕ) = finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (pieces L' T i).numCrossings) ∧
        y.2 = x.2) ∨
    ∃ (c : Fin L.numCrossings) (c' : Fin L'.numCrossings),
      (x.1 : ℕ) = finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (pieces L T i).numCrossings) ∧
        (y.1 : ℕ) = finSigmaFinEquiv (⟨0, c'⟩ : Σ i, Fin (pieces L' T i).numCrossings) ∧
        L.toTangleDiagram.SameEnd L'.toTangleDiagram c x.2 c' y.2

/-- A closed curve without crossings before an elementary string interaction in the hole `0` of
`D` and the closed curve that it is after it: a closed arc of `D` and the same arc, a closed arc
of a piece outside the hole `0` and the same arc, or two closed curves made of arcs of `D` and
of the pieces that pass through the same marked point of `D` and do not meet the hole `0`. -/
def actLoop (n : Fin (D.subst fun j => (pieces L T j).arcs).loops)
    (n' : Fin (D.subst fun j => (pieces L' T j).arcs).loops) : Prop :=
  ((n : ℕ) < D.loops ∧ (n' : ℕ) = n) ∨
    (∃ (j : Fin d) (m : Fin (T j).arcs.loops),
      (n : ℕ) = D.loops +
          (finSigmaFinEquiv (⟨j.succ, m⟩ : Σ i, Fin (pieces L T i).arcs.loops) : ℕ) ∧
        (n' : ℕ) = D.loops +
          (finSigmaFinEquiv (⟨j.succ, m⟩ : Σ i, Fin (pieces L' T i).arcs.loops) : ℕ)) ∨
    ∃ (q : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)))
      (q' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)))
      (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0),
      (n : ℕ) = D.loops + ∑ i, (pieces L T i).arcs.loops + q ∧
        (n' : ℕ) = D.loops + ∑ i, (pieces L' T i).arcs.loops + q' ∧
        Quotient.mk _ (Sum.inl z) = (ν q).1 ∧ Quotient.mk _ (Sum.inl z) = (ν' q').1 ∧
        ∀ p, Quotient.mk _ (Sum.inl (Sum.inr ⟨0, p⟩)) ≠ (ν q).1

end Act

/-- The step between codes of link diagrams that underlies a step of a movie of oriented tangle
diagrams without ends.

For an elementary string interaction in the hole `0` of `D`, the kind is that of the
interaction.  The darts and the closed curves outside the hole `0` persist, and so do the darts
of the crossings of a third Reidemeister move.  A closed curve without crossings through the
hole `0` before the interaction is related to the darts after it on whose strands it has come
to lie, and a dart before the interaction to the closed curves without crossings after it that
have come off its strand; here a strand is a whole component for a Reidemeister move, and an
arc between two crossings for a birth, a death or a saddle.

A relabelling is an isotopy of the plane that keeps the diagram: a dart is related to the same
dart under its new name, a closed curve to the same curve under its new number. -/
def MovieStep.toKnot : ∀ {X Y : OrientedTangleDiagram []},
    MovieStep X Y → Knot.MovieStep X.toCode Y.toCode
  | _, _, @MovieStep.act _ _ _ D L L' σ T _ _ ν _ _ _ ν' _ =>
    (σ.kind, actDart L L' T, actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν',
      D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν
        (decide (σ.kind = .reidemeister)),
      fun x n' => D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L' T) (pieces L T) ν'
        (decide (σ.kind = .reidemeister)) n' x)
  | _, _, .relabel e r π _ =>
    (.isotopy,
      fun x y => y = OrientedTangleDiagram.dartOf (TangleDiagram.relabel e r (Sum.inr ⟨x.1, x.2⟩)),
      fun n n' => π n = n', fun _ _ => False, fun _ _ => False)

/-- The **movie of link diagrams** that underlies a movie of oriented tangle diagrams without
ends: the chain of the codes of the link diagrams drawn by its diagrams, with, between any two
consecutive codes, the step that records the kind of the change (a Reidemeister move, a birth,
a death, a saddle, or an isotopy of the plane for a relabelling) and which darts and closed
curves without crossings persist, join or split.  Through it a movie of tangle diagrams
presents a link cobordism in `ℝ³ × [0, 1]`, as in `Knot.Movie.Represents`.

See more: bar-natan-tangles-cobordisms p.30
Convention: a step also records which darts and crossingless closed curves persist: all outside the small disk do, a third Reidemeister move keeps its crossings, and a closed curve through the disk is tied to the darts of the strand it joins or leaves (for a Reidemeister move: the whole component). -/
def Movie.toKnot {X : OrientedTangleDiagram []} : ∀ {Y : OrientedTangleDiagram []},
    Movie X Y → Knot.Movie X.toCode Y.toCode
  | _, @Quiver.Path.nil _ movieQuiver _ => Knot.Movie.nil _
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ => (Movie.toKnot m).snoc σ.toKnot

end BarNatan
