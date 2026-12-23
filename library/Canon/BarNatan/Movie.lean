/-
Movies of link diagrams: the elementary string interactions between oriented link diagrams, and
finite sequences of them.
-/
import Canon.BarNatan.OrientedTangle
import Mathlib.Combinatorics.Quiver.Path

/-!
# Movies of link diagrams

A cobordism between two link diagrams, generically embedded in `ℝ³ × [0, 1]`, is seen as a movie:
a finite sequence of link diagrams in which each diagram arises from the one before by one
elementary string interaction, namely a Reidemeister move, the birth of a circle (a cup), the
death of a circle (a cap), or a saddle.

## Main definitions

* `BarNatan.TangleDiagram.turnback`, `BarNatan.TangleDiagram.circles`: the second crossingless
  tangle diagram with four ends, and the diagrams made of circles without crossings.
* `BarNatan.LocalStep`: the elementary string interactions in their local form, between oriented
  tangle diagrams in a small disk.
* `BarNatan.MovieStep`: one elementary string interaction performed inside an oriented link
  diagram, or a relabelling of its record.
* `BarNatan.Movie`: finite sequences of such steps.
-/

namespace BarNatan

namespace TangleDiagram

/-- Two strands across a disk with four ends that turn back: one joins the ends `0` and `1`, the
other the ends `2` and `3`.  The region `1` lies between the strands, where the base point is,
the region `0` beyond the first strand and the region `2` beyond the second. -/
def turnback : TangleDiagram 4 := ofTable 4 0 ![1, 0, 3, 2] Fin.elim0 3 ![0, 1, 2, 1] 1

/-- The wiring diagram without marked points with `n` closed arcs. -/
def circlesArcs (n : ℕ) : ArcDiagram (Fin 0) (fun _ => 4) 0 :=
  { tableArcs 0 0 ![] (by decide) (by decide) with loops := n }

/-- Closed arcs play no part in the count that tells whether the arcs between marked points can
be drawn in the disk, nor in the counts of the regions and pieces that these arcs make. -/
theorem circlesArcs_counts (n : ℕ) : (circlesArcs n).IsDrawable ∧ (circlesArcs n).numFaces = 0 ∧
    (circlesArcs n).numPieces = 0 :=
  (by decide : (circlesArcs 0).IsDrawable ∧ (circlesArcs 0).numFaces = 0 ∧
    (circlesArcs 0).numPieces = 0)

/-- The diagram without ends made of `n` disjoint circles without crossings, none of them inside
another: the region `0` is the outside of all the circles, and the region `l + 1` is the inside
of the circle `l`. -/
def circles (n : ℕ) : TangleDiagram 0 where
  numCrossings := 0
  arcs := circlesArcs n
  oddOver := Fin.elim0
  regions := n + 1
  region := fun x => Sum.elim (fun q : Fin 0 => q.elim0) (fun y => y.1.elim0) x
  base := fun _ => 0
  sides := fun l => s(0, l.succ)
  isRegions := by
    refine ⟨(circlesArcs_counts n).1,
      fun x => Sum.elim (fun q : Fin 0 => q.elim0) (fun y => y.1.elim0) x,
      ⟨fun q => q.elim0, fun i => i.elim0⟩, fun f _ hf r r' => ?_,
      (congrArg (· + n + 1) (circlesArcs_counts n).2.1).trans
        (congrArg (· + (n + 1)) (circlesArcs_counts n).2.2).symm⟩
    have key : ∀ r : Fin (n + 1), f r = f 0 := by
      intro r
      induction r using Fin.cases with
      | zero => rfl
      | succ l =>
        have h : (Sym2.map f s((0 : Fin (n + 1)), l.succ)).IsDiag := hf l
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h
        exact h.symm
    rw [key r, key r']

end TangleDiagram

namespace OrientedTangleDiagram

/-- The oriented diagram without ends made of `n` disjoint circles without crossings, none of
them inside another: the circle `l` runs counterclockwise, with its inside on its left, if
`ccw l` is true, and clockwise otherwise. -/
def circles (n : ℕ) (ccw : Fin n → Bool) : OrientedTangleDiagram [] :=
  { TangleDiagram.circles n with
    start := fun x => Sum.elim (fun q : Fin 0 => q.elim0) (fun y => y.1.elim0) x
    start_pair := fun x => Sum.elim (fun q : Fin 0 => q.elim0) (fun y => y.1.elim0) x
    start_opp := fun c => c.elim0
    start_outer := fun q => q.elim0
    left := fun l => if ccw l then Fin.succ (n := n) l else (0 : Fin (n + 1))
    left_mem := fun l => by
      change (if ccw l then Fin.succ (n := n) l else (0 : Fin (n + 1))) ∈
        s((0 : Fin (n + 1)), Fin.succ (n := n) l)
      split <;> simp }

/-- The directions at the four ends of a disk whose ends are alternately incoming and outgoing,
the end `0` being incoming when `a` is true. -/
def flatStart (a : Bool) :
    ArcEnd (Fin 0) (fun _ => 4) ([a, !a, a, !a] : List Bool).length → Bool :=
  Sum.elim (fun q => [a, !a, a, !a].get q) (fun y => y.1.elim0)

/-- Two parallel strands across a disk whose four ends are alternately incoming and outgoing,
with their directions. -/
def flat (a : Bool) : OrientedTangleDiagram [a, !a, a, !a] :=
  { TangleDiagram.parallel with
    start := flatStart a
    start_pair := by revert a; decide
    start_opp := fun c => c.elim0
    start_outer := fun _ => rfl
    left := Fin.elim0
    left_mem := fun l => l.elim0 }

/-- Two strands that turn back across a disk whose four ends are alternately incoming and
outgoing, with their directions. -/
def turnback (a : Bool) : OrientedTangleDiagram [a, !a, a, !a] :=
  { TangleDiagram.turnback with
    start := flatStart a
    start_pair := by revert a; decide
    start_opp := fun c => c.elim0
    start_outer := fun _ => rfl
    left := Fin.elim0
    left_mem := fun l => l.elim0 }

end OrientedTangleDiagram

/-- The **elementary string interactions** in their local form, between oriented tangle diagrams
in a small disk with the same directions at the ends:

* `r1`, `r1Inv`: the first Reidemeister move, which removes a curl of a strand, and its inverse,
  for either crossing of the curl and either direction of the strand;
* `r2`, `r2Inv`: the second Reidemeister move, which separates two strands of which one passes
  over the other and back, and its inverse, for all directions of the two strands;
* `r3`, `r3Inv`: the third Reidemeister move, which moves a strand across the crossing of two
  other strands, and its inverse, for all heights and all directions of the three strands;
* `birth`, `death`: the birth of a circle in an empty disk, directed either way, and the death
  of such a circle;
* `saddle`: a saddle, which reconnects two strands across a disk with four ends.

See more: bar-natan-tangles-cobordisms p.30
Convention: each interaction is recorded in one position in its disk; the others (the curl on the other side of its strand, the second move with the other strand on top, the saddle in the other direction) are the same pictures with the base point of the disk moved, and `MovieStep.act` places the disk freely. -/
inductive LocalStep : ∀ {s : List Bool}, OrientedTangleDiagram s → OrientedTangleDiagram s → Type
  | r1 (b a : Bool) :
      LocalStep (OrientedTangleDiagram.kink b a) (OrientedTangleDiagram.strand a)
  | r1Inv (b a : Bool) :
      LocalStep (OrientedTangleDiagram.strand a) (OrientedTangleDiagram.kink b a)
  | r2 (a c : Bool) :
      LocalStep (OrientedTangleDiagram.bigon a c) (OrientedTangleDiagram.parallel a c)
  | r2Inv (a c : Bool) :
      LocalStep (OrientedTangleDiagram.parallel a c) (OrientedTangleDiagram.bigon a c)
  | r3 (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
      LocalStep (OrientedTangleDiagram.triangle h a b c) (OrientedTangleDiagram.triangle' h a b c)
  | r3Inv (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
      LocalStep (OrientedTangleDiagram.triangle' h a b c) (OrientedTangleDiagram.triangle h a b c)
  | birth (b : Bool) :
      LocalStep (OrientedTangleDiagram.circles 0 Fin.elim0)
        (OrientedTangleDiagram.circles 1 fun _ => b)
  | death (b : Bool) :
      LocalStep (OrientedTangleDiagram.circles 1 fun _ => b)
        (OrientedTangleDiagram.circles 0 Fin.elim0)
  | saddle (a : Bool) :
      LocalStep (OrientedTangleDiagram.flat a) (OrientedTangleDiagram.turnback a)

/-- The strings of in and out symbols of the holes of an arc diagram whose hole `0` has the
string `s₀` and whose other holes have the strings `ss j`. -/
abbrev withActiveString {d : ℕ} (s₀ : List Bool) (ss : Fin d → List Bool) :
    Fin (d + 1) → List Bool :=
  Fin.cons (α := fun _ => List Bool) s₀ ss

/-- The oriented tangle diagrams in the holes of an arc diagram whose hole `0` contains `L` and
whose other holes contain the diagrams `T j`. -/
def withActive {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} (L : OrientedTangleDiagram s₀)
    (T : ∀ j, OrientedTangleDiagram (ss j)) :
    ∀ j : Fin (d + 1), OrientedTangleDiagram (withActiveString s₀ ss j) :=
  Fin.cons (α := fun j => OrientedTangleDiagram (withActiveString s₀ ss j)) L T

/-- The tangle diagrams in the holes of an arc diagram whose hole `0` contains `L` and whose
other holes contain the diagrams `T j`, the directions of the strands being forgotten. -/
abbrev pieces {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} (L : OrientedTangleDiagram s₀)
    (T : ∀ j, OrientedTangleDiagram (ss j)) (j : Fin (d + 1)) :
    TangleDiagram (withActiveString s₀ ss j).length :=
  (withActive L T j).toTangleDiagram

/-- The record `Y` is the record `X` of the same oriented tangle diagram, relabelled: the
crossings are renumbered by `e`, the numbering of the four darts at the crossing `c` is rotated
by `r c`, the closed curves without crossings are renumbered by `π`, and the regions are
renumbered in some way.  Arcs go to arcs, over strands to over strands, directions to
directions, the regions at the marked points and at the base point of the disk to the regions
there, and closed curves to closed curves with the same sides and the same side on the left. -/
def OrientedTangleDiagram.IsRelabelling {s : List Bool} (X Y : OrientedTangleDiagram s)
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) : Prop :=
  (∀ x, Y.arcs.pair (TangleDiagram.relabel e r x) = TangleDiagram.relabel e r (X.arcs.pair x)) ∧
  (∀ c, Y.oddOver (e c) = (X.oddOver c != decide (r c = 1 ∨ r c = 3))) ∧
  (∀ x, Y.start (TangleDiagram.relabel e r x) = X.start x) ∧
  ∃ eR : Fin X.regions ≃ Fin Y.regions,
    (∀ x, Y.region (TangleDiagram.relabel e r x) = eR (X.region x)) ∧
    Y.base none = eR (X.base none) ∧
    (∀ l, Y.sides (π l) = (X.sides l).map eR) ∧
    ∀ l, Y.left (π l) = eR (X.left l)

/-- One step of a movie of oriented link diagrams, from the record `X` of a diagram to the
record `Y` of the next one:

* `act`: an elementary string interaction `σ` takes place in a small disk inside the diagram,
  that is in the hole `0` of an oriented planar arc diagram `D` whose other holes contain the
  rest of the diagram, the diagrams `T j`.  The diagram before the interaction is the composite
  of `D` with the first diagram of `σ` and the `T j`, recorded with the numbering `J` of its
  regions and the order `ν` of its closed curves through the seams; the diagram after it is the
  composite of `D` with the second diagram of `σ` and the same `T j`, recorded with `J'` and
  `ν'`;
* `relabel`: the diagram is unchanged and its record is relabelled, the crossings being
  renumbered by `e`, the numbering of the four darts at the crossing `c` being rotated by `r c`,
  the closed curves without crossings being renumbered by `π`, and the regions in some way.

See more: bar-natan-tangles-cobordisms p.30
Convention: a record numbers the crossings, the regions and the closed curves without crossings of a diagram; the step `act` is between the records of the two composites with any numberings of their regions and of their closed curves through the seams, and `relabel` changes the numbering of a record. -/
inductive MovieStep : OrientedTangleDiagram [] → OrientedTangleDiagram [] → Type
  | act {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
      {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
      (T : ∀ j, OrientedTangleDiagram (ss j))
      {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
      (hJ : D.IsRegionGluing (withActive L T) J)
      {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
      (hJ' : D.IsRegionGluing (withActive L' T) J') :
      MovieStep (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
  | relabel {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
      (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
      (h : X.IsRelabelling Y e r π) : MovieStep X Y

/-- The quiver of movies of oriented link diagrams: its vertices are the records of the diagrams
and its arrows are the steps. -/
abbrev movieQuiver : Quiver (OrientedTangleDiagram []) := ⟨MovieStep⟩

/-- A **movie** from the oriented link diagram `X` to the oriented link diagram `Y`: a finite
sequence of steps, each an elementary string interaction inside the diagram or a relabelling of
its record, leading from `X` to `Y`; that is, a path from `X` to `Y` in the quiver of movies.

See more: bar-natan-tangles-cobordisms p.30 -/
abbrev Movie (X Y : OrientedTangleDiagram []) : Type := @Quiver.Path _ movieQuiver X Y

/-- The movie without steps. -/
abbrev Movie.nil (X : OrientedTangleDiagram []) : Movie X X := @Quiver.Path.nil _ movieQuiver X

/-- The movie `m` followed by the step `σ`. -/
abbrev Movie.snoc {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (σ : MovieStep Y Z) :
    Movie X Z :=
  @Quiver.Path.cons _ movieQuiver _ _ _ m σ

end BarNatan
