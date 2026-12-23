/-
Steps of movies of labelled codes: chains of moves, births, deaths and saddles that keep track
of the components.
-/
import Canon.Lemmas.Diagram.TrackedChain
import Canon.Diagram.Resolve
import Canon.Lemmas.Khovanov.MergeSplit

/-!
# Steps of movies of labelled codes

A movie of a surface in `ℝ³ × [0, 1]` shows, between consecutive levels, a sequence of
Reidemeister moves, the birth of a circle, the death of a circle, or a saddle.  Here the levels
are oriented codes whose components carry labels (`Diagram.PD.LabelledCode`), and a curve keeps
its label as long as it is not involved in a saddle:

* a sequence of moves is a `Diagram.PD.TrackedChain`;
* a birth adds a component without crossings (`Diagram.PD.addLoop`) with a new label, a death
  removes one;
* a saddle passes from the `0`-smoothing to the `1`-smoothing of a crossing `c` of a code `Q`
  in whose cube of resolutions every edge merges two circles or splits one
  (`KhovanovB.IsMergeSplit`), as in the cube of a planar code.  At a merge of the curves labelled
  `a` and `b` the new curve is labelled `a`; at a split of the curve labelled `a` the two new
  curves are labelled `a` and `b`.

`Diagram.PD.IsLabelledStep` is one such step between two given labelled codes, and
`Diagram.PD.IsMovieStep` a step between chains of moves.  Two labels, one before and one after a
step, are related (`Diagram.PD.StepKind.Rel`) when their curves lie on one component of the
surface of the step.
-/

namespace Diagram

namespace PD

variable {ι : Type*}

/-- The kinds of steps of a movie of labelled codes: a chain of Reidemeister moves, a birth, a
death, the merge of the curves labelled `a` and `b` into a curve labelled `a`, the split of the
curve labelled `a` into curves labelled `a` and `b`. -/
inductive StepKind (ι : Type*) where
  | chain
  | birth
  | death
  | merge (a b : ι)
  | split (a b : ι)

namespace StepKind

/-- The labels `x` before a step and `y` after it belong to one component of the surface of the
step: they are equal, or `x` is merged into `y`, or `y` is split off `x`. -/
def Rel : StepKind ι → ι → ι → Prop
  | chain, x, y => x = y
  | birth, x, y => x = y
  | death, x, y => x = y
  | merge a b, x, y => x = y ∨ (x = b ∧ y = a)
  | split a b, x, y => x = y ∨ (x = a ∧ y = b)

/-- The Euler characteristic of the surface of a step, which is the amount by which its map
shifts the filtration of Lee homology. -/
def degree : StepKind ι → ℤ
  | chain => 0
  | birth => 1
  | death => 1
  | merge _ _ => -1
  | split _ _ => -1

/-- Whether a step is a saddle. -/
def isSaddle : StepKind ι → Bool
  | merge _ _ => true
  | split _ _ => true
  | _ => false

end StepKind

/-- A component of the smoothing `Q.resolve c e` touches the smoothed crossing: it contains a
dart joined to `c` by an arc of `Q`, or it is one of the components without crossings that the
smoothing has closed up. -/
def TouchesSaddle (Q : PD) (c : Q.Crossing) (e : Bool) (C : (Q.resolve c e).Component) : Prop :=
  (∃ u : (Q.resolve c e).Dart, (Q.edge (Q.resolveDart c e u)).1 = c ∧
      C = (Q.resolve c e).componentOf u) ∨
    ∃ l : Fin (Q.resolve c e).loops, Q.loops ≤ l.1 ∧ C = (Q.resolve c e).loopComponent l

/-- The labelled code `Y` is obtained from the labelled code `X` by a step of the given kind.

* `chain`: a tracked chain of Reidemeister moves.
* `birth`: `Y` is `X` with one more component without crossings, the last one; the other
  components keep their directions and labels.
* `death`: the same with `X` and `Y` exchanged.
* `merge a b`, `split a b`: `X` and `Y` are the `0`-smoothing and the `1`-smoothing of a crossing
  `c` of a code `Q` all of whose smoothings of crossings merge two circles or split one, with the
  same directions on their darts.  At a merge the components
  of `X` that touch the saddle are labelled `a` and `b`, both labels occurring, those of `Y` are
  labelled `a`, the label `b` is not used in `Y`, and every dart and every component without
  crossings of `Q` keeps its label unless this is `b`, which becomes `a`.  A split is the same
  with the roles of `X` and `Y` exchanged. -/
inductive IsLabelledStep : StepKind ι → LabelledCode ι → LabelledCode ι → Prop
  | chain {X Y : LabelledCode ι} (h : TrackedChain X Y) : IsLabelledStep .chain X Y
  | birth (D : PD) (o : D.Orientation) (o' : D.addLoop.Orientation) (ho : o'.out = o.out)
      (lab : D.Component → ι) (hlab : Function.Injective lab)
      (lab' : D.addLoop.Component → ι) (hlab' : Function.Injective lab')
      (hdart : ∀ d : D.Dart, lab' (D.addLoop.componentOf d) = lab (D.componentOf d))
      (hloop : ∀ l : Fin D.loops,
        lab' (D.addLoop.loopComponent l.castSucc) = lab (D.loopComponent l)) :
      IsLabelledStep .birth ⟨D, o, lab, hlab⟩ ⟨D.addLoop, o', lab', hlab'⟩
  | death (D : PD) (o : D.Orientation) (o' : D.addLoop.Orientation) (ho : o'.out = o.out)
      (lab : D.Component → ι) (hlab : Function.Injective lab)
      (lab' : D.addLoop.Component → ι) (hlab' : Function.Injective lab')
      (hdart : ∀ d : D.Dart, lab' (D.addLoop.componentOf d) = lab (D.componentOf d))
      (hloop : ∀ l : Fin D.loops,
        lab' (D.addLoop.loopComponent l.castSucc) = lab (D.loopComponent l)) :
      IsLabelledStep .death ⟨D.addLoop, o', lab', hlab'⟩ ⟨D, o, lab, hlab⟩
  | merge (Q : PD) (hQ : KhovanovB.IsMergeSplit Q) (c : Q.Crossing)
      (o₀ : (Q.resolve c false).Orientation) (o₁ : (Q.resolve c true).Orientation)
      (ho : o₁.out = o₀.out)
      (lab₀ : (Q.resolve c false).Component → ι) (hlab₀ : Function.Injective lab₀)
      (lab₁ : (Q.resolve c true).Component → ι) (hlab₁ : Function.Injective lab₁)
      (a b : ι) (hab : a ≠ b)
      (hdart : ∀ u : (Q.resolve c false).Dart, (StepKind.merge a b).Rel
        (lab₀ ((Q.resolve c false).componentOf u)) (lab₁ ((Q.resolve c true).componentOf u)))
      (hloop : ∀ l : Fin Q.loops, (StepKind.merge a b).Rel
        (lab₀ ((Q.resolve c false).loopComponent (Fin.castAdd _ l)))
        (lab₁ ((Q.resolve c true).loopComponent (Fin.castAdd _ l))))
      (hgone : ∀ C, lab₁ C ≠ b)
      (htouch₀ : ∀ C, TouchesSaddle Q c false C → lab₀ C = a ∨ lab₀ C = b)
      (ha : ∃ C, TouchesSaddle Q c false C ∧ lab₀ C = a)
      (hb : ∃ C, TouchesSaddle Q c false C ∧ lab₀ C = b)
      (htouch₁ : ∀ C, TouchesSaddle Q c true C → lab₁ C = a) :
      IsLabelledStep (.merge a b) ⟨Q.resolve c false, o₀, lab₀, hlab₀⟩
        ⟨Q.resolve c true, o₁, lab₁, hlab₁⟩
  | split (Q : PD) (hQ : KhovanovB.IsMergeSplit Q) (c : Q.Crossing)
      (o₀ : (Q.resolve c false).Orientation) (o₁ : (Q.resolve c true).Orientation)
      (ho : o₁.out = o₀.out)
      (lab₀ : (Q.resolve c false).Component → ι) (hlab₀ : Function.Injective lab₀)
      (lab₁ : (Q.resolve c true).Component → ι) (hlab₁ : Function.Injective lab₁)
      (a b : ι) (hab : a ≠ b)
      (hdart : ∀ u : (Q.resolve c false).Dart, (StepKind.split a b).Rel
        (lab₀ ((Q.resolve c false).componentOf u)) (lab₁ ((Q.resolve c true).componentOf u)))
      (hloop : ∀ l : Fin Q.loops, (StepKind.split a b).Rel
        (lab₀ ((Q.resolve c false).loopComponent (Fin.castAdd _ l)))
        (lab₁ ((Q.resolve c true).loopComponent (Fin.castAdd _ l))))
      (hnew : ∀ C, lab₀ C ≠ b)
      (htouch₁ : ∀ C, TouchesSaddle Q c true C → lab₁ C = a ∨ lab₁ C = b)
      (ha : ∃ C, TouchesSaddle Q c true C ∧ lab₁ C = a)
      (hb : ∃ C, TouchesSaddle Q c true C ∧ lab₁ C = b)
      (htouch₀ : ∀ C, TouchesSaddle Q c false C → lab₀ C = a) :
      IsLabelledStep (.split a b) ⟨Q.resolve c false, o₀, lab₀, hlab₀⟩
        ⟨Q.resolve c true, o₁, lab₁, hlab₁⟩

/-- The labelled code `Y` is obtained from the labelled code `X` by a step of a movie of the
given kind: a tracked chain of Reidemeister moves, then a step of this kind, then a tracked chain
again. -/
def IsMovieStep (κ : StepKind ι) (X Y : LabelledCode ι) : Prop :=
  ∃ X₁ Y₁, TrackedChain X X₁ ∧ IsLabelledStep κ X₁ Y₁ ∧ TrackedChain Y₁ Y

/-- A step between two given codes is a step of a movie, with empty chains. -/
theorem IsLabelledStep.isMovieStep {κ : StepKind ι} {X Y : LabelledCode ι}
    (h : IsLabelledStep κ X Y) : IsMovieStep κ X Y :=
  ⟨X, Y, TrackedChain.refl X, h, TrackedChain.refl Y⟩

end PD

end Diagram
