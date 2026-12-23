/-
Codes of link diagrams on the annulus: a plane code with the arcs met by a path from the puncture.
-/
import Canon.Diagram.Circle
import Canon.Diagram.Isthmus
import Mathlib.Algebra.Ring.Parity

/-!
# Diagrams on the annulus

A diagram on the annulus is a diagram on the sphere minus two points `X` and `O`, which stand for
the inner and the outer boundary.  Its code is the code of the diagram on the sphere together
with the list of the arcs that a generic path `γ` from `X` to `O` meets, in their order along
`γ`.  This list tells which circles of a smoothing separate `X` from `O` and how these circles
are nested, and so it carries what a code of a plane diagram forgets.

## Main definitions

* `Diagram.PD.Side`, `Diagram.PD.otherSide`: the sides of the arcs of a diagram.
* `Diagram.PD.IsPuncturePath`: a list of sides is the list met by a path through the regions.
* `Diagram.AnnularPD`: the code of a diagram on the annulus.
* `Diagram.AnnularPD.IsEssential`: the circles of a smoothing that separate `X` from `O`.
* `Diagram.AnnularPD.circleSign`: the sign `ε` of an essential circle.
-/

namespace Diagram

namespace PD

/-- A side of an arc of the diagram: for an arc between crossings, the dart `d` stands for the
side to the right of the arc that leaves its crossing at `d`; a loop without crossings has two
sides, named by the two Booleans. -/
abbrev Side (D : PD) : Type := D.Dart ⊕ (Fin D.loops × Bool)

/-- The other side of the same arc. -/
def otherSide (D : PD) : D.Side → D.Side :=
  Sum.map D.edge fun p => (p.1, !p.2)

/-- The arc of which a side is given. -/
def sideEdge (D : PD) : D.Side → D.Edge :=
  Sum.map (Quotient.mk D.edgeSetoid) Prod.fst

/-- Two sides face the same region of the piece of the diagram that they belong to.  For darts
this is to lie on one cycle of the walk `Diagram.PD.nextCorner` around the regions; the two sides
of a loop face its two regions. -/
def SameFace (D : PD) : D.Side → D.Side → Prop
  | .inl d, .inl d' => D.nextCorner.SameCycle d d'
  | .inr p, .inr q => p = q
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

instance (D : PD) : ∀ a b : D.Side, Decidable (D.SameFace a b)
  | .inl d, .inl d' => inferInstanceAs (Decidable (D.nextCorner.SameCycle d d'))
  | .inr p, .inr q => inferInstanceAs (Decidable (p = q))
  | .inl _, .inr _ => inferInstanceAs (Decidable False)
  | .inr _, .inl _ => inferInstanceAs (Decidable False)

/-- Two sides belong to one connected piece of the diagram: their crossings are joined by arcs,
or they are sides of one loop. -/
def SamePiece (D : PD) : D.Side → D.Side → Prop
  | .inl d, .inl d' => d'.1 ∈ D.ball d.1 D.numCrossings
  | .inr p, .inr q => p.1 = q.1
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

instance (D : PD) : ∀ a b : D.Side, Decidable (D.SamePiece a b)
  | .inl d, .inl d' => inferInstanceAs (Decidable (d'.1 ∈ D.ball d.1 D.numCrossings))
  | .inr p, .inr q => inferInstanceAs (Decidable (p.1 = q.1))
  | .inl _, .inr _ => inferInstanceAs (Decidable False)
  | .inr _, .inl _ => inferInstanceAs (Decidable False)

/-- Between the entries `i` and `j` of the list `γ`, every piece that is met is left into the
same face from which it was entered: if `k` and `m` are the first and the last meeting with one
piece strictly between `i` and `j`, the side of `k` and the other side of `m` face one region of
that piece. -/
def ReturnsBetween (D : PD) (γ : List D.Side) (i j : Fin γ.length) : Prop :=
  ∀ k m : Fin γ.length, i < k → k ≤ m → m < j → D.SamePiece (γ.get k) (γ.get m) →
    (∀ l, i < l → l < j → D.SamePiece (γ.get k) (γ.get l) → k ≤ l ∧ l ≤ m) →
      D.SameFace (γ.get k) (D.otherSide (γ.get m))

instance (D : PD) (γ : List D.Side) (i j : Fin γ.length) : Decidable (D.ReturnsBetween γ i j) := by
  unfold ReturnsBetween
  infer_instance

/-- The list `γ` is the record of a path in the sphere that crosses the diagram away from its
crossings, each entry being the side from which an arc is reached.  Let the entries `i < j` be
two successive meetings with one piece.  Then the path reaches the arc of `j` from the face of
this piece into which it passed at `i`; and every other piece that it meets in between is left
into the same face from which it was entered, because the piece of `i` and `j` lies in a single
face of that other piece. -/
def IsPuncturePath (D : PD) (γ : List D.Side) : Prop :=
  ∀ i j : Fin γ.length, i < j → D.SamePiece (γ.get i) (γ.get j) →
    (∀ l, i < l → l < j → ¬ D.SamePiece (γ.get i) (γ.get l)) →
      D.SameFace (D.otherSide (γ.get i)) (γ.get j) ∧ D.ReturnsBetween γ i j

instance (D : PD) (γ : List D.Side) : Decidable (D.IsPuncturePath γ) := by
  unfold IsPuncturePath
  infer_instance

end PD

/-- The code of a link diagram on the annulus, regarded as the sphere minus the two points `X`
and `O`: the code `toPD` of the diagram on the sphere and the list `gamma` of the arcs met by a
path from `X` to `O` that avoids the crossings, in their order along the path, each named by its
side from which the path arrives.

See more: glw-annular-khovanov-homology p.8
See more: glw-annular-khovanov-homology p.16
Convention: the annulus is the sphere minus X and O; the diagram is recorded by a code and by the ordered meetings with a generic path from X to O (the source's arc γ; it may cross itself, which changes no parity); the path may meet the diagram nowhere, and then no circle is essential. -/
structure AnnularPD where
  /-- The code of the diagram on the sphere. -/
  toPD : PD
  /-- The sides from which the path from `X` to `O` reaches the arcs that it crosses, in order. -/
  gamma : List toPD.Side
  /-- The list is the record of a path through the regions of the diagram. -/
  isPuncturePath : toPD.IsPuncturePath gamma := by decide

namespace AnnularPD

variable (A : AnnularPD)

/-- The circle of the state `s` that the path crosses at its `i`-th meeting with the diagram. -/
def meetingCircle (s : A.toPD.State) (i : Fin A.gamma.length) : A.toPD.Circle s :=
  A.toPD.circleOf s (A.toPD.sideEdge (A.gamma.get i))

/-- A circle of a state is essential if it separates `X` from `O`, that is, if the path from `X`
to `O` crosses it an odd number of times; otherwise it is trivial.

See more: aps-categorification-kauffman-bracket p.4
See more: glw-annular-khovanov-homology p.12
Convention: on the sphere minus X and O a simple closed curve separates X from O exactly when a generic path from X to O crosses it an odd number of times, exactly when it is not null-homotopic, exactly when it bounds no disc in the annulus. -/
def IsEssential (s : A.toPD.State) (C : A.toPD.Circle s) : Prop :=
  Odd (Finset.univ.filter fun i => A.meetingCircle s i = C).card

instance (s : A.toPD.State) (C : A.toPD.Circle s) : Decidable (A.IsEssential s C) := by
  unfold IsEssential
  infer_instance

/-- The essential circles other than `C` that lie on the side of `X` of `C`: those that the path
from `X` meets before it meets `C` for the first time. -/
def innerEssentialCircles (s : A.toPD.State) (C : A.toPD.Circle s) :
    Finset (A.toPD.Circle s) :=
  Finset.univ.filter fun C' => A.IsEssential s C' ∧ C' ≠ C ∧
    ∃ i, A.meetingCircle s i = C' ∧ ∀ j, A.meetingCircle s j = C → i < j

/-- The sign `ε(C) = (-1)^X(C)` of an essential circle `C` of a state, where `X(C)` is the number
of the essential circles that lie on the same side of `C` as the point `X`.  The innermost
essential circle has sign `1`, and the signs alternate outwards.

See more: glw-annular-khovanov-homology p.12
Convention: the side of X is read along the path γ: an essential circle lies there exactly when γ, coming from X, meets it before its first meeting with C; the sign is used for essential circles only; on a trivial circle the same count, of the essential circles that γ meets before it, gives a default value. -/
def circleSign (s : A.toPD.State) (C : A.toPD.Circle s) : ℤ :=
  (-1) ^ (A.innerEssentialCircles s C).card

end AnnularPD

end Diagram
