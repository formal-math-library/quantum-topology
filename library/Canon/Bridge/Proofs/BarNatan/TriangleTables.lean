/-
The points that correspond at the triangle of a third move, as tables of darts.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleTransfer

/-!
# Tables of darts at the triangle

In the standard form of a third move the sides of the triangle go, in the slide, with ends of the
arcs that they lie on, in one way at the smoothing with the bigon and in another where the apex
has the smoothing `1`.  Here these rules are written on the darts of the first diagram named with
the apex last.  They are the same for the mirror images, whose darts are shifted at each
crossing.

## Main definitions

* `BarNatan.OrientedTangleDiagram.frameEnd`: the darts at which the sides end;
* `BarNatan.OrientedTangleDiagram.bigonDart`, `isotopyDart`: the two tables.
-/

namespace BarNatan.OrientedTangleDiagram

variable (o : Fin 3 → Bool)

/-- The dart at which the side before the one from the corner `i` ends. -/
def frameEnd (i : Fin 3) : Σ _ : Fin 3, Fin 4 :=
  ⟨(frameLeave o i).1, (frameLeave o i).2 - frameStep o⟩

/-- Each side is moved to an end of its arc at the smoothing with the bigon, and then slid. -/
def bigonDart (x : Σ _ : Fin 3, Fin 4) : Σ _ : Fin 3, Fin 4 :=
  triangleFlip
    (if x ∈ [frameLeave o 0, frameEnd o 1] then
      ⟨(frameLeave o 0).1, (frameLeave o 0).2 + frameStep o⟩
    else if x ∈ [frameLeave o 1, frameEnd o 2, frameLeave o 2, frameEnd o 0] then
      ⟨(frameLeave o 0).1, (frameLeave o 0).2 + 2⟩
    else x)

/-- The two sides at the apex are moved to ends of their arcs where it has the smoothing `1`,
and then slid. -/
def isotopyDart (x : Σ _ : Fin 3, Fin 4) : Σ _ : Fin 3, Fin 4 :=
  triangleFlip
    (if x ∈ [frameLeave o 1, frameEnd o 2] then
      ⟨(frameEnd o 2).1, (frameEnd o 2).2 - frameStep o⟩
    else if x ∈ [frameLeave o 2, frameEnd o 0] then ⟨(frameEnd o 2).1, (frameEnd o 2).2 + 2⟩
    else x)

end BarNatan.OrientedTangleDiagram
