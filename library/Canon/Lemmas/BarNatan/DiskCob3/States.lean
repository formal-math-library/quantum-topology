/-
The smoothings of a picture of crossings, and the curves that they consist of.
-/
import Canon.BarNatan.Bracket.DiskCrossing
import Canon.Lemmas.BarNatan.DiskCob3.Picture

/-!
# The smoothings of a picture of crossings

A picture whose holes have four marked points is a picture of crossings: when every hole is filled
with one of the two smoothings of a crossing, a smoothing of the whole disc arises.  The curves of
this smoothing can be followed in the wiring diagram of the picture, step by step from hole to hole.

## Main definitions

* `BarNatan.ArcPicture.state`: the smoothings of a picture of crossings.
* `BarNatan.ArcPicture.stateCob`: the cobordisms between them.
* `BarNatan.ArcDiagram.fillStep`: one step along the curves of a smoothing.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- The dart that a smoothing of a crossing joins to the dart `p`.  The smoothing `true` joins `0`
and `3`, `1` and `2`, and the smoothing `false` joins `0` and `1`, `2` and `3`. -/
def smoothedDart (t : Bool) (p : Fin 4) : Fin 4 := if t then p.rev else ![1, 0, 3, 2] p

namespace ArcDiagram

variable {ι : Type} {k : ℕ} (W : ArcDiagram ι (fun _ => 4) k)

/-- One step along the curves of a wiring diagram with some holes filled.  The hole `j` is filled
with the smoothing `b` of a crossing if `f j = some b`, and it is free if `f j = none`.  A point on
the outer circle or on a free hole is not moved. -/
def fillStep (f : ι → Option Bool) : ArcEnd ι (fun _ => 4) k → ArcEnd ι (fun _ => 4) k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨j, p⟩ => (f j).elim (Sum.inr ⟨j, p⟩) fun b => W.pair (Sum.inr ⟨j, smoothedDart b p⟩)

/-- All curves end on the outer circle, after at most `m` steps, when every hole `j` is filled with
the smoothing `t j`. -/
def IsOpenState (t : ι → Bool) (m : ℕ) : Prop := ∀ x, ((W.fillStep (some ∘ t))^[m] x).isLeft

/-- All holes but `i` are filled, the hole `j` with the smoothing `t j`. -/
def fillOthers [DecidableEq ι] (t : ι → Bool) (i : ι) : ι → Option Bool :=
  Function.update (some ∘ t) i none

end ArcDiagram

namespace ArcPicture

variable {ι : Type} [Finite ι] {k : ℕ} {P : ArcPicture ι (fun _ => 4) k} (hP : P.IsCollared)

/-- The smoothing of a picture of crossings that has the smoothing `t c` at every crossing `c`. -/
def state (t : ι → Bool) : DiskCob3 (circlePoints k) :=
  place hP fun c => DiskCob3.crossing true (t c)

/-- The cobordism between two smoothings of a picture of crossings, with a saddle at every crossing
at which they differ. -/
def stateCob (t t' : ι → Bool) : state hP t ⟶ state hP t' :=
  placeMap hP fun c => DiskCob3.crossingCob true (t c) (t' c)

end ArcPicture

end BarNatan
