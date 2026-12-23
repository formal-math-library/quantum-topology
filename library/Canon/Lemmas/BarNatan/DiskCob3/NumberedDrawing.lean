/-
Drawings of tangle diagrams whose closed arcs and regions carry their numbers.
-/
import Canon.Lemmas.BarNatan.DiskCob3.PlacedForget

/-!
# Numbered drawings

The record of a planar arc diagram numbers its closed arcs and its regions.  A numbered drawing of
the record shows these numbers.  So every closed curve of a smoothing of a drawn tangle diagram has
a name.

## Main definitions and results

* `BarNatan.PlanarArcCode.Drawing c`: the numbered drawings of the record `c`.
* `BarNatan.TangleDiagram.NumberedDrawing T`: the numbered drawings of a tangle diagram.
* `BarNatan.TangleDiagram.smoothingIn`, `BarNatan.TangleDiagram.curveIn`: the smoothings of a drawn
  tangle diagram and their closed curves.
* `BarNatan.TangleDiagram.isReading_smoothingIn`: the types of the smoothings.
-/

open CategoryTheory Set

noncomputable section

namespace BarNatan

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- A numbered drawing of the record `c`: a drawing of the planar arc diagram whose closed arcs and
regions are numbered as in the record. -/
structure Drawing (c : PlanarArcCode ι ks k) extends (PlanarArcDiagram.mk c).Drawing where
  /-- The closed arcs. -/
  loop : Fin c.toArcDiagram.loops → Set ℂ
  /-- The regions. -/
  face : Fin c.regions → Set ℂ
  isNumbering : toArcPicture.IsNumbering c loop face

instance (c : PlanarArcCode ι ks k) : Nonempty c.Drawing :=
  let ⟨P, ⟨L, R, h⟩, hP⟩ := ArcPicture.exists_isRecord_isCollared c
  ⟨⟨⟨P, hP, c, rfl, L, R, h⟩, L, R, h⟩⟩

end PlanarArcCode

namespace TangleDiagram

variable {k : ℕ}

/-- A drawing of the tangle diagram `T` whose closed arcs and regions are numbered as in the
record. -/
abbrev NumberedDrawing (T : TangleDiagram k) : Type := T.outside.Drawing

variable (T : TangleDiagram k) (P : T.NumberedDrawing) (s : T.State)

/-- The smoothing of the drawn tangle diagram `T` in the state `s`. -/
abbrev smoothingIn : DiskCob3 (circlePoints k) :=
  TangleDiagram.Drawing.smoothing (T := T) P.toDrawing s

/-- The closed curves of the smoothing of the drawn tangle diagram `T` in the state `s`. -/
def curveIn : (T.smoothing s).Loop → Set ℂ :=
  ArcPicture.placedLoop T.arcs (fun c => (crossingSmoothing (T.oddOver c) (s c)).toArcDiagram)
    P.toArcPicture (fun c => (DiskCob3.crossing (T.oddOver c) (s c)).picture) P.loop
    fun _ => isEmptyElim

/-- The smoothing of a drawn tangle diagram has the type that the record of the diagram gives. -/
theorem isReading_smoothingIn : (T.smoothingIn P s).IsReading (T.smoothing s) (T.curveIn P s) :=
  ArcPicture.isReading_place P.isCollared P.isNumbering.pair
    (fun c => DiskCob3.isReading_crossing (T.oddOver c) (s c)) P.isNumbering.closed_arcs
    T.outside.isRegions.1

variable {T P s}

/-- A closed curve through a dart contains the arc there. -/
theorem arcAt_subset_curveIn {x} {δ} (h : ⟦Sum.inl x⟧ = δ.1) :
    P.arcAt x ⊆ T.curveIn P s (Sum.inr (Sum.inr δ)) :=
  (ArcPicture.seamArc_subset_seamCurve (Sum.inl x)).trans
    (ArcPicture.seamCurve_eq (Quotient.exact (h.trans δ.1.out_eq.symm))).subset

end TangleDiagram

/-- Closed curves of two types of a smoothing are equal if they have a common point. -/
theorem Reading.IsReading.eq_of_mem {k : ℕ} {b : Fin k → ℂ} {S : Set ℂ} {O O' : Smoothing k}
    {c : O.Loop → Set ℂ} {c' : O'.Loop → Set ℂ} (h : IsReading b S O c) (h' : IsReading b S O' c')
    {l : O.Loop} {l' : O'.Loop} {z : ℂ} (hz : z ∈ c l) (hz' : z ∈ c' l') : c l = c' l' :=
  Underlying.eq_of_mem_pieces (h.loop_mem l).1 (h'.loop_mem l').1 hz hz'

end BarNatan
