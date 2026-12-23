/-
The pictures of a negative curl on a circle: the split-off circle cancels the marked resolution.
-/
import Canon.Lemmas.ClarkMorrisonWalker.FiniteGluing

/-!
# The pictures of a curl on a circle

The resolutions of a negative curl on a circle are two circles and one circle with two marks, and
the differential is the saddle between them.  By neck cutting and the seam relations the saddle
has a left inverse whose complement is the disc beside the strand, so the two circles split into
the strand and the marked circle.

## Main results

* `ClarkMorrisonWalker.CurlPictures.exists_retraction`: the splitting.
-/

noncomputable section

namespace ClarkMorrisonWalker.CurlPictures

open CategoryTheory Sum LocalPicture DisorientedSurface SplitSlide

set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false


/-- One circle: the strand. -/
abbrev one : DisorientedSmoothing := DisorientedSmoothing.ofCircles Unit

/-- Two circles: the strand `true` and the circle of the curl `false`. -/
abbrev two : DisorientedSmoothing := DisorientedSmoothing.ofCircles Bool

/-- A circle with one source and one sink. -/
@[reducible] def marked : DisorientedSmoothing where
  Circle := PEmpty
  Source := Unit
  Sink := Unit
  interval := Equiv.refl (Unit × Bool)

variable {C : Type} [Finite C] {A B : DisorientedSmoothing}

local instance [Fintype C] : Fintype (DisorientedSmoothing.ofCircles C).Circle :=
  inferInstanceAs (Fintype C)
local instance [DecidableEq C] : DecidableEq (DisorientedSmoothing.ofCircles C).Circle :=
  inferInstanceAs (DecidableEq C)
local instance : Fintype (DisorientedSmoothing.ofCircles C).Source := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (DecidableEq PEmpty)
local instance : Fintype (DisorientedSmoothing.ofCircles C).Sink := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq (DisorientedSmoothing.ofCircles C).Sink :=
  inferInstanceAs (DecidableEq PEmpty)
local instance : Fintype DisorientedSmoothing.empty.Circle := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq DisorientedSmoothing.empty.Circle :=
  inferInstanceAs (DecidableEq PEmpty)
local instance : Fintype DisorientedSmoothing.empty.Source := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq DisorientedSmoothing.empty.Source :=
  inferInstanceAs (DecidableEq PEmpty)
local instance : Fintype DisorientedSmoothing.empty.Sink := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq DisorientedSmoothing.empty.Sink :=
  inferInstanceAs (DecidableEq PEmpty)
local instance [Fintype A.Circle] [Fintype B.Circle] : Fintype (A.disjointUnion B).Circle :=
  inferInstanceAs (Fintype (A.Circle ⊕ B.Circle))
local instance [DecidableEq A.Circle] [DecidableEq B.Circle] :
    DecidableEq (A.disjointUnion B).Circle :=
  inferInstanceAs (DecidableEq (A.Circle ⊕ B.Circle))
local instance [Fintype A.Source] [Fintype B.Source] : Fintype (A.disjointUnion B).Source :=
  inferInstanceAs (Fintype (A.Source ⊕ B.Source))
local instance [DecidableEq A.Source] [DecidableEq B.Source] :
    DecidableEq (A.disjointUnion B).Source :=
  inferInstanceAs (DecidableEq (A.Source ⊕ B.Source))
local instance [Fintype A.Sink] [Fintype B.Sink] : Fintype (A.disjointUnion B).Sink :=
  inferInstanceAs (Fintype (A.Sink ⊕ B.Sink))
local instance [DecidableEq A.Sink] [DecidableEq B.Sink] :
    DecidableEq (A.disjointUnion B).Sink :=
  inferInstanceAs (DecidableEq (A.Sink ⊕ B.Sink))


local instance {C' : Type} [Finite C'] :
    IsEmpty (EndMark (DisorientedSmoothing.ofCircles C) (DisorientedSmoothing.ofCircles C')) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- No seams between circles without marks. -/
def noSeam {C' : Type} [Finite C']
    (m : EndMark (DisorientedSmoothing.ofCircles C) (DisorientedSmoothing.ofCircles C')) :
    PEmpty.{1} := isEmptyElim m

/-- No seams between circles without marks. -/
def noSeam' {C' C'' : Type} [Finite C'] [Finite C'']
    (m : EndMark (DisorientedSmoothing.ofCircles C)
      ((DisorientedSmoothing.ofCircles C').disjointUnion (DisorientedSmoothing.ofCircles C''))) :
    PEmpty.{1} :=
  m.elim (Sum.elim PEmpty.elim PEmpty.elim)
    (Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) (Sum.elim PEmpty.elim PEmpty.elim))

/-- The circle split off the strand by a disc: `true` the annulus, `false` the disc. -/
@[reducible] def cup : DisorientedSurface one two :=
  ofTable (Z := PEmpty) (K := Bool) noSeam
    (fun | inl _ => true | inr (inl b) => b | inr (inr z) => z.1.elim)
    (fun b => if b then 0 else 1)
    (fun | inl _ => none | inr (inl b) => some b | inr (inr z) => z.1.elim)
    (fun | none => inl () | some b => inr (inl b)) (by unfold IsTable; decide +kernel)

/-- The disc taken off the strand. -/
@[reducible] def cap : DisorientedSurface two one :=
  ofTable (Z := PEmpty) (K := Bool) noSeam
    (fun | inl b => b | inr (inl _) => true | inr (inr z) => z.1.elim)
    (fun b => if b then 0 else 1)
    (fun | inl b => some b | inr (inl _) => none | inr (inr z) => z.1.elim)
    (fun | none => inr (inl ()) | some b => inl b) (by unfold IsTable; decide +kernel)

/-- The surface into a marked circle with one seam: `true` its side of the fringe, with the strand. -/
@[reducible] def toMarked : DisorientedSurface one marked :=
  ofTable (Z := Unit) (K := Bool) (fun _ => ())
    (fun | inl _ => true | inr (inl c) => c.elim | inr (inr z) => z.2)
    (fun b => if b then 0 else 1)
    (fun | inl _ => none | inr (inl c) => c.elim | inr (inr z) => some z.2)
    (fun | none => inl () | some b => inr (inr ((), b))) (by unfold IsTable; decide +kernel)

/-- The surface out of a marked circle with one seam. -/
@[reducible] def ofMarked : DisorientedSurface marked one :=
  ofTable (Z := Unit) (K := Bool) (fun _ => ())
    (fun | inl c => c.elim | inr (inl _) => true | inr (inr z) => z.2)
    (fun b => if b then 0 else 1)
    (fun | inl c => c.elim | inr (inl _) => none | inr (inr z) => some z.2)
    (fun | none => inr (inl ()) | some b => inr (inr ((), b))) (by unfold IsTable; decide +kernel)

/-- The saddle that splits a marked circle into two circles. -/
@[reducible] def splitting : DisorientedSurface marked two :=
  ofTable (Z := Unit) (K := Bool) (fun _ => ())
    (fun | inl c => c.elim | inr (inl b) => b | inr (inr z) => z.2)
    (fun _ => 0)
    (fun | inl c => c.elim | inr (inl b) => (b, true) | inr (inr z) => (z.2, false))
    (fun x => if x.2 then inr (inl x.1) else inr (inr ((), x.1))) (by unfold IsTable; decide +kernel)

/-- Two seams, one at each end: `none` the side of the fringe. -/
@[reducible] def twoBends : DisorientedSurface marked marked :=
  ofTable (Z := Bool) (K := Option Bool) (fun m => m.isRight)
    (fun | inl c => c.elim | inr (inl c) => c.elim | inr (inr (z, b)) => if b then none else some z)
    (fun r => if r = none then 0 else 1)
    (fun | inl c => c.elim | inr (inl c) => c.elim | inr (inr x) => x)
    (fun x => inr (inr x)) (by unfold IsTable; decide +kernel)

/-- The outside of a disc that crosses both seams of a product. -/
@[reducible] def besideFour : DisorientedSurface marked (marked.disjointUnion fourMarks) :=
  ofTable (Z := Bool × Bool) (K := Option Bool)
    (fun
      | inl (inl _) => (true, true)
      | inl (inr _) => (false, false)
      | inr (inl (inl _)) => (true, false)
      | inr (inl (inr z)) => (z, true)
      | inr (inr (inl _)) => (false, true)
      | inr (inr (inr z)) => (z, false))
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim PEmpty.elim PEmpty.elim
      | inr (inr ((z, p), b)) => if b then none else some (z != p))
    (fun _ => 1)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim PEmpty.elim PEmpty.elim
      | inr (inr ((z, p), b)) => if b then none else some (z != p))
    (fun | none => inr (inr ((true, true), true)) | some q => inr (inr ((true, !q), false)))
    (by unfold IsTable; decide +kernel)

/-- A product with a hole. -/
@[reducible] def besideDisc : DisorientedSurface one (one.disjointUnion one) :=
  ofTable (Z := PEmpty) (K := Unit) noSeam'
    (fun _ => ()) (fun _ => -1)
    (fun
      | inl _ => none
      | inr (inl (inl _)) => some true
      | inr (inl (inr _)) => some false
      | inr (inr z) => z.1.elim)
    (fun
      | none => inl ()
      | some true => inr (inl (inl ()))
      | some false => inr (inl (inr ())))
    (by unfold IsTable; decide +kernel)

/-- The product with a small closed seam, `false` the small disc. -/
@[reducible] def seamCircle : DisorientedSurface one one :=
  ofTable (Z := Unit) (K := Bool) (fun m => isEmptyElim m)
    (fun | inl _ => true | inr (inl _) => true | inr (inr z) => z.2)
    (fun b => if b then -1 else 1)
    (fun | inl _ => (0 : Fin 4) | inr (inl _) => 1 | inr (inr z) => if z.2 then 2 else 3)
    ![inl (), inr (inl ()), inr (inr ((), true)), inr (inr ((), false))]
    (by unfold IsTable; decide +kernel)

/-- The product beside a sphere, `false` the sphere. -/
@[reducible] def sphereBeside : DisorientedSurface one one :=
  ofTable (Z := PEmpty) (K := Bool) noSeam (fun _ => true) (fun b => if b then 0 else 2)
    (fun | inl _ => true | inr (inl _) => false | inr (inr z) => z.1.elim)
    (fun b => if b then inl () else inr (inl ())) (by unfold IsTable; decide +kernel)

/-- The annulus on the strand. -/
@[reducible] def annulus : DisorientedSurface one one :=
  ofTable (Z := PEmpty) (K := Unit) noSeam (fun _ => ()) (fun _ => 0)
    (fun | inl _ => true | inr (inl _) => false | inr (inr z) => z.1.elim)
    (fun b => if b then inl () else inr (inl ())) (by unfold IsTable; decide +kernel)

/-- A disc beside a product, its middle circle free. -/
@[reducible] def discBeside : DisorientedSurface one (one.disjointUnion one) :=
  ofTable (Z := PEmpty) (K := Bool) noSeam'
    (fun | inl _ => true | inr (inl c) => c.isLeft | inr (inr z) => z.1.elim)
    (fun b => if b then 0 else 1)
    (fun
      | inl _ => none
      | inr (inl c) => some c.isLeft
      | inr (inr z) => z.1.elim)
    (fun
      | none => inl ()
      | some b => if b then inr (inl (inl ())) else inr (inl (inr ())))
    (by unfold IsTable; decide +kernel)

/-- The product with room for a sphere beside it. -/
@[reducible] def productBeside : DisorientedSurface one (one.disjointUnion DisorientedSmoothing.empty) :=
  ofTable (Z := PEmpty) (K := Unit)
    (fun m => m.elim (Sum.elim PEmpty.elim PEmpty.elim)
      (Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) (Sum.elim PEmpty.elim PEmpty.elim)))
    (fun _ => ()) (fun _ => 0)
    (fun
      | inl _ => true
      | inr (inl _) => false
      | inr (inr z) => z.1.elim)
    (fun b => if b then inl () else inr (inl (inl ()))) (by unfold IsTable; decide +kernel)

/-- The product of two circles with the tube of the curl cut: `none` the annulus on the strand. -/
@[reducible] def capCup : DisorientedSurface two two :=
  ofTable (Z := PEmpty) (K := Option Bool) noSeam
    (fun
      | inl (b : Bool) => if b then none else some true
      | inr (inl (b : Bool)) => if b then none else some false
      | inr (inr z) => z.1.elim)
    (fun r => if r = none then 0 else 1)
    (fun | inl (b : Bool) => (b, true) | inr (inl (b : Bool)) => (b, false) | inr (inr z) => z.1.elim)
    (fun x => if x.2 then inl x.1 else inr (inl x.1)) (by unfold IsTable; decide +kernel)

/-- The outside of a neck in the product of two circles. -/
@[reducible] def besideNeck : DisorientedSurface two (two.disjointUnion two) :=
  ofTable (Z := PEmpty) (K := Option Bool) noSeam'
    (fun
      | inl (b : Bool) => if b then none else some true
      | inr (inl (inl (b : Bool))) => if b then none else some false
      | inr (inl (inr k)) => some k
      | inr (inr z) => z.1.elim)
    (fun _ => 0)
    (fun
      | inl (b : Bool) => inl b
      | inr (inl c) => inr c
      | inr (inr z) => z.1.elim)
    (Sum.elim inl fun c => inr (inl c)) (by unfold IsTable; decide +kernel)

/-- The saddle with the neck of its circle cut: `some true` the disc on that circle. -/
@[reducible] def bendCup : DisorientedSurface marked two :=
  ofTable (Z := Unit) (K := Option Bool) (fun _ => ())
    (fun
      | inl c => c.elim
      | inr (inl (b : Bool)) => if b then none else some true
      | inr (inr z) => if z.2 then none else some false)
    (fun r => if r = none then 0 else 1)
    (fun | inl c => c.elim | inr (inl (b : Bool)) => (b, true) | inr (inr z) => (z.2, false))
    (fun x => if x.2 then inr (inl x.1) else inr (inr ((), x.1))) (by unfold IsTable; decide +kernel)

/-- The outside of a neck in the saddle. -/
@[reducible] def besideSaddleNeck : DisorientedSurface marked (two.disjointUnion two) :=
  ofTable (Z := Unit) (K := Option Bool) (fun _ => ())
    (fun
      | inl c => c.elim
      | inr (inl (inl (b : Bool))) => if b then none else some true
      | inr (inl (inr k)) => some k
      | inr (inr z) => if z.2 then none else some false)
    (fun _ => 0)
    (fun | inl c => c.elim | inr (inl c) => inl c | inr (inr z) => inr z.2)
    (Sum.elim (fun c => inr (inl c)) fun b => inr (inr ((), b))) (by unfold IsTable; decide +kernel)

variable {T M : DisorientedSmoothing} {P : DisorientedSurface M DisorientedSmoothing.empty}

local instance [Fintype T.Circle] [Fintype T.Source] [Fintype P.Region] :
    Fintype (P.insertPicture T).Region :=
  inferInstanceAs (Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region))
local instance [DecidableEq T.Circle] [DecidableEq T.Source] [DecidableEq P.Region] :
    DecidableEq (P.insertPicture T).Region :=
  inferInstanceAs (DecidableEq ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region))
local instance [Fintype T.Source] [Fintype T.Sink] [Fintype P.Seam] :
    Fintype (P.insertPicture T).Seam :=
  inferInstanceAs (Fintype ((T.Source ⊕ T.Sink) ⊕ P.Seam))
local instance [DecidableEq T.Source] [DecidableEq T.Sink] [DecidableEq P.Seam] :
    DecidableEq (P.insertPicture T).Seam :=
  inferInstanceAs (DecidableEq ((T.Source ⊕ T.Sink) ⊕ P.Seam))
local instance [Fintype T.Circle] [Fintype T.Source] :
    Fintype (DisorientedSurface.product T).Region :=
  inferInstanceAs (Fintype (T.Circle ⊕ T.Source × Bool))
local instance [DecidableEq T.Circle] [DecidableEq T.Source] :
    DecidableEq (DisorientedSurface.product T).Region :=
  inferInstanceAs (DecidableEq (T.Circle ⊕ T.Source × Bool))
local instance [Fintype T.Source] [Fintype T.Sink] : Fintype (DisorientedSurface.product T).Seam :=
  inferInstanceAs (Fintype (T.Source ⊕ T.Sink))
local instance [DecidableEq T.Source] [DecidableEq T.Sink] :
    DecidableEq (DisorientedSurface.product T).Seam :=
  inferInstanceAs (DecidableEq (T.Source ⊕ T.Sink))

variable {Y : DisorientedSurface T M} {d : Y.Region → ℕ}

local instance [Fintype Y.Region] : Fintype (Y.withDots d).Region :=
  inferInstanceAs (Fintype Y.Region)
local instance [DecidableEq Y.Region] : DecidableEq (Y.withDots d).Region :=
  inferInstanceAs (DecidableEq Y.Region)
local instance [Fintype Y.Seam] : Fintype (Y.withDots d).Seam := inferInstanceAs (Fintype Y.Seam)
local instance [DecidableEq Y.Seam] : DecidableEq (Y.withDots d).Seam :=
  inferInstanceAs (DecidableEq Y.Seam)

variable {b : Bool}

local instance : Fintype (seamDisc b).Region := inferInstanceAs (Fintype Bool)
local instance : DecidableEq (seamDisc b).Region := inferInstanceAs (DecidableEq Bool)
local instance : Fintype (seamDisc b).Seam := inferInstanceAs (Fintype Unit)
local instance : DecidableEq (seamDisc b).Seam := inferInstanceAs (DecidableEq Unit)
local instance : Fintype facingSeams.Region := inferInstanceAs (Fintype (Option Bool))
local instance : DecidableEq facingSeams.Region := inferInstanceAs (DecidableEq (Option Bool))
local instance : Fintype facingSeams.Seam := inferInstanceAs (Fintype Bool)
local instance : DecidableEq facingSeams.Seam := inferInstanceAs (DecidableEq Bool)
local instance : Fintype turnedSeams.Region := inferInstanceAs (Fintype (Option Bool))
local instance : DecidableEq turnedSeams.Region := inferInstanceAs (DecidableEq (Option Bool))
local instance : Fintype turnedSeams.Seam := inferInstanceAs (Fintype Bool)
local instance : DecidableEq turnedSeams.Seam := inferInstanceAs (DecidableEq Bool)
local instance : Fintype tube.Region := inferInstanceAs (Fintype Unit)
local instance : DecidableEq tube.Region := inferInstanceAs (DecidableEq Unit)
local instance : Fintype tube.Seam := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq tube.Seam := inferInstanceAs (DecidableEq PEmpty)
local instance : Fintype sphere.Region := inferInstanceAs (Fintype Unit)
local instance : DecidableEq sphere.Region := inferInstanceAs (DecidableEq Unit)
local instance : Fintype sphere.Seam := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq sphere.Seam := inferInstanceAs (DecidableEq PEmpty)
local instance [Fintype C] : Fintype (discs C).Region := inferInstanceAs (Fintype C)
local instance [DecidableEq C] : DecidableEq (discs C).Region := inferInstanceAs (DecidableEq C)
local instance : Fintype (discs C).Seam := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq (discs C).Seam := inferInstanceAs (DecidableEq PEmpty)
local instance : Fintype disc.Region := inferInstanceAs (Fintype Unit)
local instance : DecidableEq disc.Region := inferInstanceAs (DecidableEq Unit)
local instance : Fintype disc.Seam := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq disc.Seam := inferInstanceAs (DecidableEq PEmpty)
local instance : Fintype discPair.Region := inferInstanceAs (Fintype Bool)
local instance : DecidableEq discPair.Region := inferInstanceAs (DecidableEq Bool)
local instance : Fintype discPair.Seam := inferInstanceAs (Fintype PEmpty)
local instance : DecidableEq discPair.Seam := inferInstanceAs (DecidableEq PEmpty)

/-- A seam out of a marked circle and one into it are two bends. -/
theorem ofMarked_toMarked :
    (ofMarked.comp toMarked).IsHomeomorphic
      (twoBends) := by
  refine comp_isHomeomorphic_of_check (φ := fun z => z.isRight)
    (φ' := fun z : Bool => if z then inr () else inl ())
    (ψ := Sum.elim (fun b : Bool => if b then none else some false) fun b : Bool => if b then none else some true)
    (ψ' := fun | none => inl true | some z => if z then inr false else inl false) ?_
  unfold IsGluing
  decide +kernel

/-- Facing seams in the hole are two bends. -/
theorem besideFour_facing :
    (besideFour.comp (facingSeams.insertPicture marked)).IsHomeomorphic
      (twoBends) := by
  refine comp_isHomeomorphic_of_check (φ := fun | inl x => x.1 != x.2 | inr (inl _) => true | inr (inr s) => !s)
    (φ' := fun z : Bool => if z then inr (inr false) else inr (inr true))
    (ψ := fun
      | inl r => r
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr x)) => if x.2 then none else some true
      | inr (inr r) => Option.map (fun s => !s) r)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- Turned seams in the hole are the product. -/
theorem besideFour_turned :
    (besideFour.comp (turnedSeams.insertPicture marked)).IsHomeomorphic
      (DisorientedSurface.product marked) := by
  refine comp_isHomeomorphic_of_check (φ := fun
      | inl x => if x.1 then inl () else inr ()
      | inr (inl m) => m
      | inr (inr (z : Bool)) => if z then inl () else inr ())
    (φ' := fun m => inr (inr m.isLeft))
    (ψ := fun
      | inl r => inr ((), r.isNone)
      | inr (inl r) => r
      | inr (inr r) => inr ((), r.isSome))
    (ψ' := fun | inl c => c.elim | inr x => if x.2 then inl none else inr (inr none)) ?_
  unfold IsGluing
  decide +kernel

/-- A seam into a marked circle and out of it is a small closed seam on the product. -/
theorem toMarked_ofMarked :
    (toMarked.comp ofMarked).IsHomeomorphic
      (seamCircle) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inl ())
    (ψ := Sum.elim id id)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- The same with a dot beside the small seam. -/
theorem toMarked_ofMarked_dot :
    (toMarked.comp (ofMarked.withDots (fun b : Bool => if b then 0 else 1))).IsHomeomorphic
      (seamCircle.withDots (fun b : Bool => if b then 0 else 1)) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inl ())
    (ψ := Sum.elim id id)
    (ψ' := inr) ?_
  unfold IsGluing
  decide +kernel

/-- A small closed seam in the hole of a product. -/
theorem besideDisc_seamDisc :
    (besideDisc.comp ((seamDisc false).insertPicture one)).IsHomeomorphic
      (seamCircle) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inr (inr ()))
    (ψ := fun
      | inl _ => true
      | inr (inl _) => true
      | inr (inr (r : Bool)) => !r)
    (ψ' := fun b : Bool => if b then inl () else inr (inr true)) ?_
  unfold IsGluing
  decide +kernel

/-- The same with a dot in the small disc. -/
theorem besideDisc_seamDisc_inside :
    (besideDisc.comp (((seamDisc false).withDots (fun b : Bool => if b then 1 else 0)).insertPicture one)).IsHomeomorphic
      (seamCircle.withDots (fun b : Bool => if b then 0 else 1)) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inr (inr ()))
    (ψ := fun
      | inl _ => true
      | inr (inl _) => true
      | inr (inr (r : Bool)) => !r)
    (ψ' := fun b : Bool => if b then inl () else inr (inr true)) ?_
  unfold IsGluing
  decide +kernel

/-- The same with a dot beside the small disc. -/
theorem besideDisc_seamDisc_beside :
    (besideDisc.comp (((seamDisc false).withDots (fun b : Bool => if b then 0 else 1)).insertPicture one)).IsHomeomorphic
      (seamCircle.withDots (fun b : Bool => if b then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inr (inr ()))
    (ψ := fun
      | inl _ => true
      | inr (inl _) => true
      | inr (inr (r : Bool)) => !r)
    (ψ' := fun b : Bool => if b then inl () else inr (inr true)) ?_
  unfold IsGluing
  decide +kernel

/-- The same with a dot on the product. -/
theorem besideDisc_dot_seamDisc :
    ((besideDisc.withDots (fun _ => 1)).comp ((seamDisc false).insertPicture one)).IsHomeomorphic
      (seamCircle.withDots (fun b : Bool => if b then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inr (inr ()))
    (ψ := fun
      | inl _ => true
      | inr (inl _) => true
      | inr (inr (r : Bool)) => !r)
    (ψ' := fun b : Bool => if b then inl () else inr (inr true)) ?_
  unfold IsGluing
  decide +kernel

/-- A disc fills the hole of a product. -/
theorem besideDisc_disc :
    (besideDisc.comp (disc.insertPicture one)).IsHomeomorphic
      (DisorientedSurface.product one) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim (Sum.elim id PEmpty.elim))
    (φ' := fun z => Sum.elim PEmpty.elim PEmpty.elim z)
    (ψ := fun _ => inl ())
    (ψ' := fun _ => inl ()) ?_
  unfold IsGluing
  decide +kernel

/-- The same with a dot. -/
theorem besideDisc_dot_disc :
    ((besideDisc.withDots (fun _ => 1)).comp (disc.insertPicture one)).IsHomeomorphic
      (annulus.withDots (fun _ => 1)) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim (Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) PEmpty.elim))
    (φ' := PEmpty.elim)
    (ψ := fun _ => ())
    (ψ' := fun _ => inl ()) ?_
  unfold IsGluing
  decide +kernel

/-- A disc and a disc glued are a sphere. -/
theorem cup_cap :
    (cup.comp cap).IsHomeomorphic
      (sphereBeside) := by
  refine comp_isHomeomorphic_of_check (φ := fun z => Sum.elim PEmpty.elim PEmpty.elim z)
    (φ' := PEmpty.elim)
    (ψ := Sum.elim id id)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- The same with a dot below. -/
theorem cup_dot_cap :
    ((cup.withDots (fun b : Bool => if b then 0 else 1)).comp cap).IsHomeomorphic
      (sphereBeside.withDots (fun b : Bool => if b then 0 else 1)) := by
  refine comp_isHomeomorphic_of_check (φ := fun z => Sum.elim PEmpty.elim PEmpty.elim z)
    (φ' := PEmpty.elim)
    (ψ := Sum.elim id id)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- The same with a dot above. -/
theorem cup_cap_dot :
    (cup.comp (cap.withDots (fun b : Bool => if b then 0 else 1))).IsHomeomorphic
      (sphereBeside.withDots (fun b : Bool => if b then 0 else 1)) := by
  refine comp_isHomeomorphic_of_check (φ := fun z => Sum.elim PEmpty.elim PEmpty.elim z)
    (φ' := PEmpty.elim)
    (ψ := Sum.elim id id)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- The same with both dots. -/
theorem cup_dot_cap_dot :
    ((cup.withDots (fun b : Bool => if b then 0 else 1)).comp (cap.withDots (fun b : Bool => if b then 0 else 1))).IsHomeomorphic
      (sphereBeside.withDots (fun b : Bool => if b then 0 else 2)) := by
  refine comp_isHomeomorphic_of_check (φ := fun z => Sum.elim PEmpty.elim PEmpty.elim z)
    (φ' := PEmpty.elim)
    (ψ := Sum.elim id id)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- A sphere in the room beside a product. -/
theorem productBeside_sphere :
    (productBeside.comp (sphere.insertPicture one)).IsHomeomorphic
      (sphereBeside) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim (Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) PEmpty.elim))
    (φ' := PEmpty.elim)
    (ψ := fun
      | inl _ => true
      | inr (inl _) => true
      | inr (inr _) => false)
    (ψ' := fun b : Bool => if b then inl () else inr (inr ())) ?_
  unfold IsGluing
  decide +kernel

/-- A dotted sphere there. -/
theorem productBeside_dotted_sphere :
    (productBeside.comp ((sphere.withDots (fun _ => 1)).insertPicture one)).IsHomeomorphic
      (sphereBeside.withDots (fun b : Bool => if b then 0 else 1)) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim (Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) PEmpty.elim))
    (φ' := PEmpty.elim)
    (ψ := fun
      | inl _ => true
      | inr (inl _) => true
      | inr (inr _) => false)
    (ψ' := fun b : Bool => if b then inl () else inr (inr ())) ?_
  unfold IsGluing
  decide +kernel

/-- Nothing there. -/
theorem productBeside_empty :
    (productBeside.comp ((DisorientedSurface.product DisorientedSmoothing.empty).insertPicture one)).IsHomeomorphic
      (DisorientedSurface.product one) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim (Sum.elim id fun m => m.elim PEmpty.elim PEmpty.elim))
    (φ' := fun z => Sum.elim PEmpty.elim PEmpty.elim z)
    (ψ := fun
      | inl _ => inl ()
      | inr (inl r) => r
      | inr (inr r) => r.elim PEmpty.elim fun x => x.1.elim)
    (ψ' := fun _ => inl ()) ?_
  unfold IsGluing
  decide +kernel

/-- Two dots on the disc beside a product. -/
theorem discBeside_twoDots :
    (discBeside.comp ((disc.withDots fun _ => 2).insertPicture one)).IsHomeomorphic
      (sphereBeside.withDots (fun b : Bool => if b then 0 else 2)) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim (Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) PEmpty.elim))
    (φ' := PEmpty.elim)
    (ψ := fun
      | inl b => b
      | inr (inl _) => true
      | inr (inr _) => false)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- A tube in the neck gives the product of two circles. -/
theorem besideNeck_tube :
    (besideNeck.comp (tube.insertPicture two)).IsHomeomorphic
      (DisorientedSurface.product two) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim (Sum.elim id PEmpty.elim))
    (φ' := fun z => Sum.elim PEmpty.elim PEmpty.elim z)
    (ψ := fun
      | inl r => inl r.isNone
      | inr (inl r) => r
      | inr (inr _) => inl false)
    (ψ' := fun | inl (b : Bool) => if b then inl none else inr (inr ()) | inr x => x.1.elim) ?_
  unfold IsGluing
  decide +kernel

/-- Two discs in the neck, a dot below. -/
theorem besideNeck_below :
    (besideNeck.comp ((discPair.withDots (fun b : Bool => if b then 1 else 0)).insertPicture two)).IsHomeomorphic
      (capCup.withDots (fun r : Option Bool => if r = some true then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim (Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) PEmpty.elim))
    (φ' := PEmpty.elim)
    (ψ := fun
      | inl r => r
      | inr (inl (inl (b : Bool))) => if b then none else some false
      | inr (inl (inr x)) => x.1.elim
      | inr (inr k) => some k)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- Two discs in the neck, a dot above. -/
theorem besideNeck_above :
    (besideNeck.comp ((discPair.withDots (fun b : Bool => if b then 0 else 1)).insertPicture two)).IsHomeomorphic
      (capCup.withDots (fun r : Option Bool => if r = some false then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim (Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) PEmpty.elim))
    (φ' := PEmpty.elim)
    (ψ := fun
      | inl r => r
      | inr (inl (inl (b : Bool))) => if b then none else some false
      | inr (inl (inr x)) => x.1.elim
      | inr (inr k) => some k)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- The circle of the curl capped off with a dot and born again. -/
theorem cap_dot_cup :
    ((cap.withDots (fun b : Bool => if b then 0 else 1)).comp cup).IsHomeomorphic
      (capCup.withDots (fun r : Option Bool => if r = some true then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := fun z => Sum.elim PEmpty.elim PEmpty.elim z)
    (φ' := PEmpty.elim)
    (ψ := Sum.elim (fun b : Bool => if b then none else some true) fun b : Bool => if b then none else some false)
    (ψ' := fun | none => inl true | some b => if b then inl false else inr false) ?_
  unfold IsGluing
  decide +kernel

/-- The circle of the curl capped off and born again with a dot. -/
theorem cap_cup_dot :
    (cap.comp (cup.withDots (fun b : Bool => if b then 0 else 1))).IsHomeomorphic
      (capCup.withDots (fun r : Option Bool => if r = some false then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := fun z => Sum.elim PEmpty.elim PEmpty.elim z)
    (φ' := PEmpty.elim)
    (ψ := Sum.elim (fun b : Bool => if b then none else some true) fun b : Bool => if b then none else some false)
    (ψ' := fun | none => inl true | some b => if b then inl false else inr false) ?_
  unfold IsGluing
  decide +kernel

/-- A tube in the neck gives the saddle. -/
theorem besideSaddleNeck_tube :
    (besideSaddleNeck.comp (tube.insertPicture two)).IsHomeomorphic
      (splitting) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inl ())
    (ψ := fun
      | inl r => r.isNone
      | inr (inl (inl b)) => b
      | inr (inl (inr x)) => x.1.elim
      | inr (inr _) => false)
    (ψ' := fun b : Bool => if b then inl none else inr (inr ())) ?_
  unfold IsGluing
  decide +kernel

/-- Two discs in the neck of the saddle, a dot on the circle. -/
theorem besideSaddleNeck_circle :
    (besideSaddleNeck.comp ((discPair.withDots (fun b : Bool => if b then 1 else 0)).insertPicture two)).IsHomeomorphic
      (bendCup.withDots (fun r : Option Bool => if r = some true then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inl ())
    (ψ := fun
      | inl r => r
      | inr (inl (inl (b : Bool))) => if b then none else some true
      | inr (inl (inr x)) => x.1.elim
      | inr (inr k) => some k)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- Two discs in the neck of the saddle, a dot at the seam. -/
theorem besideSaddleNeck_seam :
    (besideSaddleNeck.comp ((discPair.withDots (fun b : Bool => if b then 0 else 1)).insertPicture two)).IsHomeomorphic
      (bendCup.withDots (fun r : Option Bool => if r = some false then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inl ())
    (ψ := fun
      | inl r => r
      | inr (inl (inl (b : Bool))) => if b then none else some true
      | inr (inl (inr x)) => x.1.elim
      | inr (inr k) => some k)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- A seam out of a marked circle, then a dotted disc beside it. -/
theorem ofMarked_cup_dot :
    (ofMarked.comp (cup.withDots (fun b : Bool => if b then 0 else 1))).IsHomeomorphic
      (bendCup.withDots (fun r : Option Bool => if r = some true then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inl ())
    (ψ := Sum.elim (fun b : Bool => if b then none else some false) fun b : Bool => if b then none else some true)
    (ψ' := fun | none => inl true | some b => if b then inr false else inl false) ?_
  unfold IsGluing
  decide +kernel

/-- A dotted seam out of a marked circle, then a disc beside it. -/
theorem ofMarked_dot_cup :
    ((ofMarked.withDots (fun b : Bool => if b then 0 else 1)).comp cup).IsHomeomorphic
      (bendCup.withDots (fun r : Option Bool => if r = some false then 1 else 0)) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inl ())
    (ψ := Sum.elim (fun b : Bool => if b then none else some false) fun b : Bool => if b then none else some true)
    (ψ' := fun | none => inl true | some b => if b then inr false else inl false) ?_
  unfold IsGluing
  decide +kernel

section algebra

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Making an open seam of two bends costs `ω⁻¹`. -/
theorem ofMarked_comp_toMarked :
    (DisCob.ofSurface ofMarked : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of one) ≫
        DisCob.ofSurface toMarked =
      ((ω⁻¹ : Rˣ) : R) • 𝟙 _ := by
  rw [ofSurface_comp ofMarked_toMarked, ← ofSurface_comp besideFour_facing,
    ofSurface_insertPicture_eq (Q := turnedSeams) (a := ((ω⁻¹ : Rˣ) : R))
      (by simp [localRelations]), Linear.comp_smul, ofSurface_comp besideFour_turned,
    DisCob.ofSurface_product]

/-- A small closed seam beside a dot on the strand is a dot, at the cost of `ω`. -/
theorem toMarked_comp_ofMarked_dot :
    (DisCob.ofSurface toMarked : (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked) ≫
        DisCob.ofSurface (ofMarked.withDots fun b : Bool => if b then 0 else 1) =
      (ω : R) • DisCob.ofSurface (annulus.withDots fun _ => 1) := by
  have hω : (ω : R) ^ 2 * ((ω⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, ω.mul_inv, one_pow]
  have h₁ := congrArg (fun z => (DisCob.ofSurface besideDisc :
      (DisCob.of one : DisCob R ω) ⟶ DisCob.of (one.disjointUnion one)) ≫ z)
    (ofSurface_insertPicture_eq (ω := ω)
      (P := (seamDisc false).withDots fun r : Bool => if r then 0 else 1)
      (Q := (seamDisc false).withDots fun r : Bool => if r then 1 else 0)
      (a := ((ω⁻¹ : Rˣ) : R) ^ 2) (by simp [localRelations]) one)
  simp only [Linear.comp_smul] at h₁
  rw [ofSurface_comp besideDisc_seamDisc_beside, ofSurface_comp besideDisc_seamDisc_inside] at h₁
  have h₂ := congrArg ((ω : R) ^ 2 • ·) h₁
  simp only [smul_smul, hω, one_smul] at h₂
  rw [ofSurface_comp toMarked_ofMarked_dot, ← h₂, ← ofSurface_comp besideDisc_dot_seamDisc,
    ofSurface_insertPicture_eq (Q := disc) (a := ((ω⁻¹ : Rˣ) : R)) (by simp [localRelations]),
    Linear.comp_smul, ofSurface_comp besideDisc_dot_disc, smul_smul, pow_two, mul_assoc,
    ω.mul_inv, mul_one]

/-- A dot on the far side of a seam out of a marked circle is `ω ^ 2` times one on the strand. -/
theorem ofMarked_dot :
    (DisCob.ofSurface (ofMarked.withDots fun b : Bool => if b then 0 else 1) :
        (DisCob.of marked : DisCob R ω) ⟶ DisCob.of one) =
      (ω : R) ^ 2 • (DisCob.ofSurface ofMarked ≫ DisCob.ofSurface (annulus.withDots fun _ => 1)) := by
  have h := congrArg (fun z => (ω : R) • z ≫ (DisCob.ofSurface
      (ofMarked.withDots fun b : Bool => if b then 0 else 1) :
        (DisCob.of marked : DisCob R ω) ⟶ DisCob.of one)) (ofMarked_comp_toMarked (R := R) (ω := ω))
  simp only [Category.assoc, toMarked_comp_ofMarked_dot, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, smul_smul, Units.mul_inv, one_smul] at h
  rw [pow_two]
  exact h.symm

/-- A sphere vanishes, a dotted one is nothing, a twice dotted one vanishes. -/
theorem sphereBeside_values :
    (DisCob.ofSurface sphereBeside : (DisCob.of one : DisCob R ω) ⟶ DisCob.of one) = 0 ∧
      (DisCob.ofSurface (sphereBeside.withDots fun b : Bool => if b then 0 else 1) :
        (DisCob.of one : DisCob R ω) ⟶ DisCob.of one) = 𝟙 _ ∧
      (DisCob.ofSurface (sphereBeside.withDots fun b : Bool => if b then 0 else 2) :
        (DisCob.of one : DisCob R ω) ⟶ DisCob.of one) = 0 := by
  have hz : ∀ {M : DisorientedSmoothing} (P : DisorientedSurface M DisorientedSmoothing.empty),
      (⟨M, Finsupp.single P 1⟩ : LocalCombination R) ∈ localRelations R ω →
      (DisCob.ofSurface (P.insertPicture one) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of one) = 0 := by
    intro M P hP
    have h : (DisCob.classFunctor R ω).map
        (glueRelation one (⟨M, Finsupp.single P 1⟩ : LocalCombination R)) = 0 := by
      rw [← Functor.map_zero (DisCob.classFunctor R ω)]
      apply CategoryTheory.Quotient.sound
      show _ - 0 ∈ _
      rw [sub_zero]
      exact Submodule.subset_span ⟨_, hP, one, 𝟙 _, 𝟙 _, by simp⟩
    rwa [show glueRelation one (⟨M, Finsupp.single P 1⟩ : LocalCombination R) =
      Finsupp.single (DisorientedCobordism.mk (P.insertPicture one)) 1 from
        Finsupp.mapDomain_single] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [← ofSurface_comp productBeside_sphere, hz sphere (by simp [localRelations]),
      Limits.comp_zero]
  · rw [← ofSurface_comp productBeside_dotted_sphere,
      ofSurface_insertPicture_eq (Q := DisorientedSurface.product DisorientedSmoothing.empty)
        (a := (1 : R)) (by simp [localRelations]), one_smul, ofSurface_comp productBeside_empty,
      DisCob.ofSurface_product]
  · rw [← ofSurface_comp discBeside_twoDots, hz _ (by simp [localRelations]), Limits.comp_zero]

/-- Neck cutting on the circle of the curl. -/
theorem neck :
    (DisCob.ofSurface (cap.withDots fun b : Bool => if b then 0 else 1) :
        (DisCob.of two : DisCob R ω) ⟶ DisCob.of one) ≫ DisCob.ofSurface cup +
      DisCob.ofSurface cap ≫ DisCob.ofSurface (cup.withDots fun b : Bool => if b then 0 else 1) =
      𝟙 _ := by
  rw [ofSurface_comp cap_dot_cup, ofSurface_comp cap_cup_dot, ← ofSurface_comp besideNeck_below,
    ← ofSurface_comp besideNeck_above, ← Preadditive.comp_add, ← tube_insertPicture_eq,
    ofSurface_comp besideNeck_tube, DisCob.ofSurface_product]

/-- The saddle cut at the neck of the circle of the curl. -/
theorem splitting_eq :
    (DisCob.ofSurface splitting : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of two) =
      DisCob.ofSurface ofMarked ≫
        (DisCob.ofSurface (cup.withDots fun b : Bool => if b then 0 else 1) +
          (ω : R) ^ 2 • (DisCob.ofSurface (annulus.withDots fun _ => 1) ≫ DisCob.ofSurface cup)) := by
  rw [← ofSurface_comp besideSaddleNeck_tube, tube_insertPicture_eq, Preadditive.comp_add,
    ofSurface_comp besideSaddleNeck_circle, ofSurface_comp besideSaddleNeck_seam,
    ← ofSurface_comp ofMarked_cup_dot, ← ofSurface_comp ofMarked_dot_cup, ofMarked_dot,
    Preadditive.comp_add, Linear.comp_smul, Linear.smul_comp, Category.assoc]

/-- **The curl cancels**: for a unit multiple of the saddle the two circles are the strand beside
the marked circle. -/
theorem exists_retraction (σ : Rˣ) :
    let ι : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two := DisCob.ofSurface cup
    let d : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of two := (σ : R) • DisCob.ofSurface splitting
    ∃ (g : DisCob.of two ⟶ DisCob.of one) (h : DisCob.of two ⟶ DisCob.of marked),
      ι ≫ g = 𝟙 _ ∧ d ≫ g = 0 ∧ d ≫ h = 𝟙 _ ∧ g ≫ ι + h ≫ d = 𝟙 _ := by
  intro ι d
  let c : R := (ω : R) ^ 2
  let ι' : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two :=
    DisCob.ofSurface (cup.withDots fun b : Bool => if b then 0 else 1)
  let p : (DisCob.of two : DisCob R ω) ⟶ DisCob.of one := DisCob.ofSurface cap
  let p' : (DisCob.of two : DisCob R ω) ⟶ DisCob.of one :=
    DisCob.ofSurface (cap.withDots fun b : Bool => if b then 0 else 1)
  let X : (DisCob.of one : DisCob R ω) ⟶ DisCob.of one :=
    DisCob.ofSurface (annulus.withDots fun _ => 1)
  let u : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of one := DisCob.ofSurface ofMarked
  let v : (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked := DisCob.ofSurface toMarked
  obtain ⟨h₀, h₁, h₂⟩ := sphereBeside_values (R := R) (ω := ω)
  have e₁ : ι ≫ p = 0 := (ofSurface_comp cup_cap).trans h₀
  have e₂ : ι ≫ p' = 𝟙 _ := (ofSurface_comp cup_cap_dot).trans h₁
  have e₃ : ι' ≫ p = 𝟙 _ := (ofSurface_comp cup_dot_cap).trans h₁
  have e₄ : ι' ≫ p' = 0 := (ofSurface_comp cup_dot_cap_dot).trans h₂
  have hd : d = (σ : R) • (u ≫ (ι' + c • (X ≫ ι))) := congrArg ((σ : R) • ·) splitting_eq
  have hu : u ≫ v = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ := ofMarked_comp_toMarked
  refine ⟨p' - c • (p ≫ X), (((σ⁻¹ * ω : Rˣ) : R)) • (p ≫ v), ?_, ?_, ?_, ?_⟩
  · rw [Preadditive.comp_sub, Linear.comp_smul, e₂, ← Category.assoc, e₁, Limits.zero_comp,
      smul_zero, sub_zero]
  · have key : (ι' + c • (X ≫ ι)) ≫ (p' - c • (p ≫ X)) = 0 := by
      simp only [Preadditive.comp_sub, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
        Category.assoc, reassoc_of% e₁, reassoc_of% e₃, e₂, e₄, Limits.comp_zero, Limits.zero_comp,
        Category.comp_id, smul_zero, add_zero, zero_add, sub_self]
    rw [hd, Linear.smul_comp, Category.assoc, key, Limits.comp_zero, smul_zero]
  · rw [hd, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, Preadditive.add_comp,
      Linear.smul_comp, Category.assoc, reassoc_of% e₁, reassoc_of% e₃, Limits.zero_comp,
      Limits.comp_zero, smul_zero, add_zero, hu, smul_smul]
    simp [mul_comm, mul_left_comm]
  · have hk : ((σ⁻¹ * ω : Rˣ) : R) * (σ : R) * ((ω⁻¹ : Rˣ) : R) = 1 := by simp [mul_comm, mul_left_comm]
    have hv : v ≫ u = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ :=
      (ofSurface_comp toMarked_ofMarked).trans ((ofSurface_comp besideDisc_seamDisc).symm.trans
        (by rw [ofSurface_insertPicture_eq (Q := disc) (a := ((ω⁻¹ : Rˣ) : R))
          (by simp [localRelations]), Linear.comp_smul, ofSurface_comp besideDisc_disc,
          DisCob.ofSurface_product]))
    rw [hd, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc,
      ← Category.assoc v, hv, Linear.smul_comp, Category.id_comp, Linear.comp_smul, smul_smul, hk,
      one_smul, Preadditive.sub_comp, Preadditive.comp_add, Linear.smul_comp, Category.assoc,
      Linear.comp_smul, ← neck]
    simp only [p, p', ι, ι', X]
    abel

end algebra

end ClarkMorrisonWalker.CurlPictures

end
