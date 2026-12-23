/-
The pictures of a bigon of strands of one direction closed up to two circles.
-/
import Canon.Lemmas.ClarkMorrisonWalker.BigonPictures

/-!
# The pictures of a closed bigon of one direction

A bigon of two strands of one direction, each closed up by itself, has at its middle height two
circles and, against the directions, two marked circles; below and above stands one marked circle.
With a seam on either marked circle the two are two circles again, so the saddles to and from them
are those of a curl and the two marked circles cancel with the two outer heights: Lemma A.4 of
Clark, Morrison and Walker for equal directions.

## Main results

* `ClarkMorrisonWalker.BandPictures.exists_homotopy`: the homotopy inverse on the pictures.
-/

noncomputable section

namespace ClarkMorrisonWalker.BandPictures

open CategoryTheory Sum LocalPicture DisorientedSurface SplitSlide CurlPictures CurlMerge
open BigonPictures (smulIso exists_contraction twoCircles markedBeside)

set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

/-- Two circles with two marks each: `true` the source and the sink of the first. -/
@[reducible] def twoMarked : DisorientedSmoothing where
  Circle := PEmpty
  Source := Bool
  Sink := Bool
  interval := Equiv.refl (Bool × Bool)

variable {C : Type} [Finite C] {A B : DisorientedSmoothing}

local instance [Fintype C] : Fintype (DisorientedSmoothing.ofCircles C).Circle :=
  inferInstanceAs (Fintype C)

local instance [DecidableEq C] : DecidableEq (DisorientedSmoothing.ofCircles C).Circle :=
  inferInstanceAs (DecidableEq C)

local instance : Fintype (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (Fintype PEmpty)

local instance : DecidableEq (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (DecidableEq PEmpty)

local instance : Fintype (DisorientedSmoothing.ofCircles C).Sink := inferInstanceAs (Fintype PEmpty)

local instance : DecidableEq (DisorientedSmoothing.ofCircles C).Sink :=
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

local instance {X : DisorientedSurface A B} [Fintype X.Region] [Fintype C] :
    Fintype (X.addCircles C).Region :=
  inferInstanceAs (Fintype (X.Region ⊕ C))

local instance {X : DisorientedSurface A B} [DecidableEq X.Region] [DecidableEq C] :
    DecidableEq (X.addCircles C).Region :=
  inferInstanceAs (DecidableEq (X.Region ⊕ C))

local instance {X : DisorientedSurface A B} [Fintype X.Seam] : Fintype (X.addCircles C).Seam :=
  inferInstanceAs (Fintype X.Seam)

local instance {X : DisorientedSurface A B} [DecidableEq X.Seam] :
    DecidableEq (X.addCircles C).Seam :=
  inferInstanceAs (DecidableEq X.Seam)

variable {A' B' : DisorientedSmoothing} {σ : SmoothingIso A A'} {τ : SmoothingIso B B'}

local instance {X : DisorientedSurface A B} [Fintype X.Region] : Fintype (X.carry σ τ).Region :=
  inferInstanceAs (Fintype X.Region)

local instance {X : DisorientedSurface A B} [DecidableEq X.Region] :
    DecidableEq (X.carry σ τ).Region :=
  inferInstanceAs (DecidableEq X.Region)

local instance {X : DisorientedSurface A B} [Fintype X.Seam] : Fintype (X.carry σ τ).Seam :=
  inferInstanceAs (Fintype X.Seam)

local instance {X : DisorientedSurface A B} [DecidableEq X.Seam] :
    DecidableEq (X.carry σ τ).Seam :=
  inferInstanceAs (DecidableEq X.Seam)

local instance : Fintype disc.Region := inferInstanceAs (Fintype Unit)

local instance : DecidableEq disc.Region := inferInstanceAs (DecidableEq Unit)

local instance : Fintype disc.Seam := inferInstanceAs (Fintype PEmpty)

local instance : DecidableEq disc.Seam := inferInstanceAs (DecidableEq PEmpty)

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


/-- Two circles, in either presentation. -/
def twoIso : SmoothingIso twoCircles two where
  circle :=
    { toFun := Sum.isLeft
      invFun := fun b : Bool => if b then inl () else inr ()
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  source := Equiv.refl _
  sink := Equiv.refl _
  interval_source s := s.elim

/-- The two presentations carried together are the product. -/
theorem product_twoIso :
    ((DisorientedSurface.product twoCircles).carry twoIso twoIso).IsHomeomorphic
      (DisorientedSurface.product two) := by
  refine ⟨Equiv.refl _, twoIso.circle.sumCongr (Equiv.refl _), fun m => ?_, ?_, ?_, ?_⟩
  · rcases m with (s | s) | (s | s) <;> exact s.elim
  · rintro ((_ | _) | ((_ | _) | ⟨s | s, b⟩)) <;> first | exact s.elim | rfl
  · rintro ((c | c) | ⟨s, b⟩) <;> first | exact s.elim | rfl
  · rintro ((c | c) | ⟨s, b⟩) <;> first | exact s.elim | rfl

/-- A seam into a marked circle beside a product. -/
abbrev markFirst : DisorientedSurface two markedBeside :=
  (toMarked.addCircles Unit).carry twoIso (SmoothingIso.refl markedBeside)

/-- A seam out of a marked circle beside a product. -/
abbrev unmarkFirst : DisorientedSurface markedBeside two :=
  (ofMarked.addCircles Unit).carry (SmoothingIso.refl markedBeside) twoIso

/-- A seam into the second circle: `inr true` its small disc. -/
@[reducible] def markSecond : DisorientedSurface markedBeside twoMarked :=
  ofTable (Z := Option Bool) (K := Bool ⊕ Bool)
    (fun
      | inl (inl _) => some true
      | inl (inr _) => some false
      | inr (inl (s : Bool)) => if s then some true else none
      | inr (inr (t : Bool)) => if t then some false else none)
    (fun
      | inl (inl c) => c.elim
      | inl (inr _) => inr false
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if z.isSome then inl b else inr b)
    (fun r => if r = inr false then 0 else 1)
    (fun
      | inl (inl c) => c.elim
      | inl (inr _) => none
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => some (if z.isSome then inl b else inr b))
    (fun
      | none => inl (inr ())
      | some (inl b) => inr (inr (some true, b))
      | some (inr b) => inr (inr (none, b)))
    (by unfold IsTable; decide +kernel)

/-- The same upside down. -/
@[reducible] def unmarkSecond : DisorientedSurface twoMarked markedBeside :=
  ofTable (Z := Option Bool) (K := Bool ⊕ Bool)
    (fun
      | inr (inl _) => some true
      | inr (inr _) => some false
      | inl (inl (s : Bool)) => if s then some true else none
      | inl (inr (t : Bool)) => if t then some false else none)
    (fun
      | inl c => c.elim
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr _)) => inr false
      | inr (inr (z, b)) => if z.isSome then inl b else inr b)
    (fun r => if r = inr false then 0 else 1)
    (fun
      | inl c => c.elim
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr _)) => none
      | inr (inr (z, b)) => some (if z.isSome then inl b else inr b))
    (fun
      | none => inr (inl (inr ()))
      | some (inl b) => inr (inr (some true, b))
      | some (inr b) => inr (inr (none, b)))
    (by unfold IsTable; decide +kernel)

/-- Two bends on the second circle beside the product of the first. -/
@[reducible] def bendsSecond : DisorientedSurface twoMarked twoMarked :=
  ofTable (Z := Bool × Bool) (K := Bool ⊕ Option Bool)
    (fun
      | inl (inl (s : Bool)) => if s then (true, true) else (false, false)
      | inl (inr (t : Bool)) => if t then (true, false) else (false, false)
      | inr (inl (s : Bool)) => if s then (true, true) else (false, true)
      | inr (inr (t : Bool)) => if t then (true, false) else (false, true))
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if z.1 then inl b else if b then inr (some z.2) else inr none)
    (fun r => if r = inr none then 0 else 1)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if z.1 then inl b else inr (z.2, b))
    (fun
      | inl b => inr (inr ((true, true), b))
      | inr (q, b) => inr (inr ((false, q), b)))
    (by unfold IsTable; decide +kernel)

/-- Taking the seam off the second circle and putting it back leaves two bends. -/
theorem unmarkSecond_markSecond : (unmarkSecond.comp markSecond).IsHomeomorphic bendsSecond := by
  refine comp_isHomeomorphic_of_check
    (φ := Sum.elim (fun | none => (false, false) | some q => (true, q))
      fun | none => (false, true) | some q => (true, q))
    (φ' := fun
      | (true, q) => inl (some q)
      | (false, q) => if q then inr none else inl none)
    (ψ := Sum.elim
      (fun | inl b => inl b | inr b => if b then inr (some false) else inr none)
      fun | inl b => inl b | inr b => if b then inr (some true) else inr none)
    (ψ' := fun
      | inl b => inl (inl b)
      | inr none => inl (inr false)
      | inr (some q) => if q then inr (inr true) else inl (inr true)) ?_
  unfold IsGluing
  decide +kernel

/-- The outside of a disc across the seams of the second circle. -/
@[reducible] def besideSecond : DisorientedSurface twoMarked (twoMarked.disjointUnion fourMarks) :=
  ofTable (Z := (Bool × Bool) ⊕ Bool) (K := Bool ⊕ Option Bool)
    (fun
      | inl (inl (s : Bool)) => if s then inr true else inl (true, true)
      | inl (inr (t : Bool)) => if t then inr false else inl (false, false)
      | inr (inl (inl (s : Bool))) => if s then inr true else inl (true, false)
      | inr (inl (inr (z : Bool))) => inl (z, true)
      | inr (inr (inl (t : Bool))) => if t then inr false else inl (false, true)
      | inr (inr (inr (z : Bool))) => inl (!z, false))
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim PEmpty.elim PEmpty.elim
      | inr (inr (inl (z, p), b)) => if b then inr (some (z != p)) else inr none
      | inr (inr (inr _, b)) => inl b)
    (fun _ => 1)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim PEmpty.elim PEmpty.elim
      | inr (inr (inl (z, p), b)) => if b then inr (some (z != p)) else inr none
      | inr (inr (inr _, b)) => inl b)
    (fun
      | inl b => inr (inr (inr true, b))
      | inr none => inr (inr (inl (true, true), false))
      | inr (some q) => inr (inr (inl (true, !q), true)))
    (by unfold IsTable; decide +kernel)

/-- Turned seams in that disc are the two bends. -/
theorem besideSecond_turned :
    (besideSecond.comp (turnedSeams.insertPicture twoMarked)).IsHomeomorphic bendsSecond := by
  refine comp_isHomeomorphic_of_check
    (φ := fun
      | inl (inl x) => (false, x.1 != x.2)
      | inl (inr v) => (true, v)
      | inr (inl (inl (s : Bool))) => if s then (true, true) else (false, true)
      | inr (inl (inr (t : Bool))) => if t then (true, false) else (false, true)
      | inr (inr (s : Bool)) => (false, !s))
    (φ' := fun
      | (true, v) => inl (inr v)
      | (false, q) => inr (inr (!q)))
    (ψ := fun
      | inl r => r
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr ((s : Bool), b))) =>
        if s then inl b else if b then inr (some true) else inr none
      | inr (inr r) => inr (r.elim none fun s : Bool => some (!s)))
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- Facing seams in that disc are the product. -/
theorem besideSecond_facing :
    (besideSecond.comp (facingSeams.insertPicture twoMarked)).IsHomeomorphic
      (DisorientedSurface.product twoMarked) := by
  refine comp_isHomeomorphic_of_check
    (φ := fun
      | inl (inl x) => if x.1 then inl false else inr false
      | inl (inr v) => if v then inl true else inr true
      | inr (inl m) => m
      | inr (inr (z : Bool)) => if z then inl false else inr false)
    (φ' := fun
      | inl (s : Bool) => if s then inr (inl (inl s)) else inr (inr true)
      | inr (t : Bool) => if t then inr (inl (inr t)) else inr (inr false))
    (ψ := fun
      | inl (inl b) => inr (true, b)
      | inl (inr r) => inr (false, r.isSome)
      | inr (inl r) => r
      | inr (inr r) => inr (false, r.isNone))
    (ψ' := fun
      | inl c => c.elim
      | inr ((s : Bool), b) =>
        if s then inl (inl b) else if b then inr (inr none) else inl (inr none)) ?_
  unfold IsGluing
  decide +kernel

/-- The product with a closed seam on the second circle: `inr true` its small disc. -/
@[reducible] def seamSecond : DisorientedSurface markedBeside markedBeside :=
  ofTable (Z := Option Bool) (K := Bool ⊕ Bool)
    (fun | inl m => some m.isLeft | inr m => some m.isLeft)
    (fun
      | inl (inl c) => c.elim
      | inl (inr _) => inr false
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr _)) => inr false
      | inr (inr (z, b)) => if z.isSome then inl b else inr b)
    (fun
      | inl _ => 1
      | inr b => if b then 1 else -1)
    (fun
      | inl (inl c) => c.elim
      | inl (inr _) => inr (inl false)
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr _)) => inr (inl true)
      | inr (inr (z, b)) => if z.isSome then inl b else inr (inr b))
    (fun
      | inl b => inr (inr (some true, b))
      | inr (inl q) => if q then inr (inl (inr ())) else inl (inr ())
      | inr (inr b) => inr (inr (none, b)))
    (by unfold IsTable; decide +kernel)

/-- Putting the seam on and taking it off leaves a closed seam. -/
theorem markSecond_unmarkSecond : (markSecond.comp unmarkSecond).IsHomeomorphic seamSecond := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim id id) (φ' := inl) (ψ := Sum.elim id id)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- The product with a hole in the second annulus. -/
@[reducible] def holeSecond : DisorientedSurface markedBeside (markedBeside.disjointUnion one) :=
  ofTable (Z := Bool) (K := Option Bool)
    (fun
      | inl m => m.isLeft
      | inr (inl (inl _)) => true
      | inr (inr (inl _)) => false
      | inr (inl (inr s)) => s.elim
      | inr (inr (inr t)) => t.elim)
    (fun
      | inl (inl c) => c.elim
      | inl (inr _) => none
      | inr (inl (inl (inl c))) => c.elim
      | inr (inl (inl (inr _))) => none
      | inr (inl (inr _)) => none
      | inr (inr x) => some x.2)
    (fun r => if r = none then -1 else 1)
    (fun
      | inl (inl c) => c.elim
      | inl (inr _) => inl none
      | inr (inl (inl (inl c))) => c.elim
      | inr (inl (inl (inr _))) => inl (some true)
      | inr (inl (inr _)) => inl (some false)
      | inr (inr x) => inr x.2)
    (fun
      | inl none => inl (inr ())
      | inl (some true) => inr (inl (inl (inr ())))
      | inl (some false) => inr (inl (inr ()))
      | inr b => inr (inr (true, b)))
    (by unfold IsTable; decide +kernel)

/-- A small seam in that hole. -/
theorem holeSecond_seamDisc :
    (holeSecond.comp ((seamDisc true).insertPicture markedBeside)).IsHomeomorphic seamSecond := by
  refine comp_isHomeomorphic_of_check
    (φ := fun | inl z => some z | inr (inl m) => some m.isLeft | inr (inr _) => none)
    (φ' := fun | none => inr (inr ()) | some z => inl z)
    (ψ := fun
      | inl none => inr false
      | inl (some b) => inl b
      | inr (inl (inl _)) => inr false
      | inr (inl (inr x)) => inl x.2
      | inr (inr (r : Bool)) => inr r)
    (ψ' := fun
      | inl b => inl (some b)
      | inr b => if b then inr (inr true) else inl none) ?_
  unfold IsGluing
  decide +kernel

/-- A disc fills it. -/
theorem holeSecond_disc :
    (holeSecond.comp (disc.insertPicture markedBeside)).IsHomeomorphic
      (DisorientedSurface.product markedBeside) := by
  refine comp_isHomeomorphic_of_check
    (φ := fun
      | inl z => if z then inl () else inr ()
      | inr (inl m) => m
      | inr (inr z) => z.elim)
    (φ' := fun m => inr (inl m))
    (ψ := fun
      | inl none => inl (inr ())
      | inl (some b) => inr ((), b)
      | inr (inl r) => r
      | inr (inr _) => inl (inr ()))
    (ψ' := fun | inl _ => inl none | inr x => inl (some x.2)) ?_
  unfold IsGluing
  decide +kernel

/-- A seam on each of two circles, either annulus on the side of its circle's name. -/
@[reducible] def twoSeamsIn : DisorientedSurface two twoMarked :=
  ofTable (Z := Bool) (K := Bool × Bool)
    (fun
      | inl m => m.elim PEmpty.elim PEmpty.elim
      | inr m => m.elim id id)
    (fun | inl (c : Bool) => (c, c) | inr (inl c) => c.elim | inr (inr x) => x)
    (fun x => if x.1 = x.2 then 0 else 1)
    (fun | inl (c : Bool) => inl c | inr (inl c) => c.elim | inr (inr x) => inr x)
    (fun | inl c => inl c | inr x => inr (inr x)) (by unfold IsTable; decide +kernel)

/-- The same upside down. -/
@[reducible] def twoSeamsOut : DisorientedSurface twoMarked two :=
  ofTable (Z := Bool) (K := Bool × Bool)
    (fun
      | inl m => m.elim id id
      | inr m => m.elim PEmpty.elim PEmpty.elim)
    (fun | inl c => c.elim | inr (inl (c : Bool)) => (c, c) | inr (inr x) => x)
    (fun x => if x.1 = x.2 then 0 else 1)
    (fun | inl c => c.elim | inr (inl (c : Bool)) => inl c | inr (inr x) => inr x)
    (fun | inl c => inr (inl c) | inr x => inr (inr x)) (by unfold IsTable; decide +kernel)

/-- The seams are put on one after the other. -/
theorem markFirst_markSecond : (markFirst.comp markSecond).IsHomeomorphic twoSeamsIn := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim (fun _ => true) fun z => z.isSome)
    (φ' := fun z : Bool => if z then inr (some true) else inr none)
    (ψ := Sum.elim (Sum.elim (fun b : Bool => (true, b)) fun _ => (false, false))
      (Sum.elim (fun b => (true, b)) fun b => (false, b)))
    (ψ' := fun x => if x.1 then inr (inl x.2) else inr (inr x.2)) ?_
  unfold IsGluing
  decide +kernel

/-- The seams are taken off one after the other. -/
theorem unmarkSecond_unmarkFirst :
    (unmarkSecond.comp unmarkFirst).IsHomeomorphic twoSeamsOut := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim (fun z => z.isSome) fun _ => true)
    (φ' := fun z : Bool => if z then inl (some true) else inl none)
    (ψ := Sum.elim (Sum.elim (fun b => (true, b)) fun b => (false, b))
      (Sum.elim (fun b : Bool => (true, b)) fun _ => (false, false)))
    (ψ' := fun x => if x.1 then inl (inl x.2) else inl (inr x.2)) ?_
  unfold IsGluing
  decide +kernel

/-- The saddle out of one marked circle into two. -/
@[reducible] def bandSplit : DisorientedSurface marked twoMarked :=
  ofTable (Z := Option Bool) (K := Bool)
    (fun
      | inl (inl _) => some true
      | inl (inr _) => some false
      | inr (inl (s : Bool)) => if s then some true else none
      | inr (inr (t : Bool)) => if t then none else some false)
    (fun | inl c => c.elim | inr (inl c) => c.elim | inr (inr x) => x.2)
    (fun _ => 1)
    (fun | inl c => c.elim | inr (inl c) => c.elim | inr (inr x) => x.2)
    (fun b => inr (inr (some true, b))) (by unfold IsTable; decide +kernel)

/-- The saddle from two marked circles into one. -/
@[reducible] def bandMerge : DisorientedSurface twoMarked marked :=
  ofTable (Z := Option Bool) (K := Bool)
    (fun
      | inr (inl _) => some true
      | inr (inr _) => some false
      | inl (inl (s : Bool)) => if s then none else some true
      | inl (inr (t : Bool)) => if t then some false else none)
    (fun | inl c => c.elim | inr (inl c) => c.elim | inr (inr x) => x.2)
    (fun _ => 1)
    (fun | inl c => c.elim | inr (inl c) => c.elim | inr (inr x) => x.2)
    (fun b => inr (inr (some true, b))) (by unfold IsTable; decide +kernel)

/-- With the seams taken off, the first saddle is that of a curl. -/
theorem bandSplit_twoSeamsOut : (bandSplit.comp twoSeamsOut).IsHomeomorphic splitting := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inl none)
    (ψ := Sum.elim id Prod.snd) (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- With the seams put on, the second saddle is that of a curl. -/
theorem twoSeamsIn_bandMerge : (twoSeamsIn.comp bandMerge).IsHomeomorphic (merging true) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inr none)
    (ψ := Sum.elim Prod.snd id) (ψ' := inr) ?_
  unfold IsGluing
  decide +kernel

/-- A marked circle beside a newly born one. -/
@[reducible] def birthMarked : DisorientedSurface marked twoMarked :=
  ofTable (Z := Option Bool) (K := Bool × Bool)
    (fun
      | inl (inl _) => some true
      | inl (inr _) => some false
      | inr (inl (s : Bool)) => if s then some true else none
      | inr (inr (t : Bool)) => if t then some false else none)
    (fun | inl c => c.elim | inr (inl c) => c.elim | inr (inr (z, b)) => (z.isSome, b))
    (fun _ => 1)
    (fun | inl c => c.elim | inr (inl c) => c.elim | inr (inr (z, b)) => (z.isSome, b))
    (fun x => inr (inr (if x.1 then some true else none, x.2)))
    (by unfold IsTable; decide +kernel)

/-- One circle into two marked ones. -/
@[reducible] def born : DisorientedSurface one twoMarked :=
  ofTable (Z := Bool) (K := Bool × Bool)
    (fun
      | inl m => m.elim PEmpty.elim PEmpty.elim
      | inr m => m.elim id id)
    (fun | inl _ => (true, true) | inr (inl c) => c.elim | inr (inr x) => x)
    (fun x => if x = (true, true) then 0 else 1)
    (fun | inl _ => none | inr (inl c) => c.elim | inr (inr x) => some x)
    (fun | none => inl () | some x => inr (inr x)) (by unfold IsTable; decide +kernel)

/-- It is a seam and a birth. -/
theorem toMarked_birthMarked : (toMarked.comp birthMarked).IsHomeomorphic born := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim (fun _ => true) fun z => z.isSome)
    (φ' := fun z : Bool => if z then inr (some true) else inr none)
    (ψ := Sum.elim (fun b : Bool => (true, b)) id) (ψ' := inr) ?_
  unfold IsGluing
  decide +kernel

/-- It is a disc and two seams. -/
theorem cup_twoSeamsIn : (cup.comp twoSeamsIn).IsHomeomorphic born := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim PEmpty.elim id) (φ' := inr)
    (ψ := Sum.elim (fun b : Bool => (b, b)) id) (ψ' := inr) ?_
  unfold IsGluing
  decide +kernel

/-- Two circles into a marked circle and a newly born one. -/
@[reducible] def mergeBorn : DisorientedSurface two twoMarked :=
  ofTable (Z := Bool) (K := Bool × Bool)
    (fun
      | inl m => m.elim PEmpty.elim PEmpty.elim
      | inr m => m.elim id id)
    (fun | inl (c : Bool) => (true, c) | inr (inl c) => c.elim | inr (inr x) => x)
    (fun x => if x.1 then 0 else 1)
    (fun | inl (c : Bool) => inl c | inr (inl c) => c.elim | inr (inr x) => inr x)
    (fun | inl c => inl c | inr x => inr (inr x)) (by unfold IsTable; decide +kernel)

/-- It is the merging and a birth. -/
theorem merging_birthMarked : ((merging true).comp birthMarked).IsHomeomorphic mergeBorn := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim (fun _ => true) fun z => z.isSome)
    (φ' := fun z : Bool => if z then inr (some true) else inr none)
    (ψ := Sum.elim (fun b : Bool => (true, b)) id) (ψ' := inr) ?_
  unfold IsGluing
  decide +kernel

section algebra

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The seams on two marked circles can be taken off and put back. -/
def twoSeamsIso : (DisCob.of two : DisCob R ω) ≅ DisCob.of twoMarked where
  hom := DisCob.ofSurface twoSeamsIn
  inv := DisCob.ofSurface twoSeamsOut
  hom_inv_id := by
    have h : (DisCob.ofSurface toMarked : (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked) ≫
        DisCob.ofSurface ofMarked = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ :=
      toMarkedAt_comp_ofMarkedAt true
    have h₁ : (DisCob.ofSurface markFirst : (DisCob.of two : DisCob R ω) ⟶ _) ≫
        DisCob.ofSurface unmarkFirst = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ := by
      let t : (DisCob.of two : DisCob R ω) ⟶ DisCob.of twoCircles := DisCob.ofSurface ((DisorientedSurface.product twoCircles).carry twoIso
        (SmoothingIso.refl twoCircles))
      let t' : (DisCob.of twoCircles : DisCob R ω) ⟶ DisCob.of two := DisCob.ofSurface ((DisorientedSurface.product twoCircles).carry
        (SmoothingIso.refl twoCircles) twoIso)
      have ht : t ≫ t' = 𝟙 _ :=
        (ofSurface_comp ((carry_comp_carry _ _ _ _ _).trans
          (((isHomeomorphic_product_comp _).carry _ _).trans product_twoIso))).trans
          DisCob.ofSurface_product
      have hin : (DisCob.ofSurface markFirst : (DisCob.of two : DisCob R ω) ⟶ _) =
          t ≫ (DisCob.addCirclesFunctor R ω Unit).map (DisCob.ofSurface toMarked) := by
        rw [DisCob.addCirclesFunctor_ofSurface]
        exact Eq.symm (ofSurface_comp (((DisorientedSurface.IsHomeomorphic.rfl' _).comp
          (carry_refl _).symm).trans ((carry_comp_carry _ _ _ _ _).trans
            ((isHomeomorphic_product_comp _).carry _ _))))
      have hout : (DisCob.ofSurface unmarkFirst : _ ⟶ (DisCob.of two : DisCob R ω)) =
          (DisCob.addCirclesFunctor R ω Unit).map (DisCob.ofSurface ofMarked) ≫ t' := by
        rw [DisCob.addCirclesFunctor_ofSurface]
        exact Eq.symm (ofSurface_comp (((carry_refl _).symm.comp
          (DisorientedSurface.IsHomeomorphic.rfl' _)).trans ((carry_comp_carry _ _ _ _ _).trans
            ((isHomeomorphic_comp_product _).carry _ _))))
      rw [hin, hout, Category.assoc, ← Functor.map_comp_assoc, h, Functor.map_smul,
        Linear.smul_comp, Linear.comp_smul]
      refine congrArg (_ • ·) ?_
      exact ((congrArg (fun z => t ≫ z ≫ t') ((DisCob.addCirclesFunctor R ω Unit).map_id _)).trans
        (congrArg (t ≫ ·) (Category.id_comp t'))).trans ht
    rw [← ofSurface_comp markFirst_markSecond, ← ofSurface_comp unmarkSecond_unmarkFirst,
      Category.assoc, reassoc_of% (show (DisCob.ofSurface markSecond :
        (DisCob.of markedBeside : DisCob R ω) ⟶ _) ≫ DisCob.ofSurface unmarkSecond =
          (ω : R) • 𝟙 _ by
        rw [ofSurface_comp markSecond_unmarkSecond, ← ofSurface_comp holeSecond_seamDisc,
          ofSurface_insertPicture_eq (Q := disc) (a := (ω : R)) (by simp [localRelations]),
          Linear.comp_smul, ofSurface_comp holeSecond_disc, DisCob.ofSurface_product])]
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, h₁, smul_smul, Units.mul_inv,
      one_smul]
  inv_hom_id := by
    have h₁ : (DisCob.ofSurface unmarkFirst : (DisCob.of markedBeside : DisCob R ω) ⟶ _) ≫
        DisCob.ofSurface markFirst = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ := by
      refine (ofSurface_comp ((carry_comp_carry _ _ _ _ _).trans ((carry_refl _).trans
        (comp_addCircles Unit _ _)))).trans ?_
      rw [← DisCob.addCirclesFunctor_ofSurface, ← ofSurface_comp (DisorientedSurface.IsHomeomorphic.rfl' _),
        ofMarked_comp_toMarked, Functor.map_smul]
      exact congrArg (_ • ·) ((DisCob.addCirclesFunctor R ω Unit).map_id _)
    have h₂ : (DisCob.ofSurface unmarkSecond : (DisCob.of twoMarked : DisCob R ω) ⟶ _) ≫
        DisCob.ofSurface markSecond = (ω : R) • 𝟙 _ := by
      have h := congrArg (fun z => (ω : R) • (DisCob.ofSurface besideSecond :
          (DisCob.of twoMarked : DisCob R ω) ⟶ _) ≫ z)
        (ofSurface_insertPicture_eq (ω := ω) (P := facingSeams) (Q := turnedSeams)
          (a := ((ω⁻¹ : Rˣ) : R)) (by simp [localRelations]) twoMarked)
      simp only [Linear.comp_smul, smul_smul, Units.mul_inv, one_smul] at h
      rw [ofSurface_comp besideSecond_facing, ofSurface_comp besideSecond_turned,
        DisCob.ofSurface_product] at h
      rw [ofSurface_comp unmarkSecond_markSecond, h]
    rw [← ofSurface_comp markFirst_markSecond, ← ofSurface_comp unmarkSecond_unmarkFirst,
      Category.assoc, reassoc_of% h₁, Linear.smul_comp, Category.id_comp, Linear.comp_smul, h₂,
      smul_smul, Units.inv_mul, one_smul]

/-- **Lemma A.4 for equal directions on the pictures**: if the square of the bigon squares to zero
and the two entries into the middle height are a chain map, the two flat circles are the bigon up
to homotopy. -/
theorem exists_homotopy (σ τ κ : Rˣ) (i : (DisCob.of two : DisCob R ω) ≅ DisCob.of two)
    {b : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of two}
    {e : (DisCob.of two : DisCob R ω) ⟶ DisCob.of marked} :
    let a : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of twoMarked :=
      (σ : R) • DisCob.ofSurface bandSplit
    let c : (DisCob.of twoMarked : DisCob R ω) ⟶ DisCob.of marked :=
      (τ : R) • DisCob.ofSurface bandMerge
    let j : (DisCob.of two : DisCob R ω) ⟶ DisCob.of twoMarked :=
      (κ : R) • DisCob.ofSurface mergeBorn
    a ≫ c + b ≫ e = 0 → j ≫ c + i.hom ≫ e = 0 →
      ∃ (h₀ : DisCob.of twoMarked ⟶ DisCob.of marked) (h₁ : DisCob.of marked ⟶ DisCob.of twoMarked)
        (g : DisCob.of twoMarked ⟶ DisCob.of two),
        a ≫ h₀ = 𝟙 _ ∧ h₁ ≫ c = 𝟙 _ ∧ j ≫ g + i.hom ≫ i.inv = 𝟙 _ ∧ a ≫ g + b ≫ i.inv = 0 ∧
          g ≫ j + (h₀ ≫ a + c ≫ h₁) = 𝟙 _ ∧ g ≫ i.hom + h₀ ≫ b = 0 ∧
          i.inv ≫ j + e ≫ h₁ = 0 := by
  intro a c j hd hφ
  let Ψ := twoSeamsIso (R := R) (ω := ω)
  obtain ⟨h₀, h₁, -⟩ := sphereBeside_values (R := R) (ω := ω)
  let ι₀ : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two := DisCob.ofSurface cup
  let ι₁ : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two :=
    DisCob.ofSurface (cup.withDots fun b : Bool => if b then 0 else 1)
  let p₀ : (DisCob.of two : DisCob R ω) ⟶ DisCob.of one := DisCob.ofSurface cap
  let p₁ : (DisCob.of two : DisCob R ω) ⟶ DisCob.of one :=
    DisCob.ofSurface (cap.withDots fun b : Bool => if b then 0 else 1)
  have e₁ : ι₀ ≫ p₀ = 0 := (ofSurface_comp cup_cap).trans h₀
  have e₃ : ι₁ ≫ p₀ = 𝟙 _ := (ofSurface_comp cup_dot_cap).trans h₁
  have htoMarked : (DisCob.ofSurface toMarked : (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked) ≫
      DisCob.ofSurface ofMarked = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ :=
    toMarkedAt_comp_ofMarkedAt true
  let u : (DisCob.of marked : DisCob R ω) ≅ DisCob.of one :=
    { hom := DisCob.ofSurface ofMarked
      inv := (ω : R) • DisCob.ofSurface toMarked
      hom_inv_id := by
        rw [Linear.comp_smul, ofMarked_comp_toMarked, smul_smul, Units.mul_inv, one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, htoMarked, smul_smul, Units.mul_inv, one_smul] }
  let v : (DisCob.of one : DisCob R ω) ≅ DisCob.of marked :=
    { hom := DisCob.ofSurface (toMarkedAt true)
      inv := (ω : R) • DisCob.ofSurface (ofMarkedAt true)
      hom_inv_id := by
        rw [Linear.comp_smul, toMarkedAt_comp_ofMarkedAt, smul_smul]
        simp [seamUnit]
      inv_hom_id := by
        rw [Linear.smul_comp, ofMarkedAt_comp_toMarkedAt, smul_smul]
        simp [seamUnit] }
  have hA : a ≫ (Ψ.inv ≫ p₀) = (smulIso σ u).hom := by
    show ((σ : R) • DisCob.ofSurface bandSplit) ≫ DisCob.ofSurface twoSeamsOut ≫ p₀ =
      (σ : R) • DisCob.ofSurface ofMarked
    rw [Linear.smul_comp, ← Category.assoc, ofSurface_comp bandSplit_twoSeamsOut, splitting_eq]
    simp only [Category.assoc, Preadditive.add_comp, Linear.smul_comp]
    erw [e₁, e₃]
    simp
  have hB : (ι₀ ≫ Ψ.hom) ≫ c = (smulIso τ v).hom := by
    show (ι₀ ≫ DisCob.ofSurface twoSeamsIn) ≫ ((τ : R) • DisCob.ofSurface bandMerge) =
      (τ : R) • DisCob.ofSurface (toMarkedAt true)
    rw [Linear.comp_smul, Category.assoc, ofSurface_comp twoSeamsIn_bandMerge,
      ofSurface_comp (cup_merging true)]
  have hneck : (Ψ.inv ≫ p₁) ≫ (ι₀ ≫ Ψ.hom) + (Ψ.inv ≫ p₀) ≫ (ι₁ ≫ Ψ.hom) = 𝟙 _ := by
    have h := congrArg (fun z => Ψ.inv ≫ z ≫ Ψ.hom) (neck (R := R) (ω := ω))
    simpa only [ι₀, ι₁, p₀, p₁, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      Category.id_comp, Iso.inv_hom_id] using h
  have hi : j ≫ Ψ.inv ≫ p₀ = 0 := by
    have hb : (DisCob.ofSurface birthMarked : (DisCob.of marked : DisCob R ω) ⟶ _) =
        (ω : R) • (DisCob.ofSurface ofMarked ≫ ι₀ ≫ Ψ.hom) := by
      rw [show ι₀ ≫ Ψ.hom = DisCob.ofSurface born from ofSurface_comp cup_twoSeamsIn,
        ← ofSurface_comp toMarked_birthMarked, reassoc_of% (ofMarked_comp_toMarked (R := R)
          (ω := ω)), Linear.smul_comp, Category.id_comp, smul_smul, Units.mul_inv, one_smul]
    show ((κ : R) • DisCob.ofSurface mergeBorn) ≫ Ψ.inv ≫ p₀ = 0
    rw [← ofSurface_comp merging_birthMarked, hb]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.hom_inv_id_assoc, e₁,
      Limits.comp_zero, smul_zero]
  exact exists_contraction i (smulIso σ u) (smulIso τ v) hA hB hneck hi hd hφ

end algebra

end ClarkMorrisonWalker.BandPictures

end
