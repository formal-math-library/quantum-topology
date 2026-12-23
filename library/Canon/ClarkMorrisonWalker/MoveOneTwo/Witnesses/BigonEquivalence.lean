/-
The bigon of opposite directions closed up to a circle is a homotopy equivalence.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.BigonRing
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.SquareEquivalence
import Canon.Lemmas.ClarkMorrisonWalker.BigonPictures
import Canon.Lemmas.ClarkMorrisonWalker.BigonAllowed

/-!
# A bigon closed up to a circle

The smoothings and saddles of the closed bigon `bigonRing` are those of `BigonPictures`, so the
map that adds this bigon to the flat circle is a homotopy inverse: Lemma A.4 of Clark, Morrison and
Walker for opposite directions, on a closed example, over every ring and for every `ω`.

## Main results

* `ClarkMorrisonWalker.BigonRing.exists_isBigonMap`.
-/

noncomputable section

namespace ClarkMorrisonWalker.BigonRing

open CategoryTheory Sum BarNatan BarNatan.MovieSanity Diagram.PD MoveOneTwoSanity BigonPictures
open LocalPicture (fourMarks)
open CurlPictures (one marked splitting)
open CurlRemoval (single single_self single_of_not)

set_option synthInstance.maxSize 32768
set_option backward.isDefEq.respectTransparency false

variable {S S' T T' : DisorientedSmoothing} {Y : DisorientedSurface S T} {σ : SmoothingIso S S'}
  {τ : SmoothingIso T T'}

local instance [Fintype Y.Region] : Fintype (Y.carry σ τ).Region :=
  inferInstanceAs (Fintype Y.Region)

local instance [DecidableEq Y.Region] : DecidableEq (Y.carry σ τ).Region :=
  inferInstanceAs (DecidableEq Y.Region)

local instance {σ : SmoothingIso one S'} {τ : SmoothingIso fourMarks T'} :
    DecidableEq (intoFour.carry σ τ).Seam := inferInstanceAs (DecidableEq Bool)

local instance {σ : SmoothingIso markedBeside S'} {τ : SmoothingIso threeCircles T'} :
    DecidableEq ((splitting.addCircles Unit).carry σ τ).Region :=
  inferInstanceAs (DecidableEq (Bool ⊕ Unit))

local instance {σ : SmoothingIso markedBeside S'} {τ : SmoothingIso threeCircles T'} :
    Fintype ((splitting.addCircles Unit).carry σ τ).Region :=
  inferInstanceAs (Fintype (Bool ⊕ Unit))

local instance {k : Bool} {σ : SmoothingIso threeCircles S'} {τ : SmoothingIso markedBeside T'} :
    DecidableEq ((mergingOther k).carry σ τ).Region :=
  inferInstanceAs (DecidableEq (Bool ⊕ Unit))

local instance {k : Bool} {σ : SmoothingIso threeCircles S'} {τ : SmoothingIso markedBeside T'} :
    Fintype ((mergingOther k).carry σ τ).Region :=
  inferInstanceAs (Fintype (Bool ⊕ Unit))

/-- The circle of the closed strands. -/
abbrev flatLoop : Fin flatCode.loops := Fin.cast (by decide +kernel) (0 : Fin 1)

/-- The closed strands have no crossing. -/
theorem numCrossings_flatRing : flatRing.frame.numCrossings = 0 := by decide +kernel

/-- The closed strands have one state. -/
theorem eq_flatState (t : Fin flatRing.frame.numCrossings → Bool) : t = flatState :=
  funext fun c => (Fin.cast numCrossings_flatRing c).elim0

/-- The smoothing of the closed strands is one circle. -/
def flatIso : SmoothingIso one
    (flatCode.disorientedSmoothing flatRing.frame.toCode.2 flatState) where
  circle :=
    { toFun := fun _ => ⟨flatCode.loopCircle flatState flatLoop,
        fun d => (Fin.cast numCrossings_flatRing d.1).elim0⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by
        have h : ∀ C : flatCode.UnmarkedCircle flatRing.frame.toCode.2 flatState,
            flatCode.loopCircle flatState flatLoop = C.1 := by decide +kernel
        exact fun C => Subtype.ext (h C) }
  source :=
    { toFun := PEmpty.elim
      invFun := fun c => (Fin.cast numCrossings_flatRing c.1).elim0
      left_inv := fun c => c.elim
      right_inv := fun c => (Fin.cast numCrossings_flatRing c.1).elim0 }
  sink :=
    { toFun := PEmpty.elim
      invFun := fun c => (Fin.cast numCrossings_flatRing c.1).elim0
      left_inv := fun c => c.elim
      right_inv := fun c => (Fin.cast numCrossings_flatRing c.1).elim0 }
  interval_source s := s.elim

/-- The resolution along the directions has no mark. -/
theorem not_isDisoriented_middle :
    ∀ c, ¬ IsDisoriented bigonRing.frame (bigonState true false) c := by decide +kernel

/-- A dart on each of the three circles along the directions. -/
def middleDart : Bool ⊕ Unit → bigonCode.Dart
  | inl b => if b then dartAt 0 0 else dartAt 0 2
  | inr _ => dartAt 1 2

/-- The smoothing along the directions is three circles. -/
def middleIso : SmoothingIso threeCircles
    (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState true false)) where
  circle :=
    { toFun := fun x => ⟨bigonCode.dartCircle (bigonState true false) (middleDart x),
        fun d hd => (not_isDisoriented_middle d.1 hd).elim⟩
      invFun := fun C =>
        if bigonCode.dartCircle (bigonState true false) (dartAt 0 0) = C.1 then inl true
        else if bigonCode.dartCircle (bigonState true false) (dartAt 0 2) = C.1 then inl false
        else inr ()
      left_inv := by
        have h : ∀ x : Bool ⊕ Unit,
            (if bigonCode.dartCircle (bigonState true false) (dartAt 0 0) =
                bigonCode.dartCircle (bigonState true false) (middleDart x) then inl true
            else if bigonCode.dartCircle (bigonState true false) (dartAt 0 2) =
                bigonCode.dartCircle (bigonState true false) (middleDart x) then inl false
            else inr ()) = x := by decide +kernel
        exact h
      right_inv := by
        have h : ∀ C : bigonCode.UnmarkedCircle bigonRing.frame.toCode.2 (bigonState true false),
            bigonCode.dartCircle (bigonState true false) (middleDart
              (if bigonCode.dartCircle (bigonState true false) (dartAt 0 0) = C.1 then inl true
              else if bigonCode.dartCircle (bigonState true false) (dartAt 0 2) = C.1 then inl false
              else inr ())) = C.1 := by decide +kernel
        exact fun C => Subtype.ext (h C) }
  source :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisoriented_middle c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisoriented_middle c.1 c.2).elim }
  sink :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisoriented_middle c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisoriented_middle c.1 c.2).elim }
  interval_source s := s.elim

/-- A crossing of the bigon. -/
abbrev crossing (c : Fin 2) : Fin bigonRing.frame.numCrossings := Fin.cast (by decide +kernel) c

/-- The crossing marked where both choices are `x`. -/
abbrev endCrossing (x : Bool) : Fin bigonRing.frame.numCrossings := crossing (if x then 1 else 0)

/-- A dart on the circle without marks where both choices are `x`. -/
abbrev endDart (x : Bool) : bigonCode.Dart := if x then dartAt 0 0 else dartAt 1 2

/-- The crossing of an end state is against the directions. -/
theorem isDisoriented_end (x : Bool) :
    IsDisoriented bigonRing.frame (bigonState x x) (endCrossing x) := by
  cases x <;> decide +kernel

/-- It is the only one. -/
theorem eq_endCrossing (x : Bool)
    (c : {c // bigonCode.IsDisorientedAt bigonRing.frame.toCode.2 (bigonState x x) c}) :
    c = ⟨endCrossing x, isDisoriented_end x⟩ := by
  have h : ∀ x, ∀ c, IsDisoriented bigonRing.frame (bigonState x x) c → c = endCrossing x := by
    decide +kernel
  exact Subtype.ext (h x c.1 c.2)

/-- The circle beside the marked one. -/
def endCircle (x : Bool) :
    bigonCode.UnmarkedCircle bigonRing.frame.toCode.2 (bigonState x x) :=
  ⟨bigonCode.dartCircle (bigonState x x) (endDart x), by
    have h : ∀ x, ∀ d : bigonCode.Dart, IsDisoriented bigonRing.frame (bigonState x x) d.1 →
        bigonCode.dartCircle (bigonState x x) d ≠
          bigonCode.dartCircle (bigonState x x) (endDart x) := by decide +kernel
    exact h x⟩

/-- The lowest and the highest smoothing are a marked circle beside a circle. -/
def endIso (x : Bool) : SmoothingIso markedBeside
    (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState x x)) where
  circle :=
    { toFun := fun _ => endCircle x
      invFun := fun _ => inr ()
      left_inv := by rintro (c | c) <;> first | exact c.elim | rfl
      right_inv := by
        have h : ∀ x, ∀ C : bigonCode.UnmarkedCircle bigonRing.frame.toCode.2 (bigonState x x),
            bigonCode.dartCircle (bigonState x x) (endDart x) = C.1 := by decide +kernel
        exact fun C => Subtype.ext (h x C) }
  source := ⟨fun _ => ⟨endCrossing x, isDisoriented_end x⟩, fun _ => (), fun _ => rfl,
    fun c => (eq_endCrossing x c).symm⟩
  sink := ⟨fun _ => ⟨endCrossing x, isDisoriented_end x⟩, fun _ => (), fun _ => rfl,
    fun c => (eq_endCrossing x c).symm⟩
  interval_source _ b := by
    refine Prod.ext (eq_endCrossing x _) ?_
    have h : ∀ x, ∀ y, (bigonCode.stateInterval bigonRing.frame.toCode.2 (bigonState x x) y).2 =
        y.2 := by decide +kernel
    exact h x (⟨endCrossing x, isDisoriented_end x⟩, b)

/-- Against the directions both crossings are marks. -/
def markCrossing (s : Bool) :
    {c // bigonCode.IsDisorientedAt bigonRing.frame.toCode.2 (bigonState false true) c} :=
  ⟨crossing (if s then 1 else 0), by
    have h : ∀ s : Bool, IsDisoriented bigonRing.frame (bigonState false true)
        (crossing (if s then 1 else 0)) := by decide +kernel
    exact h s⟩

/-- The crossings are named by booleans. -/
def markEquivBool :
    Bool ≃ {c // bigonCode.IsDisorientedAt bigonRing.frame.toCode.2 (bigonState false true) c} where
  toFun := markCrossing
  invFun c := decide (c.1.val = 1)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    have h : ∀ c, crossing (if decide (c.val = 1) then 1 else 0) = c := by decide +kernel
    exact fun c => Subtype.ext (h c.1)

/-- The smoothing against the directions is a circle with four marks. -/
def fourIso : SmoothingIso fourMarks
    (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState false true)) where
  circle :=
    { toFun := PEmpty.elim
      invFun := fun C => False.elim (by
        have h : ∀ C : bigonCode.UnmarkedCircle bigonRing.frame.toCode.2 (bigonState false true),
            False := by decide +kernel
        exact h C)
      left_inv := fun c => c.elim
      right_inv := fun C => False.elim (by
        have h : ∀ C : bigonCode.UnmarkedCircle bigonRing.frame.toCode.2 (bigonState false true),
            False := by decide +kernel
        exact h C) }
  source := markEquivBool
  sink := markEquivBool
  interval_source := by
    have h : ∀ s b : Bool, bigonCode.stateInterval bigonRing.frame.toCode.2 (bigonState false true)
        (markCrossing s, b) = (markCrossing (if b then s else !s), b) := by decide +kernel
    exact h

/-- A value at each dart of the closed bigon, listed by crossings and positions. -/
def dartTable {α : Type} (d₀ : α) (l : List α) (d : bigonCode.Dart) : α :=
  l.getD (4 * d.1.val + (show Fin 4 from d.2).val) d₀

/-- The regions of the move into three circles: `true` the pair of pants. -/
def pantsLabel : PointLabelling (bigonMate flatState (bigonState true false)) BigonJoin Bool :=
  .ofReach (Sum.elim (fun _ => true)
      (Sum.elim (dartTable true [true, true, false, false, false, false, true, true])
        fun _ => true))
    (fun b : Bool => inr (inl (if b then dartAt 1 2 else dartAt 0 2))) moveJump 5
    (by decide +kernel)
    (fun p q h => by
      obtain ⟨u, d, hd, rfl, rfl⟩ := (bigonJoin_iff p q).1 h
      have e : ∀ d, OuterDart d →
          dartTable true [true, true, false, false, false, false, true, true] d = true := by
        decide +kernel
      exact (e d hd).symm)
    moveJump_spec (by decide +kernel) (by decide +kernel)

/-- The curves of that move. -/
def pantsCurve :
    PointLabelling (bigonMate flatState (bigonState true false)) (fun _ _ => False)
      (Option (Bool ⊕ Unit)) :=
  .ofReach (Sum.elim (fun _ => none)
      (Sum.elim (dartTable none [some (inl true), some (inl true), some (inl false),
        some (inl false), some (inl false), some (inl false), some (inr ()), some (inr ())])
        fun _ => none))
    (fun | none => inl (inr flatLoop) | some x => inr (inl (middleDart x))) id 4
    (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- That move has no seam. -/
theorem noEndMark (m : EndMark (flatCode.disorientedSmoothing flatRing.frame.toCode.2 flatState)
    (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState true false))) : False :=
  m.elim
    (Sum.elim (fun x => (Fin.cast numCrossings_flatRing x.1).elim0)
      fun x => (Fin.cast numCrossings_flatRing x.1).elim0)
    (Sum.elim (fun x => not_isDisoriented_middle x.1 x.2)
      fun x => not_isDisoriented_middle x.1 x.2)

/-- The move into the oriented state is the pair of pants beside a disc. -/
theorem moveSurface_middle
    (h : IsSeamPairing (stateMate (bigonMate flatState (bigonState true false)))) :
    (stateSurface h BigonJoin).IsHomeomorphic (pantsDisc.carry flatIso middleIso) := by
  refine stateSurface_isHomeomorphic_of_labels _ pantsLabel pantsCurve
    (fun | none => true | some x => x.elim id fun _ => true) (by decide +kernel)
    { toFun := fun z => (noEndMark z.1).elim
      invFun := PEmpty.elim
      left_inv := fun z => (noEndMark z.1).elim
      right_inv := fun z => z.elim }
    (fun m => (noEndMark m).elim) (by decide +kernel) (by decide +kernel)
    (fun z => (noEndMark z.1).elim) ?_ fun _ => rfl
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  decide +kernel

/-- The regions of the move into four marks: `none` the annulus. -/
def fourLabel :
    PointLabelling (bigonMate flatState (bigonState false true)) BigonJoin (Option Bool) :=
  .ofReach (Sum.elim (fun _ => none)
      (Sum.elim (dartTable none [none, none, some false, some true, some true, some false, none,
        none]) fun _ => none))
    (fun r => inr (inl (r.elim (dartAt 1 2) fun b => if b then dartAt 0 3 else dartAt 0 2)))
    moveJump 5 (by decide +kernel)
    (fun p q h => by
      obtain ⟨u, d, hd, rfl, rfl⟩ := (bigonJoin_iff p q).1 h
      have e : ∀ d, OuterDart d → dartTable none [none, none, some false, some true, some true,
          some false, none, none] d = none := by
        decide +kernel
      exact (e d hd).symm)
    moveJump_spec (by decide +kernel) (by decide +kernel)

/-- The curves of that move. -/
def fourCurve :
    PointLabelling (bigonMate flatState (bigonState false true)) (fun _ _ => False)
      (Option (Option Bool)) :=
  .ofReach (Sum.elim (fun _ => none)
      (Sum.elim (dartTable none [some none, some none, some (some false), some (some true),
        some (some true), some (some false), some none, some none]) fun _ => none))
    (fun
      | none => inl (inr flatLoop)
      | some r => inr (inl (r.elim (dartAt 0 0) fun b => if b then dartAt 0 3 else dartAt 0 2)))
    id 4 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- A seam of a pairing lies where its marks do. -/
theorem seamOf_eq {S T : DisorientedSmoothing} {mate : EndMark S T → EndMark S T}
    (h : IsSeamPairing mate) {Z : Type} (f : EndMark S T → Z) (hf : ∀ m, f (mate m) = f m)
    (m : EndMark S T) : f (h.seamOf m).1 = f m := by
  rcases (h.seamOf_eq_iff m _).1 rfl with e | e
  · exact congrArg f e.symm
  · conv_rhs => rw [e]
    exact (hf _).symm

/-- The marks of the move into four marks are those at the bigon. -/
theorem seamOf_intoFour
    (m : EndMark (flatCode.disorientedSmoothing flatRing.frame.toCode.2 flatState)
    (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState false true))) :
    (intoFour.carry flatIso fourIso).seamOf
        (stateMate (bigonMate flatState (bigonState false true)) m)
      = (intoFour.carry flatIso fourIso).seamOf m := by
  have h : ∀ y, (intoFour.carry flatIso fourIso).seamOf (Sum.map (flatCode.markEquiv _ flatState)
      (bigonCode.markEquiv _ (bigonState false true))
      (bigonMate flatState (bigonState false true) y))
      = (intoFour.carry flatIso fourIso).seamOf (Sum.map (flatCode.markEquiv _ flatState)
        (bigonCode.markEquiv _ (bigonState false true)) y) := by decide +kernel
  refine (h (endKey m)).trans (congrArg _ ?_)
  rcases m with m | m <;> simp [endKey]

/-- The seams of the move into four marks are named by their source. -/
def fourSeamEquiv :
    PairingSeam (flatCode.disorientedSmoothing flatRing.frame.toCode.2 flatState)
      (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState false true)) ≃ Bool where
  toFun z := (intoFour.carry flatIso fourIso).seamOf z.1
  invFun s := ⟨inr (inl (markCrossing s)), rfl⟩
  left_inv := by
    rintro ⟨(s | t) | (s | t), hm⟩
    all_goals first
      | exact absurd hm Bool.false_ne_true
      | exact (Fin.cast numCrossings_flatRing s.1).elim0
      | exact (Fin.cast numCrossings_flatRing t.1).elim0
      | exact Subtype.ext (congrArg (fun c => inr (inl c)) (markEquivBool.apply_symm_apply s))
  right_inv := by rintro (_ | _) <;> rfl

/-- The move against the directions is the flat circle into four marks. -/
theorem moveSurface_four
    (h : IsSeamPairing (stateMate (bigonMate flatState (bigonState false true)))) :
    (stateSurface h BigonJoin).IsHomeomorphic (intoFour.carry flatIso fourIso) := by
  refine stateSurface_isHomeomorphic_of_labels _ fourLabel fourCurve
    (fun | none => none | some r => r) (by decide +kernel) fourSeamEquiv
    (seamOf_eq h _ seamOf_intoFour) (by decide +kernel) (by decide +kernel) ?_ ?_ fun _ => rfl
  · intro z b
    obtain ⟨s, rfl⟩ := fourSeamEquiv.symm.surjective z
    revert s b
    decide +kernel
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  decide +kernel

/-- Labels for a saddle between states of the closed bigon: values on the outer circle at the
first crossing, inside the bigon and on the outer circle at the second. -/
def circleTable {α : Type} (x y z : α) (d : bigonCode.Dart) : α :=
  dartTable x [x, x, y, y, y, y, z, z] d

/-- The regions of the saddle out of the lowest state. -/
def lowLabel :
    PointLabelling (bigonCode.saddleMate bigonRing.frame.toCode.2 (bigonState false false)
    (bigonState true false)) SaddleJoin (Bool ⊕ Unit) :=
  .ofReach (Sum.elim (Sum.elim (circleTable (inl true) (inl false) (inr ())) fun _ => inl true)
      (Sum.elim (circleTable (inl true) (inl false) (inr ())) fun _ => inl true))
    (fun x => inl (inl (middleDart x))) Sum.swap 6 (by decide +kernel) (by decide +kernel)
    saddleJoin_swap (by decide +kernel) (by decide +kernel)

/-- The curves of that saddle. -/
def lowCurve :
    PointLabelling (bigonCode.saddleMate bigonRing.frame.toCode.2 (bigonState false false)
    (bigonState true false)) (fun _ _ => False) ((Bool ⊕ Unit) × Bool) :=
  .ofReach (Sum.elim
      (Sum.elim (circleTable (inl true, false) (inl false, false) (inr (), false))
        fun _ => (inl true, false))
      (Sum.elim (circleTable (inl true, true) (inl false, true) (inr (), true))
        fun _ => (inl true, true)))
    (fun x => if x.2 then inr (inl (middleDart x.1)) else inl (inl (middleDart x.1))) id 6
    (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The regions of the saddle into the highest state. -/
def highLabel :
    PointLabelling (bigonCode.saddleMate bigonRing.frame.toCode.2 (bigonState true false)
    (bigonState true true)) SaddleJoin (Bool ⊕ Unit) :=
  .ofReach (Sum.elim (Sum.elim (circleTable (inr ()) (inl false) (inl true)) fun _ => inl true)
      (Sum.elim (circleTable (inr ()) (inl false) (inl true)) fun _ => inl true))
    (fun x => inl (inl (middleDart (swapThree.circle x)))) Sum.swap 6 (by decide +kernel)
    (by decide +kernel) saddleJoin_swap (by decide +kernel) (by decide +kernel)

/-- The curves of that saddle. -/
def highCurve :
    PointLabelling (bigonCode.saddleMate bigonRing.frame.toCode.2 (bigonState true false)
    (bigonState true true)) (fun _ _ => False) ((Bool ⊕ Unit) × Bool) :=
  .ofReach (Sum.elim
      (Sum.elim (circleTable (inr (), false) (inl false, false) (inl true, false))
        fun _ => (inl true, false))
      (Sum.elim (circleTable (inr (), true) (inl false, true) (inl true, true))
        fun _ => (inl true, true)))
    (fun x => if x.2 then inr (inl (middleDart (swapThree.circle x.1)))
      else inl (inl (middleDart (swapThree.circle x.1)))) id 6
    (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The seam of the saddle out of the state with one mark. -/
def lowSeam : PairingSeam
      (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState false false))
      (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState true false)) :=
  ⟨inl (inr ⟨endCrossing false, isDisoriented_end false⟩), rfl⟩

/-- The saddle out of the lowest state splits off the middle circle. -/
theorem saddle_low :
    (bigonCode.saddleSurface bigonRing.frame.toCode.2 (bigonState false false)
      (bigonState true false)).IsHomeomorphic
      ((splitting.addCircles Unit).carry (endIso false) middleIso) := by
  have hone : ∀ z, z = lowSeam := by
    rintro ⟨(s | t) | (s | t), hm⟩
    all_goals first
      | exact absurd hm Bool.false_ne_true
      | exact (not_isDisoriented_middle s.1 s.2).elim
      | exact (not_isDisoriented_middle t.1 t.2).elim
      | exact Subtype.ext (congrArg (fun c => inl (inr c)) (eq_endCrossing false t))
  refine stateSurface_isHomeomorphic_of_labels _ lowLabel lowCurve
    Prod.fst (by decide +kernel)
    { toFun := fun _ => (), invFun := fun _ => lowSeam, left_inv := fun z => (hone z).symm
      right_inv := fun _ => rfl }
    (fun _ => rfl) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro z b
    obtain rfl := hone z
    show lowLabel.label _ =
      ((splitting.addCircles Unit).carry (endIso false) middleIso).regionOf
        (inr (inr ((), b)))
    revert b
    decide +kernel
  · intro r
    rw [Nat.card_eq_fintype_card]
    revert r
    decide +kernel
  · rintro (_ | _) <;> rfl

/-- The seam of the saddle into the state with one mark. -/
def highSeam : PairingSeam
      (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState true false))
      (bigonCode.disorientedSmoothing bigonRing.frame.toCode.2 (bigonState true true)) :=
  ⟨inr (inl ⟨endCrossing true, isDisoriented_end true⟩), rfl⟩

/-- The saddle into the highest state merges the middle circle with the other outer one. -/
theorem saddle_high :
    (bigonCode.saddleSurface bigonRing.frame.toCode.2 (bigonState true false)
      (bigonState true true)).IsHomeomorphic
        ((mergingOther true).carry middleIso (endIso true)) := by
  have hone : ∀ z, z = highSeam := by
    rintro ⟨(s | t) | (s | t), hm⟩
    all_goals first
      | exact absurd hm Bool.false_ne_true
      | exact (not_isDisoriented_middle s.1 s.2).elim
      | exact (not_isDisoriented_middle t.1 t.2).elim
      | exact Subtype.ext (congrArg (fun c => inr (inl c)) (eq_endCrossing true s))
  refine stateSurface_isHomeomorphic_of_labels _ highLabel highCurve
    Prod.fst (by decide +kernel)
    { toFun := fun _ => (), invFun := fun _ => highSeam, left_inv := fun z => (hone z).symm
      right_inv := fun _ => rfl }
    (fun _ => rfl) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · intro z b
    obtain rfl := hone z
    show highLabel.label _ =
      ((mergingOther true).carry middleIso (endIso true)).regionOf
        (inr (inr ((), b)))
    revert b
    decide +kernel
  · intro r
    rw [Nat.card_eq_fintype_card]
    revert r
    decide +kernel
  · rintro (_ | _) <;> rfl

/-- A state of the bigon is given by its values at the two crossings. -/
theorem eq_bigonState (t : Fin bigonRing.frame.numCrossings → Bool) :
    t = bigonState (t (crossing 0)) (t (crossing 1)) := by
  have h : ∀ c, c = crossing 0 ∨ c = crossing 1 := by decide +kernel
  funext c
  rcases h c with rfl | rfl <;> rfl

/-- The heights of the four states. -/
theorem stateHeight_bigonState (x y : Bool) :
    bigonCode.stateHeight bigonRing.frame.toCode.2 (bigonState x y) =
      (if x then 1 else 0) + (if y then 1 else 0) - 1 := by
  cases x <;> cases y <;> decide +kernel

/-- The closed strands stand at height zero. -/
theorem stateHeight_flatState (t : Fin flatRing.frame.numCrossings → Bool) :
    flatCode.stateHeight flatRing.frame.toCode.2 t = 0 :=
  Finset.sum_eq_zero fun c _ => (Fin.cast numCrossings_flatRing c).elim0

/-- The two states into which the move goes. -/
theorem isMixed_iff (t : Fin bigonRing.frame.numCrossings → Bool) :
    IsMixed t ↔ t = bigonState true false ∨ t = bigonState false true := by
  rw [eq_bigonState t]
  cases t (crossing 0) <;> cases t (crossing 1) <;> decide +kernel

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The differential between two states of the bigon. -/
abbrev edge (x y x' y' : Bool) :
    stateObject R ω bigonRing.frame (bigonState x y) ⟶
      stateObject R ω bigonRing.frame (bigonState x' y') :=
  bigonCode.edgeMap bigonRing.frame.toCode.2 R ω (bigonState x y) (bigonState x' y')

/-- An edge of the cube is a saddle with its sign. -/
theorem edge_eq (x y x' y' : Bool) (c : Fin bigonRing.frame.numCrossings)
    (hc : ∀ d, (bigonState x y d = false ∧
      bigonState x' y' = Function.update (bigonState x y) d true) ↔ d = c) :
    edge R ω x y x' y' =
      (((-1) ^ bigonCode.laterDisoriented bigonRing.frame.toCode.2 (bigonState x y) c : Rˣ) : R) •
        DisCob.ofSurface (bigonCode.saddleSurface bigonRing.frame.toCode.2 (bigonState x y)
          (bigonState x' y')) := by
  refine (Fintype.sum_eq_single c fun d hd => if_neg fun h => hd ((hc d).1 h)).trans
    ((if_pos ((hc c).2 rfl)).trans ?_)
  simp

/-- The surface of the move into a mixed state. -/
abbrev moveEntry (t : Fin bigonRing.frame.numCrossings → Bool) (h : IsMixed t) :
    stateObject R ω flatRing.frame flatState ⟶ stateObject R ω bigonRing.frame t :=
  DisCob.ofSurface (stateSurface (isSeamPairing_bigonMate flatState t h) BigonJoin)

/-- The entry along the directions. -/
abbrev middleEntry :
    stateObject R ω flatRing.frame flatState ⟶
      stateObject R ω bigonRing.frame (bigonState true false) :=
  moveEntry R ω _ ((isMixed_iff _).2 (.inl rfl))

/-- The entry against the directions. -/
abbrev fourEntry :
    stateObject R ω flatRing.frame flatState ⟶
      stateObject R ω bigonRing.frame (bigonState false true) :=
  moveEntry R ω _ ((isMixed_iff _).2 (.inr rfl))

/-- The two composites into the highest state cancel. -/
theorem entries_comp_edge :
    middleEntry R ω ≫ edge R ω true false true true +
      fourEntry R ω ≫ edge R ω false true true true = 0 := by
  have hs : bigonCode.laterDisoriented bigonRing.frame.toCode.2 (bigonState true false)
      (crossing 1) = 0 ∧ bigonCode.laterDisoriented bigonRing.frame.toCode.2 (bigonState false true)
      (crossing 0) = 1 := by decide +kernel
  rw [edge_eq R ω true false true true (crossing 1) (by decide +kernel),
    edge_eq R ω false true true true (crossing 0) (by decide +kernel), hs.1, hs.2, pow_zero,
    pow_one, Units.val_one, Units.val_neg, Units.val_one, Linear.comp_smul, Linear.comp_smul,
    one_smul, neg_smul, one_smul, add_neg_eq_zero]
  exact (DisCob.ofCobordism_comp (DisorientedCobordism.mk _) (DisorientedCobordism.mk _)).trans
    ((congrArg DisCob.ofCobordism (Quotient.sound (isHomeomorphic_bigon _ _) :
      DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
      (DisCob.ofCobordism_comp (DisorientedCobordism.mk _) (DisorientedCobordism.mk _)).symm)

/-- The square of the bigon squares to zero. -/
theorem edge_comp_edge :
    edge R ω false false true false ≫ edge R ω true false true true +
      edge R ω false false false true ≫ edge R ω false true true true = 0 := by
  let lo : bigonCode.StateLayer bigonRing.frame.toCode.2 (-1) :=
    ⟨bigonState false false, stateHeight_bigonState false false⟩
  let md : bigonCode.StateLayer bigonRing.frame.toCode.2 (-1 + 1) :=
    ⟨bigonState true false, stateHeight_bigonState true false⟩
  let fo : bigonCode.StateLayer bigonRing.frame.toCode.2 (-1 + 1) :=
    ⟨bigonState false true, stateHeight_bigonState false true⟩
  let hi : bigonCode.StateLayer bigonRing.frame.toCode.2 (-1 + 1 + 1) :=
    ⟨bigonState true true, stateHeight_bigonState true true⟩
  have h := congrFun (congrFun
    (bigonCode.cubeDifferential_comp bigonRing.frame.toCode.2 R ω (-1)) lo) hi
  rw [Mat_.comp_apply] at h
  have hne : md ≠ fo := fun e => absurd (congrArg Subtype.val e)
    (by decide +kernel : bigonState true false ≠ bigonState false true)
  refine Eq.trans ?_ h
  refine Eq.symm (Fintype.sum_eq_add md fo hne ?_)
  rintro t ⟨h₁, h₂⟩
  exfalso
  have e := eq_bigonState t.1
  have ht := t.2
  rw [e, stateHeight_bigonState] at ht
  cases hx : t.1 (crossing 0) <;> cases hy : t.1 (crossing 1) <;> rw [hx, hy] at e ht
  · simp at ht
  · exact h₂ (Subtype.ext e)
  · exact h₁ (Subtype.ext e)
  · simp at ht

/-- The entry along the directions, between the circles. -/
theorem middleEntry_eq :
    middleEntry R ω = flatIso.toIso.inv ≫ DisCob.ofSurface pantsDisc ≫ middleIso.toIso.hom :=
  (congrArg DisCob.ofCobordism (Quotient.sound (moveSurface_middle _) :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _)

/-- The entry against the directions, between the circles. -/
theorem fourEntry_eq :
    fourEntry R ω = flatIso.toIso.inv ≫ DisCob.ofSurface intoFour ≫ fourIso.toIso.hom :=
  (congrArg DisCob.ofCobordism (Quotient.sound (moveSurface_four _) :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _)

/-- The sign of an edge out of the given state at the given crossing. -/
abbrev edgeSign (x y : Bool) (c : Fin 2) : Rˣ :=
  (-1) ^ bigonCode.laterDisoriented bigonRing.frame.toCode.2 (bigonState x y) (crossing c)

/-- The edge out of the lowest state, between the circles. -/
theorem edge_low :
    edge R ω false false true false = (endIso false).toIso.inv ≫
      ((edgeSign R false false 0 : R) • DisCob.ofSurface (splitting.addCircles Unit)) ≫
        middleIso.toIso.hom := by
  rw [edge_eq R ω false false true false (crossing 0) (by decide +kernel), Linear.smul_comp,
    Linear.comp_smul]
  exact congrArg (_ • ·) ((congrArg DisCob.ofCobordism (Quotient.sound saddle_low :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _))

/-- The edge into the highest state, between the circles. -/
theorem edge_high :
    edge R ω true false true true = middleIso.toIso.inv ≫
      ((edgeSign R true false 1 : R) • DisCob.ofSurface (mergingOther true)) ≫
        (endIso true).toIso.hom := by
  rw [edge_eq R ω true false true true (crossing 1) (by decide +kernel), Linear.smul_comp,
    Linear.comp_smul]
  exact congrArg (_ • ·) ((congrArg DisCob.ofCobordism (Quotient.sound saddle_high :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _))

/-- The middle height of the bigon is the flat circle up to the two outer heights. -/
theorem exists_components :
    ∃ (H₀ : stateObject R ω bigonRing.frame (bigonState true false) ⟶
        stateObject R ω bigonRing.frame (bigonState false false))
      (H₁ : stateObject R ω bigonRing.frame (bigonState true true) ⟶
        stateObject R ω bigonRing.frame (bigonState true false))
      (G : stateObject R ω bigonRing.frame (bigonState true false) ⟶
        stateObject R ω flatRing.frame flatState)
      (L : stateObject R ω bigonRing.frame (bigonState false true) ⟶
        stateObject R ω flatRing.frame flatState),
      let a := edge R ω false false true false
      let b := edge R ω false false false true
      let c := edge R ω true false true true
      let e := edge R ω false true true true
      let i := middleEntry R ω
      let j := fourEntry R ω
      a ≫ H₀ = 𝟙 _ ∧ H₁ ≫ c = 𝟙 _ ∧ i ≫ G + j ≫ L = 𝟙 _ ∧ a ≫ G + b ≫ L = 0 ∧
        G ≫ i + (H₀ ≫ a + c ≫ H₁) = 𝟙 _ ∧ G ≫ j + H₀ ≫ b = 0 ∧ L ≫ i + e ≫ H₁ = 0 ∧
        L ≫ j = 𝟙 _ := by
  let u := (endIso false).toIso (R := R) (ω := ω)
  let u' := (endIso true).toIso (R := R) (ω := ω)
  let v := middleIso.toIso (R := R) (ω := ω)
  let w := fourIso.toIso (R := R) (ω := ω)
  let o := flatIso.toIso (R := R) (ω := ω)
  obtain ⟨h₀, h₁, g, l, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ :=
    exists_homotopy true (edgeSign R false false 0) (edgeSign R true false 1) 1
      (b := u.hom ≫ edge R ω false false false true ≫ w.inv)
      (e := w.hom ≫ edge R ω false true true true ≫ u'.inv)
      (by
        have h := congrArg (fun z => u.hom ≫ z ≫ u'.inv) (edge_comp_edge R ω)
        simpa only [edge_low, edge_high, u, u', w, Preadditive.comp_add, Preadditive.add_comp,
          Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
          Category.comp_id, Limits.zero_comp, Limits.comp_zero] using h)
      (by
        have h := congrArg (fun z => o.hom ≫ z ≫ u'.inv) (entries_comp_edge R ω)
        simpa only [middleEntry_eq, fourEntry_eq, edge_high, o, u', w, Units.val_one, one_smul,
          Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Iso.hom_inv_id_assoc,
          Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id, Limits.zero_comp,
          Limits.comp_zero] using h)
  refine ⟨v.inv ≫ h₀ ≫ u.hom, u'.inv ≫ h₁ ≫ v.hom, v.inv ≫ g ≫ o.hom, w.inv ≫ l ≫ o.hom, ?_⟩
  simp only [Units.val_one, one_smul] at r₃ r₆ r₈
  simp only [Category.assoc] at r₄ r₆ r₇
  have conj : ∀ {A A' B B' : DisCob R ω} (α : A ≅ A') (β : B ≅ B') {x y : A ⟶ B}, x = y →
      α.inv ≫ x ≫ β.hom = α.inv ≫ y ≫ β.hom := fun _ _ _ _ h => by rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := conj u u r₁
    simpa only [edge_low, u, v, Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp,
      Iso.inv_hom_id] using h
  · have h := conj u' u' r₂
    simpa only [edge_high, u', v, Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp,
      Iso.inv_hom_id] using h
  · have h := conj o o r₃
    simpa only [middleEntry_eq, fourEntry_eq, o, v, w, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp, Iso.inv_hom_id] using h
  · have h := conj u o r₄
    simpa only [edge_low, o, u, v, w, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Limits.zero_comp, Limits.comp_zero] using h
  · have h := conj v v r₅
    simpa only [edge_low, edge_high, middleEntry_eq, o, u, u', v, Preadditive.add_comp,
      Preadditive.comp_add, Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp,
      Iso.inv_hom_id] using h
  · have h := conj v w r₆
    simpa only [fourEntry_eq, o, u, v, w, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id, Limits.zero_comp,
      Limits.comp_zero] using h
  · have h := conj w v r₇
    simpa only [middleEntry_eq, o, u', v, w, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Limits.zero_comp,
      Limits.comp_zero] using h
  · have h := conj w w r₈
    simpa only [fourEntry_eq, o, w, Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp,
      Iso.inv_hom_id] using h

/-- The two middle states differ. -/
theorem middle_ne_four : bigonState true false ≠ bigonState false true := by decide +kernel

/-- The entries of the move: the two surfaces into the middle height. -/
abbrev moveMatrix (s : Fin flatRing.frame.numCrossings → Bool)
    (t : Fin bigonRing.frame.numCrossings → Bool) :
    stateObject R ω flatRing.frame s ⟶ stateObject R ω bigonRing.frame t :=
  single (middleEntry R ω) s t + single (fourEntry R ω) s t

/-- The entries into the two middle states. -/
theorem moveMatrix_middle :
    moveMatrix R ω flatState (bigonState true false) = middleEntry R ω ∧
      moveMatrix R ω flatState (bigonState false true) = fourEntry R ω := by
  constructor <;> unfold moveMatrix
  · rw [single_self, single_of_not (f := fourEntry R ω) fun h => middle_ne_four h.2.symm]
    exact add_zero _
  · rw [single_self, single_of_not (f := middleEntry R ω) fun h => middle_ne_four h.2]
    exact zero_add _

/-- The move goes to no other state. -/
theorem moveMatrix_of_not {s : Fin flatRing.frame.numCrossings → Bool}
    {t : Fin bigonRing.frame.numCrossings → Bool} (h : ¬ IsMixed t) : moveMatrix R ω s t = 0 := by
  unfold moveMatrix
  rw [single_of_not (f := middleEntry R ω) fun e => h ((isMixed_iff t).2 (.inl e.2.symm)),
    single_of_not (f := fourEntry R ω) fun e => h ((isMixed_iff t).2 (.inr e.2.symm))]
  exact add_zero _

/-- The bigon closed up to a circle is the flat circle up to homotopy, by the move. -/
theorem exists_homotopyEquiv :
    ∃ e : HomotopyEquiv (recordComplex R ω bigonRing.frame) (recordComplex R ω flatRing.frame),
      ∀ s t, chainEntry e.inv s t = moveMatrix R ω s t := by
  obtain ⟨H₀, H₁, G, L, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ := exists_components R ω
  refine exists_homotopyEquiv_of_square eq_flatState stateHeight_flatState (fun t => ?_)
    (stateHeight_bigonState false false) (stateHeight_bigonState true false)
    (stateHeight_bigonState false true) (stateHeight_bigonState true true) middle_ne_four
    (middleEntry R ω) (fourEntry R ω) G L H₀ H₁ (entries_comp_edge R ω) r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈
  rw [eq_bigonState t]
  cases t (crossing 0) <;> cases t (crossing 1)
  exacts [.inl rfl, .inr (.inr (.inl rfl)), .inr (.inl rfl), .inr (.inr (.inr rfl))]

variable {R ω}

/-- The coefficient of either entry is one. -/
theorem bigonCoeff_eq_one (w : (OrientedTangleDiagram.bigon true false).State) :
    bigonCoeff R true false w = 1 :=
  (bigonCoeff_eq_ite _ _ _).trans (if_neg fun h => absurd h.1 (by decide +kernel))

/-- Into a mixed state the entry of the move is the surface of the move. -/
theorem moveMatrix_mixed {t : Fin bigonRing.frame.numCrossings → Bool} (h : IsMixed t) :
    moveMatrix R ω flatState t = moveEntry R ω t h := by
  rcases (isMixed_iff t).1 h with rfl | rfl
  exacts [(moveMatrix_middle R ω).1, (moveMatrix_middle R ω).2]

variable (R ω)

/-- **Lemma A.4 on a bigon closed up to a circle**: the map that adds the bigon to the flat circle
is the inverse of a homotopy equivalence, over every ring and for every `ω`. -/
theorem exists_isBigonMap :
    ∃ e : HomotopyEquiv (recordComplex R ω bigonRing.frame) (recordComplex R ω flatRing.frame),
      IsBigonMap (D := ring true) (T := noPieces) (J := flatRing.region) (ν := flatRing.seam)
        (hJ := flatRing.isRegionGluing) (J' := bigonRing.region) (ν' := bigonRing.seam)
        (hJ' := bigonRing.isRegionGluing) true false e.inv := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv R ω
  refine ⟨e, fun s t => ?_⟩
  obtain rfl := eq_flatState s
  by_cases ht : IsMixed t
  · refine .inl ⟨⟨fun z => z.1.elim0, ht⟩, _, ⟨isSeamPairing_bigonMate flatState t ht, rfl⟩, ?_⟩
    refine Eq.trans ?_ ((congrArg (· • _) (bigonCoeff_eq_one _)).trans (one_smul _ _)).symm
    exact (he _ _).trans (moveMatrix_mixed ht)
  · exact .inr ⟨fun h => ht h.2, (he _ _).trans (moveMatrix_of_not R ω ht)⟩

end ClarkMorrisonWalker.BigonRing

end
