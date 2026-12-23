/-
The bigon of equal directions closed up to two circles is a homotopy equivalence.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.BandRing
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.SquareEquivalence
import Canon.Lemmas.ClarkMorrisonWalker.BandPictures
import Canon.Lemmas.ClarkMorrisonWalker.BigonAllowed

/-!
# A bigon of one direction closed up to two circles

The smoothings and saddles of the closed bigon `bigonBand` are those of `BandPictures`, so the
map that adds this bigon to the two flat circles is a homotopy inverse: Lemma A.4 of Clark,
Morrison and Walker for equal directions, on a closed example, over every ring and for every `ω`.

## Main results

* `ClarkMorrisonWalker.BandRing.exists_isBigonMap`.
-/

noncomputable section

namespace ClarkMorrisonWalker.BandRing

open CategoryTheory Sum BarNatan BarNatan.MovieSanity Diagram.PD MoveOneTwoSanity BandPictures
open CurlPictures (two marked)
open CurlRemoval (single single_self single_of_not)

set_option synthInstance.maxSize 32768
set_option backward.isDefEq.respectTransparency false

variable {S S' T T' : DisorientedSmoothing} {Y : DisorientedSurface S T} {σ : SmoothingIso S S'}
  {τ : SmoothingIso T T'}

local instance [Fintype Y.Region] : Fintype (Y.carry σ τ).Region :=
  inferInstanceAs (Fintype Y.Region)

local instance [DecidableEq Y.Region] : DecidableEq (Y.carry σ τ).Region :=
  inferInstanceAs (DecidableEq Y.Region)

local instance [DecidableEq Y.Seam] : DecidableEq (Y.carry σ τ).Seam :=
  inferInstanceAs (DecidableEq Y.Seam)

local instance {σ : SmoothingIso two S'} {τ : SmoothingIso two T'} :
    DecidableEq ((DisorientedSurface.product two).carry σ τ).Region :=
  inferInstanceAs (DecidableEq (Bool ⊕ PEmpty × Bool))

local instance {σ : SmoothingIso two S'} {τ : SmoothingIso two T'} :
    Fintype ((DisorientedSurface.product two).carry σ τ).Region :=
  inferInstanceAs (Fintype (Bool ⊕ PEmpty × Bool))

/-- A crossing of the bigon. -/
abbrev crossing (c : Fin 2) : Fin bigonBand.frame.numCrossings := Fin.cast (by decide +kernel) c

/-- The closed strands have no crossing. -/
theorem numCrossings_flatBand : flatBand.frame.numCrossings = 0 := by decide +kernel

/-- The closed strands have one state. -/
theorem eq_bandFlatState (t : Fin flatBand.frame.numCrossings → Bool) : t = bandFlatState :=
  funext fun c => (Fin.cast numCrossings_flatBand c).elim0

/-- A strand by a boolean. -/
abbrev strandLoop (b : Bool) : Fin bandFlatCode.loops := bandLoop (if b then 1 else 0)

/-- Whether a circle of the closed strands is that of the second strand. -/
abbrev isSecond (u : Fin bandFlatCode.loops) : Bool := decide (strandOf u = 1)

/-- The smoothing of the closed strands is two circles. -/
def flatIso : SmoothingIso two
    (bandFlatCode.disorientedSmoothing flatBand.frame.toCode.2 bandFlatState) where
  circle :=
    { toFun := fun b => ⟨bandFlatCode.loopCircle bandFlatState (strandLoop b),
        fun d => (Fin.cast numCrossings_flatBand d.1).elim0⟩
      invFun := fun C =>
        decide (bandFlatCode.loopCircle bandFlatState (strandLoop true) = C.1)
      left_inv := by
        have h : ∀ b : Bool, decide (bandFlatCode.loopCircle bandFlatState (strandLoop true) =
            bandFlatCode.loopCircle bandFlatState (strandLoop b)) = b := by decide +kernel
        exact h
      right_inv := by
        have h : ∀ C : bandFlatCode.UnmarkedCircle flatBand.frame.toCode.2 bandFlatState,
            bandFlatCode.loopCircle bandFlatState (strandLoop
              (decide (bandFlatCode.loopCircle bandFlatState (strandLoop true) = C.1))) = C.1 := by
          decide +kernel
        exact fun C => Subtype.ext (h C) }
  source :=
    { toFun := PEmpty.elim
      invFun := fun c => (Fin.cast numCrossings_flatBand c.1).elim0
      left_inv := fun c => c.elim
      right_inv := fun c => (Fin.cast numCrossings_flatBand c.1).elim0 }
  sink :=
    { toFun := PEmpty.elim
      invFun := fun c => (Fin.cast numCrossings_flatBand c.1).elim0
      left_inv := fun c => c.elim
      right_inv := fun c => (Fin.cast numCrossings_flatBand c.1).elim0 }
  interval_source s := s.elim

/-- The resolution along the directions has no mark. -/
theorem not_isDisoriented_oriented :
    ∀ c, ¬ IsDisoriented bigonBand.frame (bandState false true) c := by decide +kernel

/-- The smoothing along the directions is two circles. -/
def orientedIso : SmoothingIso two
    (bandCode.disorientedSmoothing bigonBand.frame.toCode.2 (bandState false true)) where
  circle :=
    { toFun := fun b : Bool => ⟨bandCode.dartCircle (bandState false true)
          (bandDart 0 (if b then 1 else 0)),
        fun d hd => (not_isDisoriented_oriented d.1 hd).elim⟩
      invFun := fun C =>
        decide (bandCode.dartCircle (bandState false true) (bandDart 0 1) = C.1)
      left_inv := by
        have h : ∀ b : Bool, decide (bandCode.dartCircle (bandState false true) (bandDart 0 1) =
            bandCode.dartCircle (bandState false true) (bandDart 0 (if b then 1 else 0))) = b := by
          decide +kernel
        exact h
      right_inv := by
        have h : ∀ C : bandCode.UnmarkedCircle bigonBand.frame.toCode.2 (bandState false true),
            bandCode.dartCircle (bandState false true) (bandDart 0
              (if decide (bandCode.dartCircle (bandState false true) (bandDart 0 1) = C.1)
              then 1 else 0)) = C.1 := by decide +kernel
        exact fun C => Subtype.ext (h C) }
  source :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisoriented_oriented c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisoriented_oriented c.1 c.2).elim }
  sink :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisoriented_oriented c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisoriented_oriented c.1 c.2).elim }
  interval_source s := s.elim

/-- Against the directions both crossings are marks. -/
def markCrossing (s : Bool) :
    {c // bandCode.IsDisorientedAt bigonBand.frame.toCode.2 (bandState true false) c} :=
  ⟨crossing (if s then 1 else 0), by
    have h : ∀ s : Bool, IsDisoriented bigonBand.frame (bandState true false)
        (crossing (if s then 1 else 0)) := by decide +kernel
    exact h s⟩

/-- The crossings are named by booleans. -/
def markEquivBool :
    Bool ≃ {c // bandCode.IsDisorientedAt bigonBand.frame.toCode.2 (bandState true false) c} where
  toFun := markCrossing
  invFun c := decide (c.1.val = 1)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    have h : ∀ c, crossing (if decide (c.val = 1) then 1 else 0) = c := by decide +kernel
    exact fun c => Subtype.ext (h c.1)

/-- The smoothing against the directions is two marked circles. -/
def twoMarkedIso : SmoothingIso twoMarked
    (bandCode.disorientedSmoothing bigonBand.frame.toCode.2 (bandState true false)) where
  circle :=
    { toFun := PEmpty.elim
      invFun := fun C => False.elim (by
        have h : ∀ C : bandCode.UnmarkedCircle bigonBand.frame.toCode.2 (bandState true false),
            False := by decide +kernel
        exact h C)
      left_inv := fun c => c.elim
      right_inv := fun C => False.elim (by
        have h : ∀ C : bandCode.UnmarkedCircle bigonBand.frame.toCode.2 (bandState true false),
            False := by decide +kernel
        exact h C) }
  source := markEquivBool
  sink := Equiv.boolNot.trans markEquivBool
  interval_source := by
    have h : ∀ s b : Bool, bandCode.stateInterval bigonBand.frame.toCode.2 (bandState true false)
        (markCrossing s, b) = (markCrossing (!s), b) := by decide +kernel
    exact h

/-- The crossing marked where both choices are `x`. -/
abbrev endCrossing (x : Bool) : Fin bigonBand.frame.numCrossings := crossing (if x then 0 else 1)

/-- The crossing of an end state is against the directions. -/
theorem isDisoriented_end (x : Bool) :
    IsDisoriented bigonBand.frame (bandState x x) (endCrossing x) := by
  cases x <;> decide +kernel

/-- It is the only one. -/
theorem eq_endCrossing (x : Bool)
    (c : {c // bandCode.IsDisorientedAt bigonBand.frame.toCode.2 (bandState x x) c}) :
    c = ⟨endCrossing x, isDisoriented_end x⟩ := by
  have h : ∀ x, ∀ c, IsDisoriented bigonBand.frame (bandState x x) c → c = endCrossing x := by
    decide +kernel
  exact Subtype.ext (h x c.1 c.2)

/-- An end state has no circle without marks. -/
theorem not_unmarkedCircle_end (x : Bool)
    (C : bandCode.UnmarkedCircle bigonBand.frame.toCode.2 (bandState x x)) : False := by
  have h : ∀ x, ∀ C : bandCode.UnmarkedCircle bigonBand.frame.toCode.2 (bandState x x), False := by
    decide +kernel
  exact h x C

/-- The lowest and the highest smoothing are one marked circle. -/
def endIso (x : Bool) : SmoothingIso marked
    (bandCode.disorientedSmoothing bigonBand.frame.toCode.2 (bandState x x)) where
  circle :=
    { toFun := PEmpty.elim
      invFun := fun C => (not_unmarkedCircle_end x C).elim
      left_inv := fun c => c.elim
      right_inv := fun C => (not_unmarkedCircle_end x C).elim }
  source := ⟨fun _ => ⟨endCrossing x, isDisoriented_end x⟩, fun _ => (), fun _ => rfl,
    fun c => (eq_endCrossing x c).symm⟩
  sink := ⟨fun _ => ⟨endCrossing x, isDisoriented_end x⟩, fun _ => (), fun _ => rfl,
    fun c => (eq_endCrossing x c).symm⟩
  interval_source _ b := by
    refine Prod.ext (eq_endCrossing x _) ?_
    have h : ∀ x, ∀ y, (bandCode.stateInterval bigonBand.frame.toCode.2 (bandState x x) y).2 =
        y.2 := by decide +kernel
    exact h x (⟨endCrossing x, isDisoriented_end x⟩, b)

/-- A value at each dart of the closed bigon, listed by crossings and positions. -/
def dartTable {α : Type} (d₀ : α) (l : List α) (d : bandCode.Dart) : α :=
  l.getD (4 * d.1.val + (show Fin 4 from d.2).val) d₀

/-- The names of the darts by the strand on which their arcs lie. -/
def strandTable (d : bandCode.Dart) : Bool :=
  dartTable false [false, true, true, false, false, true, true, false] d

/-- The outer arcs lie on their strands. -/
theorem strandTable_outer : ∀ u d, BandOuter u d → strandTable d = decide (u = 1) := by
  decide +kernel

/-- The values at the darts of the move against the directions. -/
def markTable (d : bandCode.Dart) : Bool × Bool :=
  dartTable (true, true) [(true, false), (true, true), (false, true), (false, false),
    (false, false), (false, true), (true, true), (true, false)] d

/-- The regions of the move into two marked circles. -/
def markLabel :
    PointLabelling (bandMate bandFlatState (bandState true false)) BandJoin (Bool × Bool) :=
  .ofReach (Sum.elim (Sum.elim (fun _ => (true, true)) fun u => (true, isSecond u))
      (Sum.elim markTable fun _ => (true, true)))
    (fun x => if x.1 then inl (inr (strandLoop x.2))
      else inr (inl (bandDart 0 (if x.2 then 2 else 3))))
    bandJump 6 (by decide +kernel)
    (fun p q h => by
      obtain ⟨u, d, hd, rfl, rfl⟩ := (bandJoin_iff p q).1 h
      have e : ∀ u d, BandOuter u d → markTable d = (true, isSecond (bandLoop u)) := by
        decide +kernel
      exact (e u d hd).symm)
    bandJump_spec (by decide +kernel) (by decide +kernel)

/-- The curves of that move. -/
def markCurve :
    PointLabelling (bandMate bandFlatState (bandState true false)) (fun _ _ => False)
      (Bool ⊕ Bool × Bool) :=
  .ofReach (Sum.elim (Sum.elim (fun _ => inl true) fun u => inl (isSecond u))
      (Sum.elim (fun d => inr (markTable d)) fun _ => inl true))
    (fun
      | inl b => inl (inr (strandLoop b))
      | inr x => inr (inl (bandDart 0 (if x.1 then (if x.2 then 1 else 0)
          else (if x.2 then 2 else 3)))))
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The regions of the move along the directions. -/
def orientedLabel :
    PointLabelling (bandMate bandFlatState (bandState false true)) BandJoin
      (Bool ⊕ PEmpty × Bool) :=
  .ofReach (Sum.elim (Sum.elim (fun _ => inl false) fun u => inl (isSecond u))
      (Sum.elim (fun d => inl (strandTable d)) fun _ => inl false))
    (fun r => r.elim (fun b => inl (inr (strandLoop b))) fun x => x.1.elim)
    bandJump 6 (by decide +kernel)
    (fun p q h => by
      obtain ⟨u, d, hd, rfl, rfl⟩ := (bandJoin_iff p q).1 h
      have e : ∀ u : Fin 2, isSecond (bandLoop u) = decide (u = 1) := by decide +kernel
      exact congrArg inl ((e u).trans (strandTable_outer u d hd).symm))
    bandJump_spec (by decide +kernel) (by decide +kernel)

/-- The curves of that move: the circle and whether it is at the bigon. -/
def orientedCurve :
    PointLabelling (bandMate bandFlatState (bandState false true)) (fun _ _ => False)
      (Bool × Bool) :=
  .ofReach (Sum.elim (Sum.elim (fun _ => (false, false)) fun u => (isSecond u, false))
      (Sum.elim (fun d => (strandTable d, true)) fun _ => (false, false)))
    (fun x => if x.2 then inr (inl (bandDart 0 (if x.1 then 1 else 0)))
      else inl (inr (strandLoop x.1)))
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The saddle between two states. -/
abbrev edgeMate (x y x' y' : Bool) :=
  bandCode.saddleMate bigonBand.frame.toCode.2 (bandState x y) (bandState x' y')

/-- The regions of the saddle out of the lowest state. -/
def lowLabel : PointLabelling (edgeMate false false true false) BandSaddleJoin Bool :=
  .ofReach (Sum.elim (Sum.elim strandTable fun _ => false) (Sum.elim strandTable fun _ => false))
    (fun b => inl (inl (bandDart 0 (if b then 1 else 0)))) Sum.swap 8 (by decide +kernel)
    (by decide +kernel) bandSaddleJoin_swap (by decide +kernel) (by decide +kernel)

/-- The curves of that saddle. -/
def lowCurve : PointLabelling (edgeMate false false true false) (fun _ _ => False) Bool :=
  .ofReach (Sum.elim (Sum.elim strandTable fun _ => false) (Sum.elim strandTable fun _ => false))
    (fun b => inl (inl (bandDart 0 (if b then 1 else 0)))) id 8 (by decide +kernel)
    (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle into the highest state. -/
def highLabel : PointLabelling (edgeMate true false true true) BandSaddleJoin Bool :=
  .ofReach (Sum.elim (Sum.elim strandTable fun _ => false) (Sum.elim strandTable fun _ => false))
    (fun b => inl (inl (bandDart 0 (if b then 1 else 0)))) Sum.swap 8 (by decide +kernel)
    (by decide +kernel) bandSaddleJoin_swap (by decide +kernel) (by decide +kernel)

/-- The curves of that saddle. -/
def highCurve : PointLabelling (edgeMate true false true true) (fun _ _ => False) Bool :=
  .ofReach (Sum.elim (Sum.elim strandTable fun _ => false) (Sum.elim strandTable fun _ => false))
    (fun b => inl (inl (bandDart 0 (if b then 1 else 0)))) id 8 (by decide +kernel)
    (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel) (by decide +kernel)

/-- A naming of the seams at the marks is that of the seams. -/
theorem seamOf_name {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State}
    {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (stateMate mate)) {Z : Type}
    (f : EndMark (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s') → Z)
    (hf : ∀ y, f (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') (mate y)) =
      f (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') y))
    (m : EndMark (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s')) :
    f (h.seamOf m).1 = f m := by
  have hm : ∀ m, f (stateMate mate m) = f m := fun m => by
    refine (hf (endKey m)).trans (congrArg _ ?_)
    rcases m with m | m <;> simp [endKey]
  rcases (h.seamOf_eq_iff m _).1 rfl with e | e
  · exact congrArg f e.symm
  · conv_rhs => rw [e]
    exact (hm _).symm

/-- The seams of the move against the directions are named by their source. -/
def markSeamEquiv :
    PairingSeam (bandFlatCode.disorientedSmoothing flatBand.frame.toCode.2 bandFlatState)
      (bandCode.disorientedSmoothing bigonBand.frame.toCode.2 (bandState true false)) ≃ Bool where
  toFun z := (mergeBorn.carry flatIso twoMarkedIso).seamOf z.1
  invFun s := ⟨inr (inl (markCrossing s)), rfl⟩
  left_inv := by
    rintro ⟨(s | t) | (s | t), hm⟩
    all_goals first
      | exact absurd hm Bool.false_ne_true
      | exact (Fin.cast numCrossings_flatBand s.1).elim0
      | exact (Fin.cast numCrossings_flatBand t.1).elim0
      | exact Subtype.ext (congrArg (fun c => inr (inl c)) (markEquivBool.apply_symm_apply s))
  right_inv := by rintro (_ | _) <;> rfl

/-- The move against the directions merges the circles and gives birth to a marked one. -/
theorem moveSurface_mark
    (h : IsSeamPairing (stateMate (bandMate bandFlatState (bandState true false)))) :
    (stateSurface h BandJoin).IsHomeomorphic (mergeBorn.carry flatIso twoMarkedIso) := by
  refine stateSurface_isHomeomorphic_of_labels _ markLabel markCurve
    (Sum.elim (fun c => (true, c)) id) (by decide +kernel) markSeamEquiv
    (seamOf_name h (mergeBorn.carry flatIso twoMarkedIso).seamOf (by decide +kernel))
    (by decide +kernel) (by decide +kernel) ?_ ?_ fun _ => rfl
  · intro z b
    obtain ⟨s, rfl⟩ := markSeamEquiv.symm.surjective z
    revert s b
    decide +kernel
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  decide +kernel

/-- The move along the directions has no seam. -/
theorem noEndMark
    (m : EndMark (bandFlatCode.disorientedSmoothing flatBand.frame.toCode.2 bandFlatState)
    (bandCode.disorientedSmoothing bigonBand.frame.toCode.2 (bandState false true))) : False :=
  m.elim
    (Sum.elim (fun x => (Fin.cast numCrossings_flatBand x.1).elim0)
      fun x => (Fin.cast numCrossings_flatBand x.1).elim0)
    (Sum.elim (fun x => not_isDisoriented_oriented x.1 x.2)
      fun x => not_isDisoriented_oriented x.1 x.2)

/-- The move along the directions is a product. -/
theorem moveSurface_oriented
    (h : IsSeamPairing (stateMate (bandMate bandFlatState (bandState false true)))) :
    (stateSurface h BandJoin).IsHomeomorphic
      ((DisorientedSurface.product two).carry flatIso orientedIso) := by
  refine stateSurface_isHomeomorphic_of_labels _ orientedLabel orientedCurve
    (fun x : Bool × Bool => (inl x.1 : Bool ⊕ PEmpty × Bool)) (by decide +kernel)
    { toFun := fun z => (noEndMark z.1).elim
      invFun := fun z => z.elim PEmpty.elim PEmpty.elim
      left_inv := fun z => (noEndMark z.1).elim
      right_inv := fun z => z.elim (fun z => z.elim) fun z => z.elim }
    (fun m => (noEndMark m).elim) (by decide +kernel) (by decide +kernel)
    (fun z => (noEndMark z.1).elim) ?_ fun _ => rfl
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  decide +kernel

/-- The seams of the saddle out of the lowest state. -/
def lowSeamEquiv :
    PairingSeam (bandCode.disorientedSmoothing bigonBand.frame.toCode.2 (bandState false false))
      (bandCode.disorientedSmoothing bigonBand.frame.toCode.2 (bandState true false)) ≃
      Option Bool where
  toFun z := (bandSplit.carry (endIso false) twoMarkedIso).seamOf z.1
  invFun
    | none => ⟨inr (inl (markCrossing false)), rfl⟩
    | some true => ⟨inr (inl (markCrossing true)), rfl⟩
    | some false => ⟨inl (inr ⟨endCrossing false, isDisoriented_end false⟩), rfl⟩
  left_inv := by
    rintro ⟨(s | t) | (s | t), hm⟩
    · exact absurd hm Bool.false_ne_true
    · obtain rfl := eq_endCrossing false t
      rfl
    · obtain ⟨b, rfl⟩ := markEquivBool.surjective s
      cases b <;> rfl
    · exact absurd hm Bool.false_ne_true
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- The saddle out of the lowest state splits the marked circle. -/
theorem saddle_low :
    (bandCode.saddleSurface bigonBand.frame.toCode.2 (bandState false false)
      (bandState true false)).IsHomeomorphic (bandSplit.carry (endIso false) twoMarkedIso) := by
  refine stateSurface_isHomeomorphic_of_labels _ lowLabel lowCurve id (by decide +kernel)
    lowSeamEquiv
    (seamOf_name (bandCode.isSeamPairing_saddleMate bigonBand.frame.toCode.2 (bandState false false)
      (bandState true false)) (bandSplit.carry (endIso false) twoMarkedIso).seamOf
      (by decide +kernel))
    (by decide +kernel) (by decide +kernel) ?_ ?_ fun _ => rfl
  · intro z b
    obtain ⟨s, rfl⟩ := lowSeamEquiv.symm.surjective z
    revert s b
    decide +kernel
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  decide +kernel

/-- The seams of the saddle into the highest state. -/
def highSeamEquiv :
    PairingSeam (bandCode.disorientedSmoothing bigonBand.frame.toCode.2 (bandState true false))
      (bandCode.disorientedSmoothing bigonBand.frame.toCode.2 (bandState true true)) ≃
      Option Bool where
  toFun z := (bandMerge.carry twoMarkedIso (endIso true)).seamOf z.1
  invFun
    | none => ⟨inl (inr (twoMarkedIso.sink false)), rfl⟩
    | some false => ⟨inl (inr (twoMarkedIso.sink true)), rfl⟩
    | some true => ⟨inr (inl ⟨endCrossing true, isDisoriented_end true⟩), rfl⟩
  left_inv := by
    rintro ⟨(s | t) | (s | t), hm⟩
    · exact absurd hm Bool.false_ne_true
    · obtain ⟨b, rfl⟩ := twoMarkedIso.sink.surjective t
      cases b <;> rfl
    · obtain rfl := eq_endCrossing true s
      rfl
    · exact absurd hm Bool.false_ne_true
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- The saddle into the highest state merges the marked circles. -/
theorem saddle_high :
    (bandCode.saddleSurface bigonBand.frame.toCode.2 (bandState true false)
      (bandState true true)).IsHomeomorphic (bandMerge.carry twoMarkedIso (endIso true)) := by
  refine stateSurface_isHomeomorphic_of_labels _ highLabel highCurve id (by decide +kernel)
    highSeamEquiv
    (seamOf_name (bandCode.isSeamPairing_saddleMate bigonBand.frame.toCode.2 (bandState true false)
      (bandState true true)) (bandMerge.carry twoMarkedIso (endIso true)).seamOf
      (by decide +kernel))
    (by decide +kernel) (by decide +kernel) ?_ ?_ fun _ => rfl
  · intro z b
    obtain ⟨s, rfl⟩ := highSeamEquiv.symm.surjective z
    revert s b
    decide +kernel
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  decide +kernel

/-- A state of the bigon is given by its values at the two crossings. -/
theorem eq_bandState (t : Fin bigonBand.frame.numCrossings → Bool) :
    t = bandState (t (crossing 0)) (t (crossing 1)) := by
  have h : ∀ c, c = crossing 0 ∨ c = crossing 1 := by decide +kernel
  funext c
  rcases h c with rfl | rfl <;> rfl

/-- The heights of the four states. -/
theorem stateHeight_bandState (x y : Bool) :
    bandCode.stateHeight bigonBand.frame.toCode.2 (bandState x y) =
      (if x then 1 else 0) + (if y then 1 else 0) - 1 := by
  cases x <;> cases y <;> decide +kernel

/-- The closed strands stand at height zero. -/
theorem stateHeight_bandFlatState (t : Fin flatBand.frame.numCrossings → Bool) :
    bandFlatCode.stateHeight flatBand.frame.toCode.2 t = 0 :=
  Finset.sum_eq_zero fun c _ => (Fin.cast numCrossings_flatBand c).elim0

/-- The two states into which the move goes. -/
theorem isBandMixed_iff (t : Fin bigonBand.frame.numCrossings → Bool) :
    IsBandMixed t ↔ t = bandState true false ∨ t = bandState false true := by
  rw [eq_bandState t]
  cases t (crossing 0) <;> cases t (crossing 1) <;> decide +kernel

/-- The two middle states differ. -/
theorem mark_ne_oriented : bandState true false ≠ bandState false true := by decide +kernel

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The differential between two states of the bigon. -/
abbrev edge (x y x' y' : Bool) :
    stateObject R ω bigonBand.frame (bandState x y) ⟶
      stateObject R ω bigonBand.frame (bandState x' y') :=
  bandCode.edgeMap bigonBand.frame.toCode.2 R ω (bandState x y) (bandState x' y')

/-- An edge of the cube is a saddle with its sign. -/
theorem edge_eq (x y x' y' : Bool) (c : Fin bigonBand.frame.numCrossings)
    (hc : ∀ d, (bandState x y d = false ∧
      bandState x' y' = Function.update (bandState x y) d true) ↔ d = c) :
    edge R ω x y x' y' =
      (((-1) ^ bandCode.laterDisoriented bigonBand.frame.toCode.2 (bandState x y) c : Rˣ) : R) •
        DisCob.ofSurface (bandCode.saddleSurface bigonBand.frame.toCode.2 (bandState x y)
          (bandState x' y')) := by
  refine (Fintype.sum_eq_single c fun d hd => if_neg fun h => hd ((hc d).1 h)).trans
    ((if_pos ((hc c).2 rfl)).trans ?_)
  simp

/-- The surface of the move into a mixed state. -/
abbrev moveEntry (t : Fin bigonBand.frame.numCrossings → Bool) (h : IsBandMixed t) :
    stateObject R ω flatBand.frame bandFlatState ⟶ stateObject R ω bigonBand.frame t :=
  DisCob.ofSurface (stateSurface (isSeamPairing_bandMate bandFlatState t h) BandJoin)

/-- The entry against the directions: minus the surface. -/
abbrev markEntry :
    stateObject R ω flatBand.frame bandFlatState ⟶
      stateObject R ω bigonBand.frame (bandState true false) :=
  ((-1 : Rˣ) : R) • moveEntry R ω _ ((isBandMixed_iff _).2 (.inl rfl))

/-- The entry along the directions. -/
abbrev orientedEntry :
    stateObject R ω flatBand.frame bandFlatState ⟶
      stateObject R ω bigonBand.frame (bandState false true) :=
  moveEntry R ω _ ((isBandMixed_iff _).2 (.inr rfl))

/-- The two composites into the highest state cancel. -/
theorem entries_comp_edge :
    markEntry R ω ≫ edge R ω true false true true +
      orientedEntry R ω ≫ edge R ω false true true true = 0 := by
  have hs : bandCode.laterDisoriented bigonBand.frame.toCode.2 (bandState true false)
      (crossing 1) = 0 ∧ bandCode.laterDisoriented bigonBand.frame.toCode.2 (bandState false true)
      (crossing 0) = 0 := by decide +kernel
  rw [edge_eq R ω true false true true (crossing 1) (by decide +kernel),
    edge_eq R ω false true true true (crossing 0) (by decide +kernel), hs.1, hs.2, pow_zero,
    Units.val_one, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, one_smul, one_smul,
    Units.val_neg, Units.val_one, neg_smul, one_smul, neg_add_eq_zero]
  exact ((DisCob.ofCobordism_comp (DisorientedCobordism.mk _) (DisorientedCobordism.mk _)).trans
    ((congrArg DisCob.ofCobordism (Quotient.sound (isHomeomorphic_bandBigon _ _) :
      DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
      (DisCob.ofCobordism_comp (DisorientedCobordism.mk _) (DisorientedCobordism.mk _)).symm)).symm

/-- The square of the bigon squares to zero. -/
theorem edge_comp_edge :
    edge R ω false false true false ≫ edge R ω true false true true +
      edge R ω false false false true ≫ edge R ω false true true true = 0 := by
  let lo : bandCode.StateLayer bigonBand.frame.toCode.2 (-1) :=
    ⟨bandState false false, stateHeight_bandState false false⟩
  let md : bandCode.StateLayer bigonBand.frame.toCode.2 (-1 + 1) :=
    ⟨bandState true false, stateHeight_bandState true false⟩
  let fo : bandCode.StateLayer bigonBand.frame.toCode.2 (-1 + 1) :=
    ⟨bandState false true, stateHeight_bandState false true⟩
  let hi : bandCode.StateLayer bigonBand.frame.toCode.2 (-1 + 1 + 1) :=
    ⟨bandState true true, stateHeight_bandState true true⟩
  have h := congrFun (congrFun
    (bandCode.cubeDifferential_comp bigonBand.frame.toCode.2 R ω (-1)) lo) hi
  rw [Mat_.comp_apply] at h
  have hne : md ≠ fo := fun e => mark_ne_oriented (congrArg Subtype.val e)
  refine Eq.trans ?_ h
  refine Eq.symm (Fintype.sum_eq_add md fo hne ?_)
  rintro t ⟨h₁, h₂⟩
  exfalso
  have e := eq_bandState t.1
  have ht := t.2
  rw [e, stateHeight_bandState] at ht
  cases hx : t.1 (crossing 0) <;> cases hy : t.1 (crossing 1) <;> rw [hx, hy] at e ht
  · simp at ht
  · exact h₂ (Subtype.ext e)
  · exact h₁ (Subtype.ext e)
  · simp at ht

/-- The entry against the directions, between the circles. -/
theorem markEntry_eq :
    markEntry R ω = flatIso.toIso.inv ≫ (((-1 : Rˣ) : R) • DisCob.ofSurface mergeBorn) ≫
      twoMarkedIso.toIso.hom := by
  rw [Linear.smul_comp, Linear.comp_smul]
  exact congrArg (_ • ·) ((congrArg DisCob.ofCobordism (Quotient.sound (moveSurface_mark _) :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _))

/-- The entry along the directions, between the circles. -/
theorem orientedEntry_eq :
    orientedEntry R ω = flatIso.toIso.inv ≫ orientedIso.toIso.hom :=
  ((congrArg DisCob.ofCobordism (Quotient.sound (moveSurface_oriented _) :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _)).trans
    (congrArg (flatIso.toIso.inv ≫ ·)
      ((congrArg (· ≫ orientedIso.toIso.hom) DisCob.ofSurface_product).trans (Category.id_comp _)))

/-- The sign of an edge out of the given state at the given crossing. -/
abbrev edgeSign (x y : Bool) (c : Fin 2) : Rˣ :=
  (-1) ^ bandCode.laterDisoriented bigonBand.frame.toCode.2 (bandState x y) (crossing c)

/-- The edge out of the lowest state, between the circles. -/
theorem edge_low :
    edge R ω false false true false = (endIso false).toIso.inv ≫
      ((edgeSign R false false 0 : R) • DisCob.ofSurface bandSplit) ≫
        twoMarkedIso.toIso.hom := by
  rw [edge_eq R ω false false true false (crossing 0) (by decide +kernel), Linear.smul_comp,
    Linear.comp_smul]
  exact congrArg (_ • ·) ((congrArg DisCob.ofCobordism (Quotient.sound saddle_low :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _))

/-- The edge into the highest state, between the circles. -/
theorem edge_high :
    edge R ω true false true true = twoMarkedIso.toIso.inv ≫
      ((edgeSign R true false 1 : R) • DisCob.ofSurface bandMerge) ≫
        (endIso true).toIso.hom := by
  rw [edge_eq R ω true false true true (crossing 1) (by decide +kernel), Linear.smul_comp,
    Linear.comp_smul]
  exact congrArg (_ • ·) ((congrArg DisCob.ofCobordism (Quotient.sound saddle_high :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _))

/-- The middle height of the bigon is the flat circles up to the two outer heights. -/
theorem exists_components :
    ∃ (H₀ : stateObject R ω bigonBand.frame (bandState true false) ⟶
        stateObject R ω bigonBand.frame (bandState false false))
      (H₁ : stateObject R ω bigonBand.frame (bandState true true) ⟶
        stateObject R ω bigonBand.frame (bandState true false))
      (G : stateObject R ω bigonBand.frame (bandState true false) ⟶
        stateObject R ω flatBand.frame bandFlatState)
      (L : stateObject R ω bigonBand.frame (bandState false true) ⟶
        stateObject R ω flatBand.frame bandFlatState),
      let a := edge R ω false false true false
      let b := edge R ω false false false true
      let c := edge R ω true false true true
      let e := edge R ω false true true true
      let i := markEntry R ω
      let j := orientedEntry R ω
      a ≫ H₀ = 𝟙 _ ∧ H₁ ≫ c = 𝟙 _ ∧ i ≫ G + j ≫ L = 𝟙 _ ∧ a ≫ G + b ≫ L = 0 ∧
        G ≫ i + (H₀ ≫ a + c ≫ H₁) = 𝟙 _ ∧ G ≫ j + H₀ ≫ b = 0 ∧ L ≫ i + e ≫ H₁ = 0 ∧
        L ≫ j = 𝟙 _ := by
  let u := (endIso false).toIso (R := R) (ω := ω)
  let u' := (endIso true).toIso (R := R) (ω := ω)
  let v := twoMarkedIso.toIso (R := R) (ω := ω)
  let w := orientedIso.toIso (R := R) (ω := ω)
  let o := flatIso.toIso (R := R) (ω := ω)
  obtain ⟨h₀, h₁, g, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ :=
    exists_homotopy (edgeSign R false false 0) (edgeSign R true false 1) (-1) (Iso.refl _)
      (b := u.hom ≫ edge R ω false false false true ≫ w.inv)
      (e := w.hom ≫ edge R ω false true true true ≫ u'.inv)
      (by
        have h := congrArg (fun z => u.hom ≫ z ≫ u'.inv) (edge_comp_edge R ω)
        simpa only [edge_low, edge_high, u, u', w, Preadditive.comp_add, Preadditive.add_comp,
          Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
          Category.comp_id, Limits.zero_comp, Limits.comp_zero] using h)
      (by
        have h := congrArg (fun z => o.hom ≫ z ≫ u'.inv) (entries_comp_edge R ω)
        simpa only [markEntry_eq, orientedEntry_eq, edge_high, o, u', w, Iso.refl_hom,
          Category.id_comp, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
          Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
          Limits.zero_comp, Limits.comp_zero] using h)
  refine ⟨v.inv ≫ h₀ ≫ u.hom, u'.inv ≫ h₁ ≫ v.hom, v.inv ≫ g ≫ o.hom, w.inv ≫ o.hom, ?_⟩
  simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, Category.assoc]
    at r₃ r₄ r₆ r₇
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
    simpa only [markEntry_eq, orientedEntry_eq, o, v, w, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp, Iso.inv_hom_id] using h
  · have h := conj u o r₄
    simpa only [edge_low, o, u, v, w, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Limits.zero_comp, Limits.comp_zero] using h
  · have h := conj v v r₅
    simpa only [edge_low, edge_high, markEntry_eq, o, u, u', v, Preadditive.add_comp,
      Preadditive.comp_add, Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp,
      Iso.inv_hom_id] using h
  · have h := conj v w r₆
    simpa only [orientedEntry_eq, o, u, v, w, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id, Limits.zero_comp,
      Limits.comp_zero] using h
  · have h := conj w v r₇
    simpa only [markEntry_eq, o, u', v, w, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Limits.zero_comp,
      Limits.comp_zero] using h
  · simp only [orientedEntry_eq, o, w, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

/-- The coefficients of the move: minus one against the directions and one along them. -/
theorem bigonCoeff_mixed :
    bigonCoeff R true true (holeState (OrientedTangleDiagram.bigon true true) noPieces
        (bandState true false)) = -1 ∧
      bigonCoeff R true true (holeState (OrientedTangleDiagram.bigon true true) noPieces
        (bandState false true)) = 1 :=
  ⟨(bigonCoeff_eq_ite _ _ _).trans (if_pos (by decide +kernel)),
    (bigonCoeff_eq_ite _ _ _).trans (if_neg (by decide +kernel))⟩

/-- The entries of the move: the two surfaces with their signs into the middle height. -/
abbrev moveMatrix (s : Fin flatBand.frame.numCrossings → Bool)
    (t : Fin bigonBand.frame.numCrossings → Bool) :
    stateObject R ω flatBand.frame s ⟶ stateObject R ω bigonBand.frame t :=
  single (markEntry R ω) s t + single (orientedEntry R ω) s t

/-- The entries into the two middle states. -/
theorem moveMatrix_middle :
    moveMatrix R ω bandFlatState (bandState true false) = markEntry R ω ∧
      moveMatrix R ω bandFlatState (bandState false true) = orientedEntry R ω := by
  constructor <;> unfold moveMatrix
  · rw [single_self, single_of_not (f := orientedEntry R ω) fun h => mark_ne_oriented h.2.symm]
    exact add_zero _
  · rw [single_self, single_of_not (f := markEntry R ω) fun h => mark_ne_oriented h.2]
    exact zero_add _

/-- The move goes to no other state. -/
theorem moveMatrix_of_not {s : Fin flatBand.frame.numCrossings → Bool}
    {t : Fin bigonBand.frame.numCrossings → Bool} (h : ¬ IsBandMixed t) :
    moveMatrix R ω s t = 0 := by
  unfold moveMatrix
  rw [single_of_not (f := markEntry R ω) fun e => h ((isBandMixed_iff t).2 (.inl e.2.symm)),
    single_of_not (f := orientedEntry R ω) fun e => h ((isBandMixed_iff t).2 (.inr e.2.symm))]
  exact add_zero _

/-- The closed bigon is the two flat circles up to homotopy, by the move. -/
theorem exists_homotopyEquiv :
    ∃ e : HomotopyEquiv (recordComplex R ω bigonBand.frame) (recordComplex R ω flatBand.frame),
      ∀ s t, chainEntry e.inv s t = moveMatrix R ω s t := by
  obtain ⟨H₀, H₁, G, L, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ := exists_components R ω
  refine exists_homotopyEquiv_of_square eq_bandFlatState stateHeight_bandFlatState (fun t => ?_)
    (stateHeight_bandState false false) (stateHeight_bandState true false)
    (stateHeight_bandState false true) (stateHeight_bandState true true) mark_ne_oriented
    (markEntry R ω) (orientedEntry R ω) G L H₀ H₁ (entries_comp_edge R ω)
    r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈
  rw [eq_bandState t]
  cases t (crossing 0) <;> cases t (crossing 1)
  exacts [.inl rfl, .inr (.inr (.inl rfl)), .inr (.inl rfl), .inr (.inr (.inr rfl))]

/-- **Lemma A.4 on a bigon of one direction closed up**: the map that adds the bigon to the flat
circles is the inverse of a homotopy equivalence, over every ring and for every `ω`. -/
theorem exists_isBigonMap :
    ∃ e : HomotopyEquiv (recordComplex R ω bigonBand.frame) (recordComplex R ω flatBand.frame),
      IsBigonMap (D := stack) (T := noPieces) (J := flatBand.region) (ν := flatBand.seam)
        (hJ := flatBand.isRegionGluing) (J' := bigonBand.region) (ν' := bigonBand.seam)
        (hJ' := bigonBand.isRegionGluing) true true e.inv := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv R ω
  refine ⟨e, fun s t => ?_⟩
  obtain rfl := eq_bandFlatState s
  by_cases ht : IsBandMixed t
  · refine .inl ⟨⟨fun z => z.1.elim0, ht⟩, _,
      ⟨isSeamPairing_bandMate bandFlatState t ht, rfl⟩, ?_⟩
    rcases (isBandMixed_iff t).1 ht with rfl | rfl
    · refine (he _ _).trans ((moveMatrix_middle R ω).1.trans (congrArg (· • _) ?_))
      exact (by simp : ((-1 : Rˣ) : R) = -1).trans (bigonCoeff_mixed R).1.symm
    · refine (he _ _).trans ((moveMatrix_middle R ω).2.trans ?_)
      exact ((congrArg (· • _) (bigonCoeff_mixed R).2).trans (one_smul _ _)).symm
  · exact .inr ⟨fun h => ht h.2, (he _ _).trans (moveMatrix_of_not R ω ht)⟩

end ClarkMorrisonWalker.BandRing

end
