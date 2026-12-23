/-
The map that adds a positive curl to a circle is a homotopy equivalence.
-/
import Canon.ClarkMorrisonWalker.StepMap.Witnesses.CurlRemoval
import Canon.Lemmas.ClarkMorrisonWalker.CurlMerge

/-!
# Adding a positive curl to a circle

The resolutions of the positive curl on a circle, for both directions of the circle, are those of
`CurlMerge`, so every map that adds the curl is a homotopy equivalence: Lemma A.3 of Clark,
Morrison and Walker on a closed strand, over every ring and for every `ω`.

## Main results

* `ClarkMorrisonWalker.PositiveCurl.exists_isKinkMap`.
* `ClarkMorrisonWalker.PositiveCurl.exists_homotopyEquiv_of_isKinkMap`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

open scoped Classical in
/-- A dotted surface between states is a given dotted one if the labels of the points are its
regions. -/
theorem stateSurface_withDots_isHomeomorphic_of_labels {D D' : Diagram.PD} {o : D.Orientation}
    {o' : D'.Orientation} {s : D.State} {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (Diagram.PD.stateMate mate))
    {join : Diagram.PD.TwoPoint D D' → Diagram.PD.TwoPoint D D' → Prop}
    {Y : DisorientedSurface (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s')}
    {K : Type} [Fintype K] (L : Diagram.PD.PointLabelling mate join Y.Region)
    (M : Diagram.PD.PointLabelling mate (fun _ _ => False) K) (ρ : K → Y.Region)
    (hρ : ∀ p, ρ (M.label p) = L.label p)
    (eZ : PairingSeam (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s') ≃ Y.Seam)
    (hz : ∀ m, eZ (h.seamOf m) = Y.seamOf m)
    (hl : ∀ (C : D.UnmarkedCircle o s) p, Sum.elim (D.dartCircle s) (D.loopCircle s) p = C.1 →
      L.label (inl p) = Y.regionOf (inl C))
    (hr : ∀ (C : D'.UnmarkedCircle o' s') p,
      Sum.elim (D'.dartCircle s') (D'.loopCircle s') p = C.1 →
        L.label (inr p) = Y.regionOf (inr (inl C)))
    (hside : ∀ z b, L.label (Diagram.PD.markPoint (Diagram.PD.endKey z.1) b) =
      Y.regionOf (inr (inr (eZ z, b))))
    (he : ∀ r, Y.euler r + (Nat.card {k // ρ k = r} : ℤ) = 2) (d : Y.Region → ℕ) :
    ((Diagram.PD.stateSurface h join).withDots fun r =>
      d (Diagram.PD.regionLabelEquiv h join L r)).IsHomeomorphic (Y.withDots d) := by
  refine ⟨eZ, Diagram.PD.regionLabelEquiv h join L, hz, ?_, fun r => ?_, fun r => rfl⟩
  · rintro (C | C | ⟨z, b⟩)
    exacts [hl C _ (by exact Diagram.PD.liesOn_pieceRep (inl C)),
      hr C _ (by exact Diagram.PD.liesOn_pieceRep (inl C)), hside z b]
  · refine Eq.trans (b := (Diagram.PD.stateSurface h join).euler r) ?_ rfl
    refine Eq.trans ?_ (Diagram.PD.euler_stateSurface h join L M ρ hρ r).symm
    exact eq_sub_of_add_eq (he (Diagram.PD.regionLabelEquiv h join L r))

namespace PositiveCurl

open BarNatan BarNatan.MovieSanity Diagram.PD CurlPictures CurlMerge
open CurlRemoval (single single_self single_of_not)
open OrientedTangleDiagram (strand kink)

set_option synthInstance.maxSize 32768
set_option backward.isDefEq.respectTransparency false

variable {S S' T T' : DisorientedSmoothing} {Y : DisorientedSurface S T} {σ : SmoothingIso S S'}
  {τ : SmoothingIso T T'}

local instance [Fintype Y.Region] : Fintype (Y.carry σ τ).Region :=
  inferInstanceAs (Fintype Y.Region)

local instance [DecidableEq Y.Region] : DecidableEq (Y.carry σ τ).Region :=
  inferInstanceAs (DecidableEq Y.Region)

local instance (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) :
    Fintype (X.toCode.1.StateMark X.toCode.2 a) :=
  @instFintypeProd _ _ (Subtype.fintype fun c => IsDisoriented X a c) _

variable (dir : Bool)

/-- The circle. -/
abbrev strandFrame : OrientedTangleDiagram [] := (loopStrand dir).frame

/-- The circle with a positive curl. -/
abbrev kinkFrame : OrientedTangleDiagram [] := (loopKink false dir).frame

/-- The code of the circle. -/
abbrev strandCode : Diagram.PD := (strandFrame dir).toCode.1

/-- The code of the circle with a curl. -/
abbrev kinkCode : Diagram.PD := (kinkFrame dir).toCode.1

/-- The state of the circle. -/
abbrev flatState : Fin (strandFrame dir).numCrossings → Bool := fun _ => false

/-- The two states of the curl: `false` the resolution along the directions. -/
abbrev curlState (b : Bool) : Fin (kinkFrame dir).numCrossings → Bool := fun _ => b

/-- A dart at the crossing of the curl. -/
abbrev curlDart (i : ZMod 4) : (kinkCode dir).Dart :=
  (Fin.cast (by cases dir <;> decide +kernel) (0 : Fin 1), i)

/-- The circle of the strand. -/
abbrev strandLoop : Fin (strandCode dir).loops :=
  Fin.cast (by cases dir <;> decide +kernel) (0 : Fin 1)

/-- The circle has no crossing. -/
theorem numCrossings_strandFrame : (strandFrame dir).numCrossings = 0 := by
  cases dir <;> decide +kernel

/-- The circle has one state. -/
theorem eq_flatState (t : Fin (strandFrame dir).numCrossings → Bool) : t = flatState dir :=
  funext fun c => (Fin.cast (numCrossings_strandFrame dir) c).elim0

/-- No crossing of the resolution along the directions is a mark. -/
theorem not_isDisoriented_false :
    ∀ c, ¬ IsDisoriented (kinkFrame dir) (curlState dir false) c := by
  cases dir <;> decide +kernel

/-- The curl has one crossing. -/
theorem curlCrossing_subsingleton : Subsingleton (Fin (kinkFrame dir).numCrossings) :=
  Fintype.card_le_one_iff_subsingleton.1 (by cases dir <;> decide +kernel)

/-- The smoothing of the circle is one circle. -/
def strandIso : SmoothingIso one
    ((strandCode dir).disorientedSmoothing (strandFrame dir).toCode.2 (flatState dir)) where
  circle :=
    { toFun := fun _ => ⟨(strandCode dir).loopCircle (flatState dir) (strandLoop dir),
        fun d => (Fin.cast (numCrossings_strandFrame dir) d.1).elim0⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by
        have h : ∀ C : (strandCode dir).UnmarkedCircle (strandFrame dir).toCode.2 (flatState dir),
            (strandCode dir).loopCircle (flatState dir) (strandLoop dir) = C.1 := by
          cases dir <;> decide +kernel
        exact fun C => Subtype.ext (h C) }
  source :=
    { toFun := PEmpty.elim
      invFun := fun c => (Fin.cast (numCrossings_strandFrame dir) c.1).elim0
      left_inv := fun c => c.elim
      right_inv := fun c => (Fin.cast (numCrossings_strandFrame dir) c.1).elim0 }
  sink :=
    { toFun := PEmpty.elim
      invFun := fun c => (Fin.cast (numCrossings_strandFrame dir) c.1).elim0
      left_inv := fun c => c.elim
      right_inv := fun c => (Fin.cast (numCrossings_strandFrame dir) c.1).elim0 }
  interval_source s := s.elim

/-- The smoothing along the directions is two circles, `true` that of the strand. -/
def splitIso : SmoothingIso two
    ((kinkCode dir).disorientedSmoothing (kinkFrame dir).toCode.2 (curlState dir false)) where
  circle :=
    { toFun := fun b : Bool =>
        ⟨(kinkCode dir).dartCircle (curlState dir false) (curlDart dir (if b then 0 else 1)),
          fun d hd => (not_isDisoriented_false dir d.1 hd).elim⟩
      invFun := fun C =>
        decide ((kinkCode dir).dartCircle (curlState dir false) (curlDart dir 0) = C.1)
      left_inv := by
        have h : ∀ b : Bool,
            decide ((kinkCode dir).dartCircle (curlState dir false) (curlDart dir 0) =
            (kinkCode dir).dartCircle (curlState dir false)
              (curlDart dir (if b then 0 else 1))) = b := by
          cases dir <;> decide +kernel
        exact h
      right_inv := by
        have h : ∀ C : (kinkCode dir).UnmarkedCircle (kinkFrame dir).toCode.2 (curlState dir false),
            (kinkCode dir).dartCircle (curlState dir false)
              (curlDart dir (if decide ((kinkCode dir).dartCircle (curlState dir false)
                (curlDart dir 0) = C.1) then 0 else 1)) = C.1 := by
          cases dir <;> decide +kernel
        exact fun C => Subtype.ext (h C) }
  source :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisoriented_false dir c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisoriented_false dir c.1 c.2).elim }
  sink :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisoriented_false dir c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisoriented_false dir c.1 c.2).elim }
  interval_source s := s.elim

/-- The crossing of the curl is a mark against the directions. -/
def curlCrossing : {c : (kinkCode dir).Crossing //
    (kinkCode dir).IsDisorientedAt (kinkFrame dir).toCode.2 (curlState dir true) c} :=
  ⟨Fin.cast (by cases dir <;> decide +kernel) (0 : Fin 1),
    show IsDisoriented (kinkFrame dir) (curlState dir true)
      (Fin.cast (by cases dir <;> decide +kernel) (0 : Fin 1)) by cases dir <;> decide +kernel⟩

/-- The marked resolution has one mark. -/
theorem eq_curlCrossing : ∀ c, c = curlCrossing dir := fun c => by
  have := curlCrossing_subsingleton dir
  exact Subtype.ext (Subsingleton.elim (α := Fin (kinkFrame dir).numCrossings) _ _)

/-- The smoothing against the directions is one circle with a source and a sink. -/
def markedIso : SmoothingIso marked
    ((kinkCode dir).disorientedSmoothing (kinkFrame dir).toCode.2 (curlState dir true)) where
  circle :=
    { toFun := PEmpty.elim
      invFun := fun C => False.elim (by
        have h : ∀ C : (kinkCode dir).UnmarkedCircle (kinkFrame dir).toCode.2 (curlState dir true),
            False := by cases dir <;> decide +kernel
        exact h C)
      left_inv := fun c => c.elim
      right_inv := fun C => False.elim (by
        have h : ∀ C : (kinkCode dir).UnmarkedCircle (kinkFrame dir).toCode.2 (curlState dir true),
            False := by cases dir <;> decide +kernel
        exact h C) }
  source :=
    ⟨fun _ => curlCrossing dir, fun _ => (), fun _ => rfl, fun c => (eq_curlCrossing dir c).symm⟩
  sink :=
    ⟨fun _ => curlCrossing dir, fun _ => (), fun _ => rfl, fun c => (eq_curlCrossing dir c).symm⟩
  interval_source _ b := by
    refine Prod.ext (eq_curlCrossing dir _) ?_
    have h : ∀ x, ((kinkCode dir).stateInterval (kinkFrame dir).toCode.2 (curlState dir true) x).2 =
        x.2 := by cases dir <;> decide +kernel
    exact h (curlCrossing dir, b)

/-- The value of a dart in a list by its position at the crossing. -/
def dartValue {α : Type} (l : Fin 4 → α) (d : (kinkCode dir).Dart) : α := l d.2

/-- The joins of the addition of the curl. -/
abbrev AddJoin : TwoPoint (strandCode dir) (kinkCode dir) →
    TwoPoint (strandCode dir) (kinkCode dir) → Prop :=
  ActJoin (L := strand dir) (L' := kink false dir)
    (loop dir) noPieces (loopStrand dir).region (loopStrand dir).seam
    (loopStrand dir).isRegionGluing (loopKink false dir).region (loopKink false dir).seam
    (loopKink false dir).isRegionGluing fun _ _ => False

/-- The seams of the addition of the curl. -/
abbrev addMate :
    RecordMark (strandFrame dir) (flatState dir) ⊕
        RecordMark (kinkFrame dir) (curlState dir false) →
      RecordMark (strandFrame dir) (flatState dir) ⊕
        RecordMark (kinkFrame dir) (curlState dir false) :=
  actMate (L := strand dir) (L' := kink false dir)
    (loop dir) noPieces (loopStrand dir).region (loopStrand dir).seam
    (loopStrand dir).isRegionGluing (loopKink false dir).region (loopKink false dir).seam
    (loopKink false dir).isRegionGluing id

/-- The darts of the strand at the curl lie on the seam of the closing arc. -/
theorem seamAt_dart : ∀ (d : (kinkCode dir).Dart), d.2 = 0 ∨ d.2 = 3 → ∃ z,
    (loop dir).toPlanarArcCode.toArcDiagram.OnStrand
      (pieces (kink false dir) noPieces) false (inl z)
      (ArcDiagram.dartPoint (pieces (kink false dir) noPieces) d) ∧
    Quotient.mk _ (inl z) =
      (seamAt (loop dir) (strand dir) (0 : Fin 2) (by cases dir <;> decide +kernel)).1 := by
  cases dir <;> decide +kernel

/-- The addition joins the strand to its darts at the curl. -/
theorem addJoin_iff (p q : TwoPoint (strandCode dir) (kinkCode dir)) :
    AddJoin dir p q ↔ ∃ u d, (d.2 = 0 ∨ d.2 = 3) ∧ p = inl (inr u) ∧ q = inr (inl d) := by
  have hloop : ∀ a b : (loop dir).SeamLoop (solo (strand dir)), a = b := by
    cases dir <;> decide +kernel
  have hnone : IsEmpty (Fin (kinkFrame dir).arcs.loops) :=
    ⟨fun c => Fin.elim0 (Fin.cast (by cases dir <;> decide +kernel) c)⟩
  have hon : ∀ z (d : Fin (∑ i,
      (pieces (kink false dir) noPieces i).numCrossings) × ZMod 4),
      (loop dir).toPlanarArcCode.toArcDiagram.OnStrand
        (pieces (kink false dir) noPieces) false (inl z)
        (ArcDiagram.dartPoint (pieces (kink false dir) noPieces) d) →
      d.2 = 0 ∨ d.2 = 3 := by cases dir <;> decide +kernel
  have hat := seamAt_dart dir
  constructor
  · rintro (⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨x, -, -⟩ | ⟨x, y, hxy, -, -⟩)
    · rcases u with ⟨c, i⟩ | u
      · exact (Fin.cast (numCrossings_strandFrame dir) c).elim0
      rcases v with d | v
      · exact ⟨u, d, hon z d hv, rfl, rfl⟩
      · exact (hnone.false v).elim
    · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
      · exact j.elim0
      · exact l.elim0
      · exact j.elim0
    · exact hxy.elim
  · rintro ⟨u, d, hd, rfl, rfl⟩
    obtain ⟨z, hz, hz'⟩ := hat d hd
    refine .inl ⟨inr u, inl d, z, rfl, rfl, ?_, hz⟩
    rcases hk : (loop dir).loopKind (solo (strand dir)) (loopStrand dir).seam u with
      (l | ⟨j, l⟩) | δ
    · exact l.elim0
    · fin_cases j; exact l.elim0
    · exact ⟨δ, hk, hz'.trans (congrArg Subtype.val (hloop _ δ))⟩

/-- A point of the strand to one on the circle of the curl. -/
def addJump : TwoPoint (strandCode dir) (kinkCode dir) → TwoPoint (strandCode dir) (kinkCode dir)
  | inl (inr _) => inr (inl (curlDart dir 0))
  | inr (inl d) => if d.2 = 0 ∨ d.2 = 3 then inl (inr (strandLoop dir)) else inr (inl d)
  | p => p

/-- The jump goes along joins. -/
theorem addJump_spec (p : TwoPoint (strandCode dir) (kinkCode dir)) :
    addJump dir p = p ∨ AddJoin dir p (addJump dir p) ∨ AddJoin dir (addJump dir p) p := by
  rcases p with (d | u) | (d | v)
  · exact .inl rfl
  · exact .inr (.inl ((addJoin_iff dir _ _).2 ⟨u, _, .inl rfl, rfl, rfl⟩))
  · by_cases hd : d.2 = 0 ∨ d.2 = 3
    · refine .inr (.inr ?_)
      simp only [addJump, if_pos hd]
      exact (addJoin_iff dir _ _).2 ⟨_, d, hd, rfl, rfl⟩
    · exact .inl (if_neg hd)
  · exact .inl rfl

/-- The regions of the addition of the curl. -/
def addLabel : PointLabelling (addMate dir) (AddJoin dir) Bool :=
  .ofReach (Sum.elim (fun _ => true)
      (Sum.elim (dartValue dir ![true, false, false, true]) fun _ => true))
    (fun b : Bool => inr (inl (curlDart dir (if b then 0 else 1))))
    (addJump dir) 5 (by cases dir <;> decide +kernel)
    (fun p q h => by
      obtain ⟨u, d, hd, rfl, rfl⟩ := (addJoin_iff dir p q).1 h
      obtain ⟨c, i⟩ := d
      rcases hd with rfl | rfl <;> rfl)
    (addJump_spec dir) (by cases dir <;> decide +kernel) (by cases dir <;> decide +kernel)

/-- The curves of the addition of the curl. -/
def addCurve : PointLabelling (addMate dir) (fun _ _ => False) (Option Bool) :=
  .ofReach (Sum.elim (fun _ => none)
      (Sum.elim (dartValue dir ![some true, some false, some false, some true]) fun _ => none))
    (fun | none => inl (inr (strandLoop dir))
         | some b => inr (inl (curlDart dir (if b then 0 else 1))))
    id 4 (by cases dir <;> decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl)
    (by cases dir <;> decide +kernel) (by cases dir <;> decide +kernel)

/-- Neither end of the addition has a mark. -/
theorem noEndMark : ∀ _m : EndMark
    ((strandCode dir).disorientedSmoothing (strandFrame dir).toCode.2 (flatState dir))
    ((kinkCode dir).disorientedSmoothing (kinkFrame dir).toCode.2 (curlState dir false)), False :=
  fun m => m.elim
    (Sum.elim (fun x => (Fin.cast (numCrossings_strandFrame dir) x.1).elim0)
      fun x => (Fin.cast (numCrossings_strandFrame dir) x.1).elim0)
    (Sum.elim (fun x => not_isDisoriented_false dir x.1 x.2)
      fun x => not_isDisoriented_false dir x.1 x.2)

/-- The seams of the addition pair the marks, of which there are none. -/
theorem isSeamPairing_addMate : IsSeamPairing (stateMate (addMate dir)) :=
  ⟨fun m => (noEndMark dir m).elim, fun m => (noEndMark dir m).elim⟩

/-- The surface that adds the curl, dotted, is the disc beside the strand with those dots. -/
theorem addSurface_isHomeomorphic (e : Bool → ℕ) :
    ((stateSurface (isSeamPairing_addMate dir) (AddJoin dir)).withDots fun r =>
      e (regionLabelEquiv (isSeamPairing_addMate dir) (AddJoin dir) (addLabel dir)
        r)).IsHomeomorphic
      ((cup.withDots e).carry (strandIso dir) (splitIso dir)) := by
  refine stateSurface_withDots_isHomeomorphic_of_labels
    (Y := cup.carry (strandIso dir) (splitIso dir)) _ (addLabel dir) (addCurve dir)
    (fun | none => true | some b => b) (by cases dir <;> decide +kernel)
    { toFun := fun z => (noEndMark dir z.1).elim
      invFun := PEmpty.elim
      left_inv := fun z => (noEndMark dir z.1).elim
      right_inv := fun z => z.elim }
    (fun m => (noEndMark dir m).elim) (by cases dir <;> decide +kernel)
    (by cases dir <;> decide +kernel) (fun z => (noEndMark dir z.1).elim) ?_ e
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  cases dir <;> decide +kernel

/-- The saddle of the curl. -/
abbrev curlSaddle :=
  (kinkCode dir).saddleSurface (kinkFrame dir).toCode.2 (curlState dir false) (curlState dir true)

/-- The joins of that saddle. -/
abbrev SaddleJoin (p q : TwoPoint (kinkCode dir) (kinkCode dir)) : Prop :=
  ∃ x, p = inl x ∧ q = inr x

/-- The seams of that saddle. -/
abbrev saddleSeams :=
  (kinkCode dir).saddleMate (kinkFrame dir).toCode.2 (curlState dir false) (curlState dir true)

/-- The regions of the saddle, named by their sides of the seam: the fringe at the curl points to
the circle cut off just if `dir`. -/
def saddleLabel : PointLabelling (saddleSeams dir) (SaddleJoin dir) Bool :=
  .ofReach (Sum.elim
      (Sum.elim (dartValue dir ![!dir, dir, dir, !dir]) fun _ => !dir)
      (Sum.elim (dartValue dir ![!dir, dir, dir, !dir]) fun _ => !dir))
    (fun b : Bool => inl (inl (curlDart dir (if b == !dir then 0 else 1)))) Sum.swap 6
    (by cases dir <;> decide +kernel)
    (by cases dir <;> decide +kernel)
    (fun p => by rcases p with x | x; exacts [.inr (.inl ⟨x, rfl, rfl⟩), .inr (.inr ⟨x, rfl, rfl⟩)])
    (by cases dir <;> decide +kernel) (by cases dir <;> decide +kernel)

/-- The curves of the saddle. -/
def saddleCurve : PointLabelling (saddleSeams dir) (fun _ _ => False) (Bool × Bool) :=
  .ofReach (Sum.elim
      (Sum.elim (dartValue dir ![(!dir, false), (dir, false), (dir, false), (!dir, false)])
        fun _ => (!dir, false))
      (Sum.elim (dartValue dir ![(!dir, true), (dir, true), (dir, true), (!dir, true)])
        fun _ => (!dir, true)))
    (fun x => if x.2 then inr (inl (curlDart dir (if x.1 == !dir then 0 else 1)))
      else inl (inl (curlDart dir (if x.1 == !dir then 0 else 1))))
    id 6 (by cases dir <;> decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl)
    (by cases dir <;> decide +kernel) (by cases dir <;> decide +kernel)

local instance (b : Bool) : Fintype ((kinkCode dir).disorientedSmoothing (kinkFrame dir).toCode.2
    (curlState dir b)).Source :=
  Subtype.fintype fun c => IsDisoriented (kinkFrame dir) (curlState dir b) c

/-- The saddle of the curl merges the two circles to the marked one. -/
theorem curlSaddle_isHomeomorphic :
    (curlSaddle dir).IsHomeomorphic ((merging (!dir)).carry (splitIso dir) (markedIso dir)) := by
  let z₀ : PairingSeam
      ((kinkCode dir).disorientedSmoothing (kinkFrame dir).toCode.2 (curlState dir false))
      ((kinkCode dir).disorientedSmoothing (kinkFrame dir).toCode.2 (curlState dir true)) :=
    ⟨inr (inl (curlCrossing dir)), rfl⟩
  have hone : ∀ z, z = z₀ := by
    rintro ⟨(s | t) | (s | t), hm⟩
    all_goals first
      | exact absurd hm Bool.false_ne_true
      | exact (not_isDisoriented_false dir s.1 s.2).elim
      | exact (not_isDisoriented_false dir t.1 t.2).elim
      | exact Subtype.ext (congrArg (fun c => inr (inl c)) (eq_curlCrossing dir s))
  have hside : ∀ b, (saddleLabel dir).label (markPoint (endKey z₀.1) b) =
      ((merging (!dir)).carry (splitIso dir) (markedIso dir)).regionOf (inr (inr ((), b))) := by
    cases dir <;> decide +kernel
  refine stateSurface_isHomeomorphic_of_labels _ (saddleLabel dir) (saddleCurve dir)
    Prod.fst (by cases dir <;> decide +kernel)
    { toFun := fun _ => ()
      invFun := fun _ => z₀
      left_inv := fun z => (hone z).symm
      right_inv := fun _ => rfl }
    (fun _ => rfl) (by cases dir <;> decide +kernel) (by cases dir <;> decide +kernel) ?_ ?_
    (fun _ => rfl)
  · intro z b
    obtain rfl := hone z
    exact hside b
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  cases dir <;> decide +kernel

/-- The only crossing of the curl. -/
abbrev curlZero : Fin (kinkFrame dir).numCrossings :=
  Fin.cast (by cases dir <;> decide +kernel) (0 : Fin 1)

/-- A state of the curl is given by its value at the crossing. -/
theorem eq_curlState (t : Fin (kinkFrame dir).numCrossings → Bool) :
    t = curlState dir (t (curlZero dir)) := by
  have := curlCrossing_subsingleton dir
  exact funext fun c => congrArg t (Subsingleton.elim c (curlZero dir))

/-- The two resolutions stand at the heights zero and one. -/
theorem stateHeight_curlState (b : Bool) :
    (kinkCode dir).stateHeight (kinkFrame dir).toCode.2 (curlState dir b) = if b then 1 else 0 := by
  revert b
  cases dir <;> decide +kernel

/-- The circle stands at height zero. -/
theorem stateHeight_flatState (t : Fin (strandFrame dir).numCrossings → Bool) :
    (strandCode dir).stateHeight (strandFrame dir).toCode.2 t = 0 :=
  Finset.sum_eq_zero fun c _ => (Fin.cast (numCrossings_strandFrame dir) c).elim0

/-- The state allowed by the move is the resolution along the directions. -/
theorem holeState_iff (t : Fin (kinkFrame dir).numCrossings → Bool) :
    (∀ c, holeState (kink false dir) noPieces t c = decide ((kink false dir).sign c ≠ 1)) ↔
      t = curlState dir false := by
  rw [eq_curlState dir t]
  cases t (curlZero dir) <;> cases dir <;> decide +kernel

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The sign of the saddle of the curl. -/
abbrev edgeSign : Rˣ :=
  (-1) ^ (kinkCode dir).laterDisoriented (kinkFrame dir).toCode.2 (curlState dir false)
    (curlZero dir)

/-- The differential is the saddle up to sign. -/
theorem edgeMap_curl :
    (kinkCode dir).edgeMap (kinkFrame dir).toCode.2 R ω (curlState dir false) (curlState dir true) =
      (edgeSign dir R : R) • DisCob.ofSurface (curlSaddle dir) := by
  have := curlCrossing_subsingleton dir
  refine (Fintype.sum_eq_single (curlZero dir) fun c hc =>
      absurd (Subsingleton.elim c _) hc).trans ((if_pos ⟨rfl, funext fun c =>
        by
        rw [Subsingleton.elim c (curlZero dir)]
        exact (Function.update_self (f := curlState dir false) (curlZero dir) true).symm⟩).trans ?_)
  simp [edgeSign]

/-- The saddle is the merging, carried. -/
theorem ofSurface_curlSaddle :
    (DisCob.ofSurface (curlSaddle dir) : stateObject R ω (kinkFrame dir) (curlState dir false) ⟶
      stateObject R ω (kinkFrame dir) (curlState dir true)) =
      (splitIso dir).toIso.inv ≫ DisCob.ofSurface (merging (!dir)) ≫ (markedIso dir).toIso.hom :=
  (congrArg DisCob.ofCobordism (Quotient.sound (curlSaddle_isHomeomorphic dir) :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _)

/-- The two terms of the addition of the curl, between the circles. -/
abbrev twoTerms : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two :=
  DisCob.ofSurface (cup.withDots fun b : Bool => if b then 0 else 1) -
    kinkDotCoeff R ω dir •
      (DisCob.ofSurface (annulus.withDots fun _ => 1) ≫ DisCob.ofSurface cup)

/-- The entry of the addition of the curl. -/
abbrev addEntry : stateObject R ω (strandFrame dir) (flatState dir) ⟶
    stateObject R ω (kinkFrame dir) (curlState dir false) :=
  (strandIso dir).toIso.inv ≫ twoTerms dir R ω ≫ (splitIso dir).toIso.hom

variable {R ω}

open scoped Classical in
/-- A surface of the addition of the curl with one dot, on the piece of a dart, is the disc
beside the strand with that dot. -/
theorem ofSurface_dotted {i : ZMod 4} {a}
    (ha : (kinkCode dir).LiesOnPiece (kinkFrame dir).toCode.2 (curlState dir false)
      (inl (curlDart dir i)) a) (e : Bool → ℕ)
    (hi : ∀ b, (if b = (addLabel dir).label (inr (inl (curlDart dir i))) then 1 else 0) = e b) :
    let Y := stateSurface (isSeamPairing_addMate dir) (AddJoin dir)
    (DisCob.ofSurface (Y.withDots (Pi.single (Y.regionOf (endPiece Y.seamOf (inr a))) 1)) :
      stateObject R ω (strandFrame dir) (flatState dir) ⟶
        stateObject R ω (kinkFrame dir) (curlState dir false)) =
      (strandIso dir).toIso.inv ≫ DisCob.ofSurface (cup.withDots e) ≫
        (splitIso dir).toIso.hom := by
  intro Y
  let lab := regionLabelEquiv (isSeamPairing_addMate dir) (AddJoin dir) (addLabel dir)
  have hd : Pi.single (M := fun _ : Y.Region => ℕ) (Y.regionOf (endPiece Y.seamOf (inr a))) 1 =
      fun r => e (lab r) := funext fun r => by
    rw [Pi.single_apply, ← hi (lab r)]
    refine if_congr ?_ rfl rfl
    rw [← lab.injective.eq_iff]
    exact Iff.of_eq (congrArg (lab r = ·) (congrArg ((addLabel dir).equiv (AddJoin dir))
      (mk_piecePoint_endPiece (isSeamPairing_addMate dir) (AddJoin dir) (.inr ha))))
  rw [hd]
  exact (congrArg DisCob.ofCobordism (Quotient.sound (addSurface_isHomeomorphic dir e) :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _)

open scoped Classical in
/-- The two dotted surfaces of the addition of the curl make its entry. -/
theorem entry_eq {p q}
    (hp : (kinkCode dir).LiesOnPiece (kinkFrame dir).toCode.2 (curlState dir false)
      (inl (curlDart dir 1)) p)
    (hq : (kinkCode dir).LiesOnPiece (kinkFrame dir).toCode.2 (curlState dir false)
      (inl (curlDart dir 0)) q) :
    let Y := stateSurface (isSeamPairing_addMate dir) (AddJoin dir)
    (DisCob.ofSurface (Y.withDots (Pi.single (Y.regionOf (endPiece Y.seamOf (inr p))) 1)) -
        kinkDotCoeff R ω dir • DisCob.ofSurface
          (Y.withDots (Pi.single (Y.regionOf (endPiece Y.seamOf (inr q))) 1)) :
      stateObject R ω (strandFrame dir) (flatState dir) ⟶ _) = addEntry dir R ω := by
  intro Y
  have hl : (addLabel dir).label (inr (inl (curlDart dir 1))) = false ∧
      (addLabel dir).label (inr (inl (curlDart dir 0))) = true := by
    cases dir <;> decide +kernel
  rw [ofSurface_dotted dir hp (fun b => if b then 0 else 1)
      (fun b => by rw [hl.1]; cases b <;> rfl),
    ofSurface_dotted dir hq (fun b => if b then 1 else 0)
      (fun b => by cases b <;> simp [hl.2])]
  simp only [addEntry, twoTerms, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, SplitSlide.ofSurface_comp cup_dot_strand]

/-- The entries of a map that adds the curl. -/
theorem chainEntry_of_isKinkMap
    {φ : recordComplex R ω (strandFrame dir) ⟶ recordComplex R ω (kinkFrame dir)}
    (hφ : IsKinkMap (D := loop dir) (T := noPieces) (J := (loopStrand dir).region)
      (ν := (loopStrand dir).seam) (hJ := (loopStrand dir).isRegionGluing)
      (J' := (loopKink false dir).region) (ν' := (loopKink false dir).seam)
      (hJ' := (loopKink false dir).isRegionGluing) false dir φ) (s t) :
    chainEntry φ s t = single (addEntry dir R ω) s t := by
  obtain rfl := eq_flatState dir s
  rcases hφ (flatState dir) t with ⟨⟨-, hal⟩, hx⟩ | ⟨hno, hx⟩
  · obtain rfl := (holeState_iff dir t).1 hal
    rw [single_self]
    rcases hx with ⟨hneg, -⟩ | ⟨c, y, z, -, ⟨_, p, hp, rfl⟩, ⟨_, q, hq, rfl⟩, hxe⟩
    · exact absurd (hneg ⟨0, Nat.one_pos⟩) (by cases dir <;> decide +kernel)
    · cases hp with
      | inr hp =>
        cases hq with
        | inr hq =>
          have hdart : ∀ i : ZMod 4,
              ((inl ((holeCrossing (kink false dir) noPieces).symm (inl c), i)) :
              (kinkCode dir).Dart ⊕ Fin (kinkCode dir).loops) = inl (curlDart dir i) := fun i =>
            congrArg (fun c => inl (c, i)) ((curlCrossing_subsingleton dir).elim _ _)
          refine hxe.trans (entry_eq dir ?_ ?_)
          · rw [← hdart 1]; exact hp
          · rw [← hdart 0]; exact hq
  · rw [hx]
    exact (single_of_not fun h => hno ⟨fun z => z.1.elim0, (holeState_iff dir t).2 h.2.symm⟩).symm

variable (R ω)

/-- Between the two resolutions of the curl the addition has a left inverse whose complement the
saddle maps isomorphically. -/
theorem exists_components :
    ∃ (G : stateObject R ω (kinkFrame dir) (curlState dir false) ⟶
        stateObject R ω (strandFrame dir) (flatState dir))
      (H : stateObject R ω (kinkFrame dir) (curlState dir true) ⟶
        stateObject R ω (kinkFrame dir) (curlState dir false)),
      let Dd := (kinkCode dir).edgeMap (kinkFrame dir).toCode.2 R ω (curlState dir false)
        (curlState dir true)
      addEntry dir R ω ≫ G = 𝟙 _ ∧ addEntry dir R ω ≫ Dd = 0 ∧ H ≫ Dd = 𝟙 _ ∧
        G ≫ addEntry dir R ω + Dd ≫ H = 𝟙 _ := by
  obtain ⟨g, h, hιg, hιd, hhd, hgh⟩ :=
    exists_retraction (!dir) (R := R) (ω := ω) (edgeSign dir R)
  rw [Bool.not_not] at hιg hιd hgh
  let G : stateObject R ω (kinkFrame dir) (curlState dir false) ⟶
      stateObject R ω (strandFrame dir) (flatState dir) :=
    (splitIso dir).toIso.inv ≫ g ≫ (strandIso dir).toIso.hom
  let H : stateObject R ω (kinkFrame dir) (curlState dir true) ⟶
      stateObject R ω (kinkFrame dir) (curlState dir false) :=
    (markedIso dir).toIso.inv ≫ h ≫ (splitIso dir).toIso.hom
  refine ⟨G, H, ?_⟩
  intro Dd
  have hD : Dd = (splitIso dir).toIso.inv ≫
      ((edgeSign dir R : R) • DisCob.ofSurface (merging (!dir))) ≫ (markedIso dir).toIso.hom := by
    simp only [Dd, edgeMap_curl, ofSurface_curlSaddle, Linear.smul_comp, Linear.comp_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [G, addEntry, twoTerms, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hιg,
      Iso.inv_hom_id]
  · simp only [hD, addEntry, twoTerms, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hιd,
      Limits.zero_comp, Limits.comp_zero]
  · simp only [hD, H, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hhd, Iso.inv_hom_id]
  · have e := congrArg (fun x => (splitIso dir).toIso.inv ≫ x ≫ (splitIso dir).toIso.hom) hgh
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      Iso.inv_hom_id] at e
    simp only [hD, G, H, addEntry, twoTerms, Category.assoc, Iso.hom_inv_id_assoc]
    exact e

set_option maxHeartbeats 800000 in
-- The entries of the two complexes and of the homotopy are found by unfolding matrices.
/-- The addition of a positive curl to a circle has a homotopy inverse. -/
theorem exists_homotopyEquiv :
    ∃ e : HomotopyEquiv (recordComplex R ω (strandFrame dir)) (recordComplex R ω (kinkFrame dir)),
      ∀ s t, chainEntry e.hom s t = single (addEntry dir R ω) s t := by
  obtain ⟨G, H, hIG, hID, hHD, hGH⟩ := exists_components dir R ω
  let I := addEntry dir R ω
  let Dd := (kinkCode dir).edgeMap (kinkFrame dir).toCode.2 R ω (curlState dir false)
    (curlState dir true)
  let pF := recordComplex R ω (strandFrame dir)
  let pK := recordComplex R ω (kinkFrame dir)
  let K (i j : ℤ) : pK.X i ⟶ pK.X j := fun s t => single (-H) s.1 t.1
  let F (r : ℤ) : pK.X r ⟶ pF.X r := fun s a => single G s.1 a.1
  let In (r : ℤ) : pF.X r ⟶ pK.X r := fun a s => single I a.1 s.1
  have hd : ∀ i, pK.d i (i + 1) =
      (kinkCode dir).cubeDifferential (kinkFrame dir).toCode.2 R ω i :=
    fun i => CochainComplex.of_d _ _ i
  have hd₀ : pK.d 0 1 = (kinkCode dir).cubeDifferential (kinkFrame dir).toCode.2 R ω 0 := hd 0
  have hempty : ∀ r : ℤ, r ≠ 0 →
      IsEmpty ((strandCode dir).StateLayer (strandFrame dir).toCode.2 r) :=
    fun r hr => ⟨fun a => hr (a.2.symm.trans (stateHeight_flatState dir a.1))⟩
  have hcases : ∀ (r : ℤ) (s : (kinkCode dir).StateLayer (kinkFrame dir).toCode.2 r),
      (r = 0 ∧ s.1 = curlState dir false) ∨ (r = 1 ∧ s.1 = curlState dir true) := fun r s => by
    have e := eq_curlState dir s.1
    have hs := s.2
    rw [e, stateHeight_curlState] at hs
    cases hb : s.1 (curlZero dir) <;> rw [hb] at e hs
    · exact .inl ⟨hs.symm, e⟩
    · exact .inr ⟨hs.symm, e⟩
  have hnone : IsEmpty ((kinkCode dir).StateLayer (kinkFrame dir).toCode.2 (-1)) := ⟨fun s => by
    rcases hcases _ s with ⟨h', -⟩ | ⟨h', -⟩ <;> omega⟩
  have htwo : IsEmpty ((kinkCode dir).StateLayer (kinkFrame dir).toCode.2 2) := ⟨fun s => by
    rcases hcases _ s with ⟨h', -⟩ | ⟨h', -⟩ <;> omega⟩
  let ff : (kinkCode dir).StateLayer (kinkFrame dir).toCode.2 0 :=
    ⟨curlState dir false, stateHeight_curlState dir false⟩
  let tt : (kinkCode dir).StateLayer (kinkFrame dir).toCode.2 1 :=
    ⟨curlState dir true, stateHeight_curlState dir true⟩
  let pt : (strandCode dir).StateLayer (strandFrame dir).toCode.2 0 :=
    ⟨flatState dir, stateHeight_flatState dir _⟩
  have hff : ∀ s, s = ff := fun s => Subtype.ext (((hcases 0 s).resolve_right fun h' =>
    absurd h'.1 (by decide)).2)
  have htt : ∀ s, s = tt := fun s => Subtype.ext (((hcases 1 s).resolve_left fun h' =>
    absurd h'.1 (by decide)).2)
  have hpt : ∀ a, a = pt := fun a => Subtype.ext (eq_flatState dir a.1)
  let A := stateObject R ω (kinkFrame dir) (curlState dir false) ⟶
    stateObject R ω (kinkFrame dir) (curlState dir false)
  let B := stateObject R ω (kinkFrame dir) (curlState dir true) ⟶
    stateObject R ω (kinkFrame dir) (curlState dir true)
  have hFd : ∀ i, F i ≫ pF.d i (i + 1) = pK.d i (i + 1) ≫ F (i + 1) := fun i => by
    rw [hd]
    ext s a
    have ha := a.2.symm.trans (stateHeight_flatState dir a.1)
    obtain rfl : i = -1 := by omega
    exact hnone.elim s
  have hId : ∀ i, In i ≫ pK.d i (i + 1) = pF.d i (i + 1) ≫ In (i + 1) := fun i => by
    rw [hd]
    ext a s
    obtain rfl : i = 0 := a.2.symm.trans (stateHeight_flatState dir a.1)
    obtain rfl : a = pt := hpt a
    obtain rfl : s = tt := htt s
    refine ((Mat_.comp_apply _ _ _ _).trans
      ((Fintype.sum_eq_single ff fun x hx => absurd (hff x) hx).trans ?_)).trans
      ((Mat_.comp_apply _ _ _ _).trans
        (Finset.sum_eq_zero fun x _ => (hempty _ (by decide)).elim x)).symm
    exact (congrArg (· ≫ Dd) (single_self I)).trans hID
  let φ : pK ⟶ pF :=
    { f := F, comm' := fun i j hij => by obtain rfl : i + 1 = j := hij; exact hFd i }
  let ψ : pF ⟶ pK :=
    { f := In, comm' := fun i j hij => by obtain rfl : i + 1 = j := hij; exact hId i }
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    ext i a a'
    obtain rfl : i = 0 := a.2.symm.trans (stateHeight_flatState dir a.1)
    obtain rfl : a = pt := hpt a
    obtain rfl : a' = pt := hpt a'
    refine Eq.trans ?_ (Mat_.id_apply_self (pF.X 0) pt).symm
    refine ((Mat_.comp_apply (In 0) (F 0) pt pt).trans
      (Fintype.sum_eq_single ff fun x hx => absurd (hff x) hx)).trans ?_
    exact (congrArg₂ (· ≫ ·) (single_self I) (single_self G)).trans hIG
  have hcomm : ∀ i, F i ≫ In i = dNext i K + prevD i K + 𝟙 _ := fun i => by
    ext s t
    obtain rfl | rfl : i = 0 ∨ i = 1 := (hcases i s).imp And.left And.left
    · obtain rfl : s = ff := hff s
      obtain rfl : t = ff := hff t
      have e₁ : ((F 0 ≫ In 0) ff ff : A) = G ≫ I := by
        refine ((Mat_.comp_apply (F 0) (In 0) ff ff).trans
          (Fintype.sum_eq_single pt fun x hx => absurd (hpt x) hx)).trans ?_
        exact congrArg₂ (· ≫ ·) (single_self G) (single_self I)
      have e₂ : (dNext 0 K ff ff : A) = Dd ≫ (-H) := by
        rw [dNext_eq K (show (ComplexShape.up ℤ).Rel 0 1 from rfl), hd₀]
        refine ((Mat_.comp_apply _ _ _ _).trans
          (Fintype.sum_eq_single tt fun x hx => absurd (htt x) hx)).trans ?_
        exact congrArg (Dd ≫ ·) (single_self (-H))
      have e₃ : (prevD 0 K ff ff : A) = 0 := by
        rw [prevD_eq K (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)]
        exact (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ => hnone.elim x)
      have key : ∀ a b c : A, a = Dd ≫ (-H) → b = 0 → c = 𝟙 _ → G ≫ I = a + b + c := by
        rintro a b c rfl rfl rfl
        rw [← hGH, Preadditive.comp_neg]
        abel
      exact e₁.trans (key _ _ _ e₂ e₃ (Mat_.id_apply_self (pK.X 0) ff))
    · obtain rfl : s = tt := htt s
      obtain rfl : t = tt := htt t
      have e₁ : ((F 1 ≫ In 1) tt tt : B) = 0 :=
        (Mat_.comp_apply (F 1) (In 1) tt tt).trans
          (Finset.sum_eq_zero fun x _ => (hempty _ (by decide)).elim x)
      have e₂ : (dNext 1 K tt tt : B) = 0 := by
        rw [dNext_eq K (show (ComplexShape.up ℤ).Rel 1 2 from rfl)]
        exact (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ => htwo.elim x)
      have e₃ : (prevD 1 K tt tt : B) = (-H) ≫ Dd := by
        rw [prevD_eq K (show (ComplexShape.up ℤ).Rel 0 1 from rfl), hd₀]
        refine ((Mat_.comp_apply _ _ _ _).trans
          (Fintype.sum_eq_single ff fun x hx => absurd (hff x) hx)).trans ?_
        exact congrArg (· ≫ Dd) (single_self (-H))
      have key : ∀ a b c : B, a = 0 → b = (-H) ≫ Dd → c = 𝟙 _ → 0 = a + b + c := by
        rintro a b c rfl rfl rfl
        rw [Preadditive.neg_comp, hHD, zero_add]
        exact (neg_add_cancel _).symm
      exact e₁.trans (key _ _ _ e₂ e₃ (Mat_.id_apply_self (pK.X 1) tt))
  refine ⟨{
      hom := ψ
      inv := φ
      homotopyHomInvId := Homotopy.ofEq hψφ
      homotopyInvHomId :=
        { hom := K
          zero := fun i j w => ?_
          comm := hcomm } }, fun s t => ?_⟩
  · ext s t
    refine single_of_not fun ⟨hs, ht⟩ => w ?_
    have hi := s.2.symm.trans ((congrArg _ hs.symm).trans (stateHeight_curlState dir true))
    have hj := t.2.symm.trans ((congrArg _ ht.symm).trans (stateHeight_curlState dir false))
    show j + 1 = i
    simp only [if_true, Bool.false_eq_true, if_false] at hi hj
    omega
  · unfold chainEntry
    by_cases hh : (kinkCode dir).stateHeight (kinkFrame dir).toCode.2 t =
        (strandCode dir).stateHeight (strandFrame dir).toCode.2 s
    · exact dif_pos hh
    · refine (dif_neg hh).trans (single_of_not fun h' => hh ?_).symm
      rw [← h'.2, stateHeight_curlState, stateHeight_flatState]
      rfl

variable {R ω}

/-- Chain maps out of the circle with the same entries are equal. -/
theorem eq_of_chainEntry_eq
    {φ ψ : recordComplex R ω (strandFrame dir) ⟶ recordComplex R ω (kinkFrame dir)}
    (h : ∀ s t, chainEntry φ s t = chainEntry ψ s t) : φ = ψ := by
  ext r ⟨s, hs⟩ ⟨t, ht⟩
  subst hs
  have e := h s t
  unfold chainEntry at e
  rw [dif_pos ht, dif_pos ht] at e
  exact e

open scoped Classical in
/-- **Over every ring and for every `ω` the positive curl on a circle has a map that is a
homotopy equivalence**, whichever way the circle runs. -/
theorem exists_isKinkMap (R : Type) [CommRing R] (ω : Rˣ) :
    ∃ e : HomotopyEquiv (recordComplex R ω (strandFrame dir)) (recordComplex R ω (kinkFrame dir)),
      IsKinkMap (D := loop dir) (T := noPieces) (J := (loopStrand dir).region)
        (ν := (loopStrand dir).seam) (hJ := (loopStrand dir).isRegionGluing)
        (J' := (loopKink false dir).region) (ν' := (loopKink false dir).seam)
        (hJ' := (loopKink false dir).isRegionGluing) false dir e.hom := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv dir R ω
  refine ⟨e, fun s t => ?_⟩
  obtain rfl := eq_flatState dir s
  by_cases ht : t = curlState dir false
  · subst ht
    have hdart : ∀ i : ZMod 4, ((inl ((holeCrossing (kink false dir) noPieces).symm
        (inl ⟨0, Nat.one_pos⟩), i)) : (kinkCode dir).Dart ⊕ Fin (kinkCode dir).loops) =
          inl (curlDart dir i) := fun i =>
      congrArg (fun c => inl (c, i)) ((curlCrossing_subsingleton dir).elim _ _)
    obtain ⟨p, hp⟩ := exists_liesOn (o := (kinkFrame dir).toCode.2) (s := curlState dir false)
      (inl (curlDart dir 1) : (kinkCode dir).Dart ⊕ Fin (kinkCode dir).loops)
    obtain ⟨q, hq⟩ := exists_liesOn (o := (kinkFrame dir).toCode.2) (s := curlState dir false)
      (inl (curlDart dir 0) : (kinkCode dir).Dart ⊕ Fin (kinkCode dir).loops)
    refine .inl ⟨⟨fun z => z.1.elim0, (holeState_iff dir _).2 rfl⟩,
      .inr ⟨⟨0, Nat.one_pos⟩, _, _, by cases dir <;> decide +kernel,
        ⟨isSeamPairing_addMate dir, inr p, .inr ((hdart 1).symm ▸ hp), rfl⟩,
        ⟨isSeamPairing_addMate dir, inr q, .inr ((hdart 0).symm ▸ hq), rfl⟩, ?_⟩⟩
    exact ((he _ _).trans (single_self _)).trans (entry_eq dir hp hq).symm
  · refine .inr ⟨fun hk => ht ((holeState_iff dir t).1 hk.2), ?_⟩
    exact (he _ _).trans (single_of_not fun h => ht h.2.symm)

/-- **Lemma A.3 on a closed strand**: every map that adds a positive curl to a circle is a
homotopy equivalence, for both directions, every ring and every `ω`. -/
theorem exists_homotopyEquiv_of_isKinkMap
    {φ : recordComplex R ω (strandFrame dir) ⟶ recordComplex R ω (kinkFrame dir)}
    (hφ : IsKinkMap (D := loop dir) (T := noPieces) (J := (loopStrand dir).region)
      (ν := (loopStrand dir).seam) (hJ := (loopStrand dir).isRegionGluing)
      (J' := (loopKink false dir).region) (ν' := (loopKink false dir).seam)
      (hJ' := (loopKink false dir).isRegionGluing) false dir φ) :
    ∃ e : HomotopyEquiv (recordComplex R ω (strandFrame dir)) (recordComplex R ω (kinkFrame dir)),
      e.hom = φ := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv dir R ω
  exact ⟨e, eq_of_chainEntry_eq dir fun s t =>
    (he s t).trans (chainEntry_of_isKinkMap dir hφ s t).symm⟩

end PositiveCurl

end ClarkMorrisonWalker

end
