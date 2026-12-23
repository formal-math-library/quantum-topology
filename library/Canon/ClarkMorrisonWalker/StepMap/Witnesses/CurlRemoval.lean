/-
The removal of a negative curl from a circle has a chain map.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.Lemmas.ClarkMorrisonWalker.CurlPictures
import Canon.Lemmas.ClarkMorrisonWalker.GlueLabels
import Canon.Lemmas.ClarkMorrisonWalker.LabelledSurface
import Canon.Lemmas.ClarkMorrisonWalker.SurfaceTransport

/-!
# The removal of a curl from a circle

The resolutions of the negative curl on a circle are those of `CurlPictures`, so the map that adds
the curl is a homotopy equivalence, whose inverse forgets the resolution against the directions.

## Main results

* `ClarkMorrisonWalker.CurlRemoval.exists_homotopyEquiv`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

namespace SmoothingIso

variable {R : Type} [CommRing R] {ω : Rˣ} {S S' T T' U U' : DisorientedSmoothing}

/-- The product carried along one isomorphism is the product. -/
theorem carry_product (σ : SmoothingIso S S') :
    ((DisorientedSurface.product S).carry σ σ).IsHomeomorphic (DisorientedSurface.product S') := by
  have hint : ∀ x, S'.interval (Prod.map σ.source id x) = Prod.map σ.sink id (S.interval x) :=
    fun x => σ.interval_source x.1 x.2
  refine ⟨σ.mark, σ.circle.sumCongr (σ.source.prodCongr (Equiv.refl Bool)), ?_, ?_, ?_, ?_⟩
  · rintro (m | m) <;> exact σ.mark.apply_symm_apply m
  · rintro (c | c | ⟨s | t, b⟩)
    · exact congrArg inl (σ.circle.apply_symm_apply c)
    · exact congrArg inl (σ.circle.apply_symm_apply c)
    · rfl
    · show inr (Prod.map σ.source id (S.interval.symm (t, b))) =
        inr (S'.interval.symm (σ.sink t, b))
      refine congrArg inr ((Equiv.eq_symm_apply _).2 ((hint _).trans ?_))
      rw [Equiv.apply_symm_apply]
      rfl
  · rintro (c | x) <;> rfl
  · intro r
    rfl

/-- The isomorphism of objects of an isomorphism of smoothings. -/
def toIso (σ : SmoothingIso S S') : (DisCob.of S : DisCob R ω) ≅ DisCob.of S' where
  hom := DisCob.ofSurface ((DisorientedSurface.product S).carry (refl S) σ)
  inv := DisCob.ofSurface ((DisorientedSurface.product S).carry σ (refl S))
  hom_inv_id :=
    (SplitSlide.ofSurface_comp ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
      (((DisorientedSurface.isHomeomorphic_product_comp _).carry _ _).trans
        (DisorientedSurface.carry_refl _)))).trans DisCob.ofSurface_product
  inv_hom_id := by
    refine (SplitSlide.ofSurface_comp ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
      ((DisorientedSurface.isHomeomorphic_product_comp _).carry _ _))).trans ?_
    refine Eq.trans (congrArg DisCob.ofCobordism (Quotient.sound ?_ :
      DisorientedCobordism.mk _ = DisorientedCobordism.mk _)) DisCob.ofSurface_product
    exact carry_product σ

/-- The class of a carried surface. -/
theorem ofSurface_carry (σ : SmoothingIso S S') (τ : SmoothingIso T T')
    (Y : DisorientedSurface S T) :
    (DisCob.ofSurface (Y.carry σ τ) : (DisCob.of S' : DisCob R ω) ⟶ DisCob.of T') =
      σ.toIso.inv ≫ DisCob.ofSurface Y ≫ τ.toIso.hom := by
  have h₁ := SplitSlide.ofSurface_comp (R := R) (ω := ω)
    (((DisorientedSurface.carry_refl Y).symm.comp
      (DisorientedSurface.IsHomeomorphic.rfl'
        ((DisorientedSurface.product T).carry (refl T) τ))).trans
      ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
        ((DisorientedSurface.isHomeomorphic_comp_product Y).carry _ _)))
  refine Eq.symm ((congrArg (σ.toIso.inv ≫ ·) h₁).trans (SplitSlide.ofSurface_comp ?_))
  exact (DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
    ((DisorientedSurface.isHomeomorphic_product_comp Y).carry _ _)

end SmoothingIso

namespace CurlRemoval

open BarNatan BarNatan.MovieSanity Diagram.PD CurlPictures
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

/-- The circle. -/
abbrev strandFrame : OrientedTangleDiagram [] := (loopStrand false).frame

/-- The circle with a negative curl. -/
abbrev kinkFrame : OrientedTangleDiagram [] := (loopKink true false).frame

/-- The code of the circle. -/
abbrev strandCode : Diagram.PD := strandFrame.toCode.1

/-- The code of the circle with a curl. -/
abbrev kinkCode : Diagram.PD := kinkFrame.toCode.1

/-- The state of the circle. -/
abbrev flatState : Fin strandFrame.numCrossings → Bool := fun _ => false

/-- The two states of the curl: `true` the resolution along the directions. -/
abbrev curlState (b : Bool) : Fin kinkFrame.numCrossings → Bool := fun _ => b

/-- A dart at the crossing of the curl. -/
abbrev curlDart (i : ZMod 4) : kinkCode.Dart := (Fin.cast (by decide +kernel) (0 : Fin 1), i)

/-- The circle of the strand. -/
abbrev strandLoop : Fin strandCode.loops := Fin.cast (by decide +kernel) (0 : Fin 1)

theorem numCrossings_strandFrame : strandFrame.numCrossings = 0 := by decide +kernel

/-- The smoothing of the circle is one circle. -/
def strandIso : SmoothingIso one
    (strandCode.disorientedSmoothing strandFrame.toCode.2 flatState) where
  circle :=
    { toFun := fun _ => ⟨strandCode.loopCircle flatState strandLoop,
        fun d => (Fin.cast numCrossings_strandFrame d.1).elim0⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by
        have h : ∀ C : strandCode.UnmarkedCircle strandFrame.toCode.2 flatState,
            strandCode.loopCircle flatState strandLoop = C.1 := by decide +kernel
        exact fun C => Subtype.ext (h C) }
  source :=
    { toFun := PEmpty.elim
      invFun := fun c => (Fin.cast numCrossings_strandFrame c.1).elim0
      left_inv := fun c => c.elim
      right_inv := fun c => (Fin.cast numCrossings_strandFrame c.1).elim0 }
  sink :=
    { toFun := PEmpty.elim
      invFun := fun c => (Fin.cast numCrossings_strandFrame c.1).elim0
      left_inv := fun c => c.elim
      right_inv := fun c => (Fin.cast numCrossings_strandFrame c.1).elim0 }
  interval_source s := s.elim

theorem not_isDisoriented_true :
    ∀ c, ¬ IsDisoriented kinkFrame (curlState true) c := by decide +kernel

/-- The smoothing along the directions is two circles, `true` that of the strand. -/
def splitIso : SmoothingIso two
    (kinkCode.disorientedSmoothing kinkFrame.toCode.2 (curlState true)) where
  circle :=
    { toFun := fun b : Bool => ⟨kinkCode.dartCircle (curlState true) (curlDart (if b then 0 else 1)),
        fun d hd => (not_isDisoriented_true d.1 hd).elim⟩
      invFun := fun C => decide (kinkCode.dartCircle (curlState true) (curlDart 0) = C.1)
      left_inv := by
        have h : ∀ b : Bool, decide (kinkCode.dartCircle (curlState true) (curlDart 0) =
            kinkCode.dartCircle (curlState true) (curlDart (if b then 0 else 1))) = b := by
          decide +kernel
        exact h
      right_inv := by
        have h : ∀ C : kinkCode.UnmarkedCircle kinkFrame.toCode.2 (curlState true),
            kinkCode.dartCircle (curlState true)
              (curlDart (if decide (kinkCode.dartCircle (curlState true) (curlDart 0) = C.1)
                then 0 else 1)) = C.1 := by
          decide +kernel
        exact fun C => Subtype.ext (h C) }
  source :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisoriented_true c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisoriented_true c.1 c.2).elim }
  sink :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisoriented_true c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisoriented_true c.1 c.2).elim }
  interval_source s := s.elim

/-- The crossing of the curl is a mark against the directions. -/
def curlCrossing : {c : kinkCode.Crossing //
    kinkCode.IsDisorientedAt kinkFrame.toCode.2 (curlState false) c} :=
  ⟨Fin.cast (by decide +kernel) (0 : Fin 1),
    show IsDisoriented kinkFrame (curlState false) (Fin.cast (by decide +kernel) (0 : Fin 1)) by
      decide +kernel⟩

theorem eq_curlCrossing : ∀ c, c = curlCrossing := fun c => by
  have : Subsingleton (Fin kinkFrame.numCrossings) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide +kernel)
  exact Subtype.ext (Subsingleton.elim (α := Fin kinkFrame.numCrossings) _ _)

/-- The smoothing against the directions is one circle with a source and a sink. -/
def markedIso : SmoothingIso marked
    (kinkCode.disorientedSmoothing kinkFrame.toCode.2 (curlState false)) where
  circle :=
    { toFun := PEmpty.elim
      invFun := fun C => False.elim (by
        have h : ∀ C : kinkCode.UnmarkedCircle kinkFrame.toCode.2 (curlState false), False := by
          decide +kernel
        exact h C)
      left_inv := fun c => c.elim
      right_inv := fun C => False.elim (by
        have h : ∀ C : kinkCode.UnmarkedCircle kinkFrame.toCode.2 (curlState false), False := by
          decide +kernel
        exact h C) }
  source := ⟨fun _ => curlCrossing, fun _ => (), fun _ => rfl, fun c => (eq_curlCrossing c).symm⟩
  sink := ⟨fun _ => curlCrossing, fun _ => (), fun _ => rfl, fun c => (eq_curlCrossing c).symm⟩
  interval_source _ b := by
    refine Prod.ext (eq_curlCrossing _) ?_
    have h : ∀ x, (kinkCode.stateInterval kinkFrame.toCode.2 (curlState false) x).2 = x.2 := by
      decide +kernel
    exact h (curlCrossing, b)

/-- The value of a dart in a list by its position at the crossing. -/
def dartValue {α : Type} (l : Fin 4 → α) (d : kinkCode.Dart) : α := l d.2

/-- The joins of the addition of the curl. -/
abbrev AddJoin : TwoPoint strandCode kinkCode → TwoPoint strandCode kinkCode → Prop :=
  ActJoin (L := strand false) (L' := kink true false)
    (loop false) noPieces (loopStrand false).region (loopStrand false).seam
    (loopStrand false).isRegionGluing (loopKink true false).region (loopKink true false).seam
    (loopKink true false).isRegionGluing fun _ _ => False

/-- The seams of the addition of the curl. -/
abbrev addMate :
    RecordMark strandFrame flatState ⊕ RecordMark kinkFrame (curlState true) →
      RecordMark strandFrame flatState ⊕ RecordMark kinkFrame (curlState true) :=
  actMate (L := strand false) (L' := kink true false)
    (loop false) noPieces (loopStrand false).region (loopStrand false).seam
    (loopStrand false).isRegionGluing (loopKink true false).region (loopKink true false).seam
    (loopKink true false).isRegionGluing id

theorem addJoin_iff (p q : TwoPoint strandCode kinkCode) :
    AddJoin p q ↔ ∃ u d, (d.2 = 0 ∨ d.2 = 3) ∧ p = inl (inr u) ∧ q = inr (inl d) := by
  have hloop : ∀ a b : (loop false).SeamLoop (solo (strand false)), a = b := by decide +kernel
  have hnone : IsEmpty (Fin kinkFrame.arcs.loops) :=
    ⟨fun c => Fin.elim0 (Fin.cast (by decide +kernel) c)⟩
  have hon : ∀ z (d : Fin (∑ i,
      (pieces (kink true false) noPieces i).numCrossings) × ZMod 4),
      (loop false).toPlanarArcCode.toArcDiagram.OnStrand
        (pieces (kink true false) noPieces) false (inl z)
        (ArcDiagram.dartPoint (pieces (kink true false) noPieces) d) →
      d.2 = 0 ∨ d.2 = 3 := by decide +kernel
  have hat : ∀ (d : kinkCode.Dart), d.2 = 0 ∨ d.2 = 3 → ∃ z,
      (loop false).toPlanarArcCode.toArcDiagram.OnStrand
        (pieces (kink true false) noPieces) false (inl z)
        (ArcDiagram.dartPoint (pieces (kink true false) noPieces) d) ∧
      Quotient.mk _ (inl z) =
        (seamAt (loop false) (strand false) (0 : Fin 2) (by decide +kernel)).1 := by decide +kernel
  constructor
  · rintro (⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨x, -, -⟩ | ⟨x, y, hxy, -, -⟩)
    · rcases u with ⟨c, i⟩ | u
      · exact (Fin.cast numCrossings_strandFrame c).elim0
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
    rcases hk : (loop false).loopKind (solo (strand false)) (loopStrand false).seam u with
      (l | ⟨j, l⟩) | δ
    · exact l.elim0
    · fin_cases j; exact l.elim0
    · exact ⟨δ, hk, hz'.trans (congrArg Subtype.val (hloop _ δ))⟩

/-- A point of the strand to one on the circle of the curl. -/
def addJump : TwoPoint strandCode kinkCode → TwoPoint strandCode kinkCode
  | inl (inr _) => inr (inl (curlDart 0))
  | inr (inl d) => if d.2 = 0 ∨ d.2 = 3 then inl (inr strandLoop) else inr (inl d)
  | p => p

theorem addJump_spec (p : TwoPoint strandCode kinkCode) :
    addJump p = p ∨ AddJoin p (addJump p) ∨ AddJoin (addJump p) p := by
  rcases p with (d | u) | (d | v)
  · exact .inl rfl
  · exact .inr (.inl ((addJoin_iff _ _).2 ⟨u, _, .inl rfl, rfl, rfl⟩))
  · by_cases hd : d.2 = 0 ∨ d.2 = 3
    · refine .inr (.inr ?_)
      simp only [addJump, if_pos hd]
      exact (addJoin_iff _ _).2 ⟨_, d, hd, rfl, rfl⟩
    · exact .inl (if_neg hd)
  · exact .inl rfl

/-- The regions of the addition of the curl. -/
def addLabel : PointLabelling addMate AddJoin Bool :=
  .ofReach (Sum.elim (fun _ => true) (Sum.elim (dartValue ![true, false, false, true]) fun _ => true))
    (fun b : Bool => inr (inl (curlDart (if b then 0 else 1))))
    addJump 5 (by decide +kernel)
    (fun p q h => by
      obtain ⟨u, d, hd, rfl, rfl⟩ := (addJoin_iff p q).1 h
      obtain ⟨c, i⟩ := d
      rcases hd with rfl | rfl <;> rfl)
    addJump_spec (by decide +kernel) (by decide +kernel)

/-- The curves of the addition of the curl. -/
def addCurve : PointLabelling addMate (fun _ _ => False) (Option Bool) :=
  .ofReach (Sum.elim (fun _ => none)
      (Sum.elim (dartValue ![some true, some false, some false, some true]) fun _ => none))
    (fun | none => inl (inr strandLoop)
         | some b => inr (inl (curlDart (if b then 0 else 1))))
    id 4 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

theorem isSeamPairing_addMate : IsSeamPairing (stateMate addMate) := by
  have : IsEmpty (EndMark (strandCode.disorientedSmoothing strandFrame.toCode.2 flatState)
      (kinkCode.disorientedSmoothing kinkFrame.toCode.2 (curlState true))) :=
    ⟨fun m => m.elim
      (Sum.elim (fun x => (Fin.cast numCrossings_strandFrame x.1).elim0)
        fun x => (Fin.cast numCrossings_strandFrame x.1).elim0)
      (Sum.elim (fun x => not_isDisoriented_true x.1 x.2) fun x => not_isDisoriented_true x.1 x.2)⟩
  exact ⟨fun m => isEmptyElim m, fun m => isEmptyElim m⟩

/-- The surface that adds the curl is the disc beside the strand. -/
theorem addSurface_isHomeomorphic :
    (stateSurface isSeamPairing_addMate AddJoin).IsHomeomorphic
      (cup.carry strandIso splitIso) := by
  have hno : ∀ m : EndMark (strandCode.disorientedSmoothing strandFrame.toCode.2 flatState)
      (kinkCode.disorientedSmoothing kinkFrame.toCode.2 (curlState true)), False := fun m =>
    m.elim
      (Sum.elim (fun x => (Fin.cast numCrossings_strandFrame x.1).elim0)
        fun x => (Fin.cast numCrossings_strandFrame x.1).elim0)
      (Sum.elim (fun x => not_isDisoriented_true x.1 x.2) fun x => not_isDisoriented_true x.1 x.2)
  refine stateSurface_isHomeomorphic_of_labels _ addLabel addCurve
    (fun | none => true | some b => b) (by decide +kernel)
    { toFun := fun z => (hno z.1).elim
      invFun := PEmpty.elim
      left_inv := fun z => (hno z.1).elim
      right_inv := fun z => z.elim }
    (fun m => (hno m).elim) (by decide +kernel) (by decide +kernel)
    (fun z => (hno z.1).elim) ?_ (fun _ => rfl)
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  decide +kernel

/-- The saddle of the curl. -/
abbrev curlSaddle :=
  kinkCode.saddleSurface kinkFrame.toCode.2 (curlState false) (curlState true)

/-- The joins of that saddle. -/
abbrev SaddleJoin (p q : TwoPoint kinkCode kinkCode) : Prop := ∃ x, p = inl x ∧ q = inr x

/-- The seams of that saddle. -/
abbrev saddleSeams := kinkCode.saddleMate kinkFrame.toCode.2 (curlState false) (curlState true)

/-- The regions of the saddle. -/
def saddleLabel : PointLabelling saddleSeams SaddleJoin Bool :=
  .ofReach (Sum.elim
      (Sum.elim (dartValue ![true, false, false, true]) fun _ => true)
      (Sum.elim (dartValue ![true, false, false, true]) fun _ => true))
    (fun b : Bool => inl (inl (curlDart (if b then 0 else 1)))) Sum.swap 6 (by decide +kernel)
    (by decide +kernel)
    (fun p => by rcases p with x | x; exacts [.inr (.inl ⟨x, rfl, rfl⟩), .inr (.inr ⟨x, rfl, rfl⟩)])
    (by decide +kernel) (by decide +kernel)

/-- The curves of the saddle. -/
def saddleCurve : PointLabelling saddleSeams (fun _ _ => False) (Bool × Bool) :=
  .ofReach (Sum.elim
      (Sum.elim (dartValue ![(true, false), (false, false), (false, false), (true, false)])
        fun _ => (true, false))
      (Sum.elim (dartValue ![(true, true), (false, true), (false, true), (true, true)])
        fun _ => (true, true)))
    (fun x => if x.2 then inr (inl (curlDart (if x.1 then 0 else 1)))
      else inl (inl (curlDart (if x.1 then 0 else 1))))
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

local instance : Fintype (kinkCode.disorientedSmoothing kinkFrame.toCode.2
    (curlState false)).Source :=
  Subtype.fintype fun c => IsDisoriented kinkFrame (curlState false) c

/-- The saddle of the curl splits the marked circle. -/
theorem curlSaddle_isHomeomorphic :
    curlSaddle.IsHomeomorphic (splitting.carry markedIso splitIso) := by
  have hone : ∀ z z' : PairingSeam
      (kinkCode.disorientedSmoothing kinkFrame.toCode.2 (curlState false))
      (kinkCode.disorientedSmoothing kinkFrame.toCode.2 (curlState true)), z = z' := by
    rintro ⟨(s | t) | (s | t), hm⟩ ⟨(s' | t') | (s' | t'), hm'⟩
    all_goals first
      | exact absurd hm Bool.false_ne_true
      | exact absurd hm' Bool.false_ne_true
      | exact (not_isDisoriented_true s.1 s.2).elim
      | exact (not_isDisoriented_true s'.1 s'.2).elim
      | exact Subtype.ext (congrArg (fun c => inl (inr c))
          ((eq_curlCrossing t).trans (eq_curlCrossing t').symm))
  have hside : ∀ b, saddleLabel.label (markPoint (endKey (⟨inl (inr curlCrossing), rfl⟩ :
      PairingSeam (kinkCode.disorientedSmoothing kinkFrame.toCode.2 (curlState false))
        (kinkCode.disorientedSmoothing kinkFrame.toCode.2 (curlState true))).1) b) =
      (splitting.carry markedIso splitIso).regionOf (inr (inr ((), b))) := by
    decide +kernel
  refine stateSurface_isHomeomorphic_of_labels _ saddleLabel saddleCurve
    Prod.fst (by decide +kernel)
    { toFun := fun _ => ()
      invFun := fun _ => ⟨inl (inr curlCrossing), rfl⟩
      left_inv := fun z => hone _ z
      right_inv := fun _ => rfl }
    (fun _ => rfl) (by decide +kernel) (by decide +kernel) ?_ ?_ (fun _ => rfl)
  · intro z b
    obtain rfl := hone z ⟨inl (inr curlCrossing), rfl⟩
    exact hside b
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  decide +kernel

/-- The only crossing of the curl. -/
abbrev curlZero : Fin kinkFrame.numCrossings := Fin.cast (by decide +kernel) (0 : Fin 1)

theorem eq_flatState (t : Fin strandFrame.numCrossings → Bool) : t = flatState :=
  funext fun c => (Fin.cast numCrossings_strandFrame c).elim0

theorem eq_curlState (t : Fin kinkFrame.numCrossings → Bool) : t = curlState (t curlZero) := by
  have : Subsingleton (Fin kinkFrame.numCrossings) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide +kernel)
  exact funext fun c => congrArg t (Subsingleton.elim c curlZero)

theorem stateHeight_curlState :
    kinkCode.stateHeight kinkFrame.toCode.2 (curlState true) = 0 ∧
      kinkCode.stateHeight kinkFrame.toCode.2 (curlState false) = -1 := by decide +kernel

theorem stateHeight_flatState (t : Fin strandFrame.numCrossings → Bool) :
    strandCode.stateHeight strandFrame.toCode.2 t = 0 :=
  Finset.sum_eq_zero fun c _ => (Fin.cast numCrossings_strandFrame c).elim0

theorem eq_true_of_stateHeight {t : Fin kinkFrame.numCrossings → Bool}
    (h : kinkCode.stateHeight kinkFrame.toCode.2 t = 0) : t = curlState true := by
  obtain hb | hb := Bool.eq_false_or_eq_true (t curlZero)
  · rw [eq_curlState t, hb]
  · rw [eq_curlState t, hb] at h
    exact absurd (stateHeight_curlState.2.symm.trans h) (by decide)

theorem eq_false_of_stateHeight {t : Fin kinkFrame.numCrossings → Bool}
    (h : kinkCode.stateHeight kinkFrame.toCode.2 t = -1) : t = curlState false := by
  obtain hb | hb := Bool.eq_false_or_eq_true (t curlZero)
  · rw [eq_curlState t, hb] at h
    exact absurd (stateHeight_curlState.1.symm.trans h) (by decide)
  · rw [eq_curlState t, hb]

/-- The layers of the curl are empty outside the heights `-1` and `0`. -/
theorem stateHeight_cases (t : Fin kinkFrame.numCrossings → Bool) :
    kinkCode.stateHeight kinkFrame.toCode.2 t = 0 ∨
      kinkCode.stateHeight kinkFrame.toCode.2 t = -1 := by
  rw [eq_curlState t]
  cases t curlZero
  exacts [.inr stateHeight_curlState.2, .inl stateHeight_curlState.1]

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The sign of the saddle of the curl. -/
abbrev edgeSign : Rˣ :=
  (-1) ^ kinkCode.laterDisoriented kinkFrame.toCode.2 (curlState false) curlZero

theorem edgeMap_curl :
    kinkCode.edgeMap kinkFrame.toCode.2 R ω (curlState false) (curlState true) =
      (edgeSign R : R) • DisCob.ofSurface curlSaddle := by
  have : Subsingleton (Fin kinkFrame.numCrossings) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide +kernel)
  refine (Fintype.sum_eq_single curlZero fun c hc =>
      absurd (Subsingleton.elim c _) hc).trans ((if_pos ⟨rfl, funext fun c =>
        by
        rw [Subsingleton.elim c curlZero]
        exact (Function.update_self (f := curlState false) curlZero true).symm⟩).trans ?_)
  simp [edgeSign]

theorem ofSurface_curlSaddle :
    (DisCob.ofSurface curlSaddle : stateObject R ω kinkFrame (curlState false) ⟶
      stateObject R ω kinkFrame (curlState true)) =
      markedIso.toIso.inv ≫ DisCob.ofSurface splitting ≫ splitIso.toIso.hom :=
  (congrArg DisCob.ofCobordism (Quotient.sound curlSaddle_isHomeomorphic :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _)

theorem ofSurface_addSurface :
    (DisCob.ofSurface (stateSurface isSeamPairing_addMate AddJoin) :
        stateObject R ω strandFrame flatState ⟶ stateObject R ω kinkFrame (curlState true)) =
      strandIso.toIso.inv ≫ DisCob.ofSurface cup ≫ splitIso.toIso.hom :=
  (congrArg DisCob.ofCobordism (Quotient.sound addSurface_isHomeomorphic :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
    (SmoothingIso.ofSurface_carry _ _ _)

variable {R ω}

/-- The matrix with one given entry. -/
def single {X Y : OrientedTangleDiagram []} {a₀ : Fin X.numCrossings → Bool}
    {b₀ : Fin Y.numCrossings → Bool} (f : stateObject R ω X a₀ ⟶ stateObject R ω Y b₀) (a b) :
    stateObject R ω X a ⟶ stateObject R ω Y b :=
  if h : a₀ = a ∧ b₀ = b then h.1 ▸ h.2 ▸ f else 0

theorem single_self {X Y : OrientedTangleDiagram []} {a₀ : Fin X.numCrossings → Bool}
    {b₀ : Fin Y.numCrossings → Bool} (f : stateObject R ω X a₀ ⟶ stateObject R ω Y b₀) :
    single f a₀ b₀ = f := by
  rw [single, dif_pos ⟨rfl, rfl⟩]

theorem single_of_not {X Y : OrientedTangleDiagram []} {a₀ : Fin X.numCrossings → Bool}
    {b₀ : Fin Y.numCrossings → Bool} {f : stateObject R ω X a₀ ⟶ stateObject R ω Y b₀} {a b}
    (h : ¬ (a₀ = a ∧ b₀ = b)) : single f a b = 0 := dif_neg h

variable (R ω)

/-- **The removal of a negative curl from a circle**: over every ring and for every `ω` the map
that adds the curl has a homotopy inverse. -/
theorem exists_homotopyEquiv :
    ∃ e : HomotopyEquiv (recordComplex R ω kinkFrame) (recordComplex R ω strandFrame),
      IsKinkMap (D := loop false) (T := noPieces) (J := (loopStrand false).region)
        (ν := (loopStrand false).seam) (hJ := (loopStrand false).isRegionGluing)
        (J' := (loopKink true false).region) (ν' := (loopKink true false).seam)
        (hJ' := (loopKink true false).isRegionGluing) true false e.inv := by
  obtain ⟨g, h, hιg, hdg, hdh, hgh⟩ := exists_retraction (R := R) (ω := ω) (edgeSign R)
  let I : stateObject R ω strandFrame flatState ⟶ stateObject R ω kinkFrame (curlState true) :=
    DisCob.ofSurface (stateSurface isSeamPairing_addMate AddJoin)
  let G : stateObject R ω kinkFrame (curlState true) ⟶ stateObject R ω strandFrame flatState :=
    splitIso.toIso.inv ≫ g ≫ strandIso.toIso.hom
  let H : stateObject R ω kinkFrame (curlState true) ⟶ stateObject R ω kinkFrame (curlState false) :=
    splitIso.toIso.inv ≫ h ≫ markedIso.toIso.hom
  let Dd := kinkCode.edgeMap kinkFrame.toCode.2 R ω (curlState false) (curlState true)
  have hI : I = strandIso.toIso.inv ≫ DisCob.ofSurface cup ≫ splitIso.toIso.hom :=
    ofSurface_addSurface R ω
  have hD : Dd = markedIso.toIso.inv ≫ ((edgeSign R : R) • DisCob.ofSurface splitting) ≫
      splitIso.toIso.hom := by
    simp only [Dd, edgeMap_curl, ofSurface_curlSaddle, Linear.smul_comp, Linear.comp_smul]
  have hIG : I ≫ G = 𝟙 _ := by
    simp only [hI, G, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hιg, Iso.inv_hom_id]
  have hDG : Dd ≫ G = 0 := by
    simp only [hD, G, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hdg, Limits.zero_comp,
      Limits.comp_zero]
  have hDH : Dd ≫ H = 𝟙 _ := by
    simp only [hD, H, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hdh, Iso.inv_hom_id]
  have hGH : G ≫ I + H ≫ Dd = 𝟙 _ := by
    have e := congrArg (fun x => splitIso.toIso.inv ≫ x ≫ splitIso.toIso.hom) hgh
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      Iso.inv_hom_id] at e
    simp only [hI, hD, G, H, Category.assoc, Iso.hom_inv_id_assoc]
    exact e
  let K (i j : ℤ) : (recordComplex R ω kinkFrame).X i ⟶ (recordComplex R ω kinkFrame).X j :=
    fun s t => single (-H) s.1 t.1
  let F (r : ℤ) : (recordComplex R ω kinkFrame).X r ⟶ (recordComplex R ω strandFrame).X r :=
    fun s a => single G s.1 a.1
  let In (r : ℤ) : (recordComplex R ω strandFrame).X r ⟶ (recordComplex R ω kinkFrame).X r :=
    fun a s => single I a.1 s.1
  have hd : ∀ i, (recordComplex R ω kinkFrame).d i (i + 1) =
      kinkCode.cubeDifferential kinkFrame.toCode.2 R ω i :=
    fun i => CochainComplex.of_d _ _ i
  have h₀ := stateHeight_curlState
  have hempty : ∀ r : ℤ, r ≠ 0 → IsEmpty (strandCode.StateLayer strandFrame.toCode.2 r) :=
    fun r hr => ⟨fun a => hr (a.2.symm.trans (stateHeight_flatState a.1))⟩
  have hone : IsEmpty (kinkCode.StateLayer kinkFrame.toCode.2 1) := ⟨fun s => by
    have := stateHeight_cases s.1; have := s.2; omega⟩
  have htwo : IsEmpty (kinkCode.StateLayer kinkFrame.toCode.2 (-2)) := ⟨fun s => by
    have := stateHeight_cases s.1; have := s.2; omega⟩
  let tt : kinkCode.StateLayer kinkFrame.toCode.2 0 := ⟨curlState true, h₀.1⟩
  let ff : kinkCode.StateLayer kinkFrame.toCode.2 (-1) := ⟨curlState false, h₀.2⟩
  let pt : strandCode.StateLayer strandFrame.toCode.2 0 := ⟨flatState, stateHeight_flatState _⟩
  have htt : ∀ s, s = tt := fun s => Subtype.ext (eq_true_of_stateHeight s.2)
  have hff : ∀ s, s = ff := fun s => Subtype.ext (eq_false_of_stateHeight s.2)
  have hpt : ∀ a, a = pt := fun a => Subtype.ext (eq_flatState a.1)
  let pF := recordComplex R ω strandFrame
  let pK := recordComplex R ω kinkFrame
  let A := stateObject R ω kinkFrame (curlState true) ⟶ stateObject R ω kinkFrame (curlState true)
  let B := stateObject R ω kinkFrame (curlState false) ⟶
    stateObject R ω kinkFrame (curlState false)
  have hd₁ : pK.d (-1) 0 = kinkCode.cubeDifferential kinkFrame.toCode.2 R ω (-1) := hd (-1)
  have hFd : ∀ i, F i ≫ pF.d i (i + 1) = pK.d i (i + 1) ≫ F (i + 1) := fun i => by
    rw [hd]
    ext s a
    have ha := a.2.symm.trans (stateHeight_flatState a.1)
    obtain rfl : i = -1 := by omega
    refine ((Mat_.comp_apply _ _ _ _).trans
      (Finset.sum_eq_zero fun x _ => (hempty _ (by decide)).elim x)).trans ?_
    refine Eq.symm ((Mat_.comp_apply _ _ _ _).trans
      ((Fintype.sum_eq_single tt fun x hx => absurd (htt x) hx).trans ?_))
    obtain rfl : s = ff := hff s
    obtain rfl : a = pt := hpt a
    exact (congrArg (Dd ≫ ·) (single_self G)).trans hDG
  have hId : ∀ i, In i ≫ pK.d i (i + 1) = pF.d i (i + 1) ≫ In (i + 1) := fun i => by
    ext a s
    obtain rfl : i = 0 := a.2.symm.trans (stateHeight_flatState a.1)
    exact hone.elim s
  let φ : pK ⟶ pF :=
    { f := F, comm' := fun i j hij => by obtain rfl : i + 1 = j := hij; exact hFd i }
  let ψ : pF ⟶ pK :=
    { f := In, comm' := fun i j hij => by obtain rfl : i + 1 = j := hij; exact hId i }
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    ext i a a'
    obtain rfl : i = 0 := a.2.symm.trans (stateHeight_flatState a.1)
    obtain rfl : a = pt := hpt a
    obtain rfl : a' = pt := hpt a'
    refine Eq.trans ?_ (Mat_.id_apply_self (pF.X 0) pt).symm
    refine ((Mat_.comp_apply (In 0) (F 0) pt pt).trans
      (Fintype.sum_eq_single tt fun x hx => absurd (htt x) hx)).trans ?_
    exact (congrArg₂ (· ≫ ·) (single_self I) (single_self G)).trans hIG
  have hcomm : ∀ i, F i ≫ In i = dNext i K + prevD i K + 𝟙 _ := fun i => by
    ext s t
    obtain rfl | rfl : i = 0 ∨ i = -1 := by
      rcases stateHeight_cases s.1 with h' | h'
      exacts [.inl (s.2.symm.trans h'), .inr (s.2.symm.trans h')]
    · obtain rfl : s = tt := htt s
      obtain rfl : t = tt := htt t
      have e₁ : ((F 0 ≫ In 0) tt tt : A) = G ≫ I := by
        refine ((Mat_.comp_apply (F 0) (In 0) tt tt).trans
          (Fintype.sum_eq_single pt fun x hx => absurd (hpt x) hx)).trans ?_
        exact congrArg₂ (· ≫ ·) (single_self G) (single_self I)
      have e₂ : (prevD 0 K tt tt : A) = -H ≫ Dd := by
        rw [prevD_eq K (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl), hd₁]
        refine ((Mat_.comp_apply _ _ _ _).trans
          (Fintype.sum_eq_single ff fun x hx => absurd (hff x) hx)).trans ?_
        exact (congrArg (· ≫ Dd) (single_self (-H))).trans (Preadditive.neg_comp _ _)
      have e₃ : (dNext 0 K tt tt : A) = 0 := by
        rw [dNext_eq K (show (ComplexShape.up ℤ).Rel 0 1 from rfl)]
        exact (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ => hone.elim x)
      have key : ∀ a b c : stateObject R ω kinkFrame (curlState true) ⟶
          stateObject R ω kinkFrame (curlState true),
          a = 0 → b = -H ≫ Dd → c = 𝟙 _ → G ≫ I = a + b + c := by
        rintro a b c rfl rfl rfl
        rw [← hGH]
        abel
      exact e₁.trans (key _ _ _ e₃ e₂ (Mat_.id_apply_self (pK.X 0) tt))
    · obtain rfl : s = ff := hff s
      obtain rfl : t = ff := hff t
      have e₁ : ((F (-1) ≫ In (-1)) ff ff : B) = 0 :=
        (Mat_.comp_apply (F (-1)) (In (-1)) ff ff).trans
          (Finset.sum_eq_zero fun x _ => (hempty _ (by decide)).elim x)
      have e₂ : (prevD (-1) K ff ff : B) = 0 := by
        rw [prevD_eq K (show (ComplexShape.up ℤ).Rel (-2) (-1) from rfl)]
        exact (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ => htwo.elim x)
      have e₃ : (dNext (-1) K ff ff : B) = Dd ≫ (-H) := by
        rw [dNext_eq K (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl), hd₁]
        refine ((Mat_.comp_apply _ _ _ _).trans
          (Fintype.sum_eq_single tt fun x hx => absurd (htt x) hx)).trans ?_
        exact congrArg (Dd ≫ ·) (single_self (-H))
      have key : ∀ a b c : stateObject R ω kinkFrame (curlState false) ⟶
          stateObject R ω kinkFrame (curlState false),
          a = Dd ≫ (-H) → b = 0 → c = 𝟙 _ → 0 = a + b + c := by
        rintro a b c rfl rfl rfl
        rw [Preadditive.comp_neg, hDH, add_zero]
        exact (neg_add_cancel _).symm
      exact e₁.trans (key _ _ _ e₃ e₂ (Mat_.id_apply_self (pK.X (-1)) ff))
  refine ⟨{
      hom := φ
      inv := ψ
      homotopyHomInvId :=
        { hom := K
          zero := fun i j w => ?_
          comm := hcomm }
      homotopyInvHomId := Homotopy.ofEq hψφ }, ?_⟩
  · ext s t
    refine single_of_not fun ⟨hs, ht⟩ => w ?_
    have hi := s.2.symm.trans ((congrArg _ hs.symm).trans h₀.1)
    have hj := t.2.symm.trans ((congrArg _ ht.symm).trans h₀.2)
    show j + 1 = i
    omega
  · intro a a'
    obtain rfl : a = flatState := eq_flatState a
    have hneg : ∀ c, decide ((kink true false).sign c ≠ 1) = true := by decide +kernel
    have hhole : ∀ t : Fin kinkFrame.numCrossings → Bool,
        (∀ c, holeState (kink true false) noPieces t c =
          decide ((kink true false).sign c ≠ 1)) ↔ t = curlState true := fun t => by
      rw [eq_curlState t]
      cases t curlZero <;> decide +kernel
    by_cases ha : a' = curlState true
    · subst ha
      refine .inl ⟨⟨fun z => z.1.elim0, (hhole _).2 rfl⟩,
        .inl ⟨by decide +kernel, isSeamPairing_addMate, ?_⟩⟩
      unfold chainEntry
      refine (dif_pos (h₀.1.trans (stateHeight_flatState _).symm)).trans ?_
      exact single_self I
    · refine .inr ⟨fun hk => ha ((hhole a').1 hk.2), ?_⟩
      unfold chainEntry
      split_ifs with hh
      · exact single_of_not fun h' => ha h'.2.symm
      · rfl

end CurlRemoval

end ClarkMorrisonWalker

end
