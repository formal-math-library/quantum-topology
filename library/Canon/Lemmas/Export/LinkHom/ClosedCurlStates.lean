/-
The two states of the closed curl, carried to their smoothings without marks.
-/
import Canon.BarNatan.Bracket
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Export.LinkHom.AlternatingFunctor
import Canon.Lemmas.ClarkMorrisonWalker.CurlFlip
import Canon.Lemmas.ClarkMorrisonWalker.GlueLabels
import Canon.Lemmas.ClarkMorrisonWalker.LabelledSurface
import Canon.Lemmas.Export.LinkHom.ClosedCurl
import Canon.Lemmas.Export.LinkHom.SeamlessFunctor

/-!
# The states of the closed curl

For the closed curl with the state `0` at the oriented resolution the edge of the formal cube is
the saddle without seams and that of the disoriented cube the saddle to a marked circle.  Turning
the circle of the curl round at the one state and a seam into the marked circle at the other carry
the first to the second, over every ring and unit.

## Main results

* `Export.ClosedCurl.stateIso`: the isomorphisms at the states.
* `Export.ClosedCurl.stateIso_comm`: they carry edge to edge.
-/

noncomputable section

namespace Export.ClosedCurl

open CategoryTheory BarNatan ClarkMorrisonWalker Sum Diagram.PD CurlPictures CurlMerge CurlFlip

set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

/-- The closed curl whose state `0` is the oriented resolution. -/
abbrev curl : OrientedTangleDiagram [] := diagram false

/-- Its code. -/
abbrev curlCode : Diagram.PD := curl.toCode.1

/-- The directions of its code. -/
abbrev curlOut : curlCode.Orientation := curl.toCode.2

/-- Its two states: `false` the resolution along the directions. -/
abbrev curlState (b : Bool) : curl.State := fun _ => b

/-- A dart at the crossing. -/
abbrev curlDart (i : ZMod 4) : curlCode.Dart := (⟨0, by decide⟩, i)

/-- The crossing is the only one. -/
theorem curlCrossing_eq (c : Fin curl.numCrossings) :
    c = (⟨0, by decide⟩ : Fin curl.numCrossings) := by
  revert c
  decide

/-- A state is given by its value at the crossing. -/
theorem eq_curlState (s : curl.State) : s = curlState (s ⟨0, by decide⟩) :=
  funext fun c => congrArg s (curlCrossing_eq c)

/-- The oriented resolution has no marks. -/
theorem not_isDisorientedAt (c : curlCode.Crossing) :
    ¬ curlCode.IsDisorientedAt curlOut (curlState false) c := by
  revert c
  decide +kernel

/-- The oriented resolution is two circles, `true` the outer one. -/
def splitIso : SmoothingIso two (curlCode.disorientedSmoothing curlOut (curlState false)) where
  circle :=
    { toFun := fun b : Bool => ⟨curlCode.dartCircle (curlState false)
          (curlDart (if b then 0 else 1)), fun d hd => (not_isDisorientedAt d.1 hd).elim⟩
      invFun := fun C => decide (curlCode.dartCircle (curlState false) (curlDart 0) = C.1)
      left_inv := by
        have h : ∀ b : Bool, decide (curlCode.dartCircle (curlState false) (curlDart 0) =
            curlCode.dartCircle (curlState false) (curlDart (if b then 0 else 1))) = b := by
          decide +kernel
        exact h
      right_inv := by
        have h : ∀ C : curlCode.UnmarkedCircle curlOut (curlState false),
            curlCode.dartCircle (curlState false) (curlDart (if decide
              (curlCode.dartCircle (curlState false) (curlDart 0) = C.1) then 0 else 1)) = C.1 := by
          decide +kernel
        exact fun C => Subtype.ext (h C) }
  source :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisorientedAt c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisorientedAt c.1 c.2).elim }
  sink :=
    { toFun := PEmpty.elim
      invFun := fun c => (not_isDisorientedAt c.1 c.2).elim
      left_inv := fun c => c.elim
      right_inv := fun c => (not_isDisorientedAt c.1 c.2).elim }
  interval_source s := s.elim

/-- The crossing is a mark of the other resolution. -/
def curlMark : {c : curlCode.Crossing // curlCode.IsDisorientedAt curlOut (curlState true) c} :=
  ⟨⟨0, by decide⟩, by decide +kernel⟩

/-- It is the only mark. -/
theorem eq_curlMark : ∀ c, c = curlMark := fun c =>
  Subtype.ext ((curlCrossing_eq c.1).trans (curlCrossing_eq _).symm)

/-- No circle of that resolution is without marks. -/
theorem isEmpty_unmarked : ∀ _C : curlCode.UnmarkedCircle curlOut (curlState true), False := by
  decide +kernel

/-- The other resolution is one circle with a source and a sink. -/
def markedIso : SmoothingIso marked (curlCode.disorientedSmoothing curlOut (curlState true)) where
  circle := ⟨PEmpty.elim, fun C => (isEmpty_unmarked C).elim, fun c => c.elim,
    fun C => (isEmpty_unmarked C).elim⟩
  source := ⟨fun _ => curlMark, fun _ => (), fun _ => rfl, fun c => (eq_curlMark c).symm⟩
  sink := ⟨fun _ => curlMark, fun _ => (), fun _ => rfl, fun c => (eq_curlMark c).symm⟩
  interval_source _ b := by
    refine Prod.ext (eq_curlMark _) ?_
    have h : ∀ x, (curlCode.stateInterval curlOut (curlState true) x).2 = x.2 := by
      decide +kernel
    exact h (curlMark, b)

/-- The loop of a smoothing through a dart. -/
def dartLoop (s : curl.State) (i : ZMod 4) : (curl.smoothing s).Loop :=
  inr (inr ⟨Quotient.mk _ (inl (inr ⟨⟨0, by decide⟩, i⟩)), fun y _ hy => by
    obtain ⟨q, -⟩ := ArcDiagram.exists_eq_inl_inl_of_substSeam_eq hy
    exact q.elim0⟩)

/-- The outer circle of the oriented smoothing runs through the darts `0` and `3`, the inner one
through `1` and `2`. -/
theorem dartLoop_eq : ∀ i : ZMod 4, dartLoop (curlState false) i =
    dartLoop (curlState false) (if i = 1 ∨ i = 2 then 1 else 0) := by
  intro i
  refine congrArg inr (congrArg inr (Subtype.ext (Quotient.sound ?_)))
  revert i
  decide +kernel

/-- The circles of the oriented smoothing, `true` the outer one. -/
def loopsA : SmoothingIso two
    (DisorientedSmoothing.ofCircles (curl.smoothing (curlState false)).Loop) where
  circle :=
    { toFun := fun b : Bool => dartLoop (curlState false) (if b then 0 else 1)
      invFun := fun l => decide (dartLoop (curlState false) 0 = l)
      left_inv := by
        have h : ∀ b : Bool, decide (dartLoop (curlState false) 0 =
            dartLoop (curlState false) (if b then 0 else 1)) = b := by decide +kernel
        exact h
      right_inv := by
        have h : ∀ b : Bool, decide (dartLoop (curlState false) 0 =
            dartLoop (curlState false) (if b then 0 else 1)) = b := by decide +kernel
        have hinj : Function.Injective fun b : Bool =>
            dartLoop (curlState false) (if b then 0 else 1) := fun b b' e =>
          ((h b).symm.trans (congrArg (fun l => decide (dartLoop (curlState false) 0 = l)) e)).trans
            (h b')
        intro l
        obtain ⟨b, rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).2
          ⟨hinj, by decide +kernel⟩).2 l
        exact congrArg (fun c : Bool => dartLoop (curlState false) (if c then 0 else 1)) (h b) }
  source := Equiv.refl PEmpty
  sink := Equiv.refl PEmpty
  interval_source s := s.elim

/-- The circle of the other smoothing. -/
def loopsB : SmoothingIso one
    (DisorientedSmoothing.ofCircles (curl.smoothing (curlState true)).Loop) where
  circle :=
    { toFun := fun _ => dartLoop (curlState true) 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by
        have h : ∀ l l' : (curl.smoothing (curlState true)).Loop, l = l' := by decide +kernel
        exact fun l => h _ l }
  source := Equiv.refl PEmpty
  sink := Equiv.refl PEmpty
  interval_source s := s.elim

variable {S S' T T' : DisorientedSmoothing} {Y : DisorientedSurface S T} {σ : SmoothingIso S S'}
  {τ : SmoothingIso T T'}

local instance [Fintype Y.Region] : Fintype (Y.carry σ τ).Region :=
  inferInstanceAs (Fintype Y.Region)

local instance [DecidableEq Y.Region] : DecidableEq (Y.carry σ τ).Region :=
  inferInstanceAs (DecidableEq Y.Region)

local instance (a : curl.State) : Fintype (curlCode.StateMark curlOut a) :=
  @instFintypeProd _ _ (Subtype.fintype fun c => curlCode.IsDisorientedAt curlOut a c) _

/-- The side of the seam of the outer circle at the crossing. -/
def outerSide : Bool := false

/-- The value of a dart in a list by its position at the crossing. -/
def dartValue {α : Type} (l : Fin 4 → α) (d : curlCode.Dart) : α := l d.2

/-- The regions of the saddle, named by their sides of the seam. -/
def saddleLabel : PointLabelling (curlCode.saddleMate curlOut (curlState false) (curlState true))
    (fun p q => ∃ x, p = inl x ∧ q = inr x) Bool :=
  .ofReach (Sum.elim
      (Sum.elim (dartValue ![outerSide, !outerSide, !outerSide, outerSide]) fun _ => outerSide)
      (Sum.elim (dartValue ![outerSide, !outerSide, !outerSide, outerSide]) fun _ => outerSide))
    (fun b : Bool => inl (inl (curlDart (if b == outerSide then 0 else 1)))) Sum.swap 6
    (by decide +kernel)
    (by decide +kernel)
    (fun p => by rcases p with x | x; exacts [.inr (.inl ⟨x, rfl, rfl⟩), .inr (.inr ⟨x, rfl, rfl⟩)])
    (by decide +kernel) (by decide +kernel)

/-- The curves of the saddle. -/
def saddleCurve : PointLabelling (curlCode.saddleMate curlOut (curlState false) (curlState true))
    (fun _ _ => False) (Bool × Bool) :=
  .ofReach (Sum.elim
      (Sum.elim (dartValue ![(outerSide, false), (!outerSide, false), (!outerSide, false),
        (outerSide, false)]) fun _ => (outerSide, false))
      (Sum.elim (dartValue ![(outerSide, true), (!outerSide, true), (!outerSide, true),
        (outerSide, true)]) fun _ => (outerSide, true)))
    (fun x => if x.2 then inr (inl (curlDart (if x.1 == outerSide then 0 else 1)))
      else inl (inl (curlDart (if x.1 == outerSide then 0 else 1))))
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl)
    (by decide +kernel) (by decide +kernel)

local instance (b : Bool) :
    Fintype (curlCode.disorientedSmoothing curlOut (curlState b)).Source :=
  Subtype.fintype fun c => curlCode.IsDisorientedAt curlOut (curlState b) c

/-- The saddle of the disoriented cube merges the two circles to the marked one. -/
theorem saddle_isHomeomorphic :
    (curlCode.saddleSurface curlOut (curlState false) (curlState true)).IsHomeomorphic
      ((merging outerSide).carry splitIso markedIso) := by
  let z₀ : PairingSeam (curlCode.disorientedSmoothing curlOut (curlState false))
      (curlCode.disorientedSmoothing curlOut (curlState true)) := ⟨inr (inl curlMark), rfl⟩
  have hone : ∀ z, z = z₀ := by
    rintro ⟨(s | t) | (s | t), hm⟩
    all_goals first
      | exact absurd hm Bool.false_ne_true
      | exact (not_isDisorientedAt s.1 s.2).elim
      | exact (not_isDisorientedAt t.1 t.2).elim
      | exact Subtype.ext (congrArg (fun c => inr (inl c)) (eq_curlMark s))
  have hside : ∀ b, saddleLabel.label (markPoint (endKey z₀.1) b) =
      ((merging outerSide).carry splitIso markedIso).regionOf (inr (inr ((), b))) := by
    decide +kernel
  refine stateSurface_isHomeomorphic_of_labels _ saddleLabel saddleCurve
    Prod.fst (by decide +kernel)
    { toFun := fun _ => ()
      invFun := fun _ => z₀
      left_inv := fun z => (hone z).symm
      right_inv := fun _ => rfl }
    (fun _ => rfl) (by decide +kernel) (by decide +kernel) ?_ ?_ (fun _ => rfl)
  · intro z b
    obtain rfl := hone z
    exact hside b
  intro r
  rw [Nat.card_eq_fintype_card]
  revert r
  decide +kernel

/-- The saddle of the formal cube is the saddle without seams. -/
theorem pants_isHomeomorphic :
    (pants.carry loopsA loopsB).IsHomeomorphic (LinkHom.seamlessSurface
      (DottedCobordism.ofCobordism (curl.cubeCob (curlState false) (curlState true)))) := by
  have : IsEmpty (pants.carry loopsA loopsB).Seam := inferInstanceAs (IsEmpty PEmpty)
  refine LinkHom.isHomeomorphic_seamlessSurface _ _ (F := Empty) Empty.elim
    (fun a => a.elim) (fun a => a.elim) (fun r => .inl ⟨inr (inl (dartLoop _ 0)), rfl⟩)
    (fun x y => iff_of_true rfl ?_) ?_ ?_ ?_
  · have h : ∀ x y, y ∈ (curl.cubeCob (curlState false) (curlState true)).cls x := by
      decide +kernel
    exact (curl.cubeCob (curlState false) (curlState true)).mem_cls.1 (h x y)
  · have h : ∀ x, (DottedCobordism.ofCobordism
        (curl.cubeCob (curlState false) (curlState true))).toCobordism.weight x = -1 := by
      decide +kernel
    exact fun x => Eq.trans rfl (h x).symm
  · exact fun x => rfl
  · rw [show (DottedCobordism.ofCobordism (curl.cubeCob (curlState false) (curlState true))).closed
      = 0 by decide +kernel]
    rfl

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The edge of the formal cube, seamless. -/
theorem seamless_edge :
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map ((Cob3l.quotient 0).map
        (cubeEdge curl.cubeFreeMap Fin.instLinearOrder (curlState false) (curlState true))) =
      (DisCob.smoothingIso loopsA).inv ≫ DisCob.ofSurface pants ≫
        (DisCob.smoothingIso loopsB).hom := by
  have he : cubeEdge curl.cubeFreeMap Fin.instLinearOrder (curlState false) (curlState true) =
      curl.cubeFreeMap (curlState false) (curlState true) := by
    rw [cubeEdge, if_pos (by decide), show cubeSign Fin.instLinearOrder (curlState false)
      (curlState true) = 1 by decide +kernel, one_smul]
  rw [he]
  refine (LinkHom.seamlessCob_map_homMk R ω _).trans
    (Eq.trans ?_ (DisCob.ofSurface_carry loopsA loopsB pants))
  exact congrArg DisCob.ofCobordism (Quotient.sound pants_isHomeomorphic.symm)

/-- The sign of the saddle. -/
abbrev edgeSign : Rˣ :=
  (-1) ^ curlCode.laterDisoriented curlOut (curlState false) ⟨0, by decide⟩

/-- The edge of the disoriented cube. -/
theorem disoriented_edge :
    curlCode.edgeMap curlOut R ω (curlState false) (curlState true) =
      (edgeSign R : R) • ((DisCob.smoothingIso splitIso).inv ≫
        DisCob.ofSurface (merging outerSide) ≫ (DisCob.smoothingIso markedIso).hom) := by
  refine Eq.trans ?_ (congrArg ((edgeSign R : R) • ·) ((congrArg DisCob.ofCobordism
    (Quotient.sound saddle_isHomeomorphic)).trans (DisCob.ofSurface_carry _ _ _)))
  refine (Fintype.sum_eq_single (⟨0, by decide⟩ : curlCode.Crossing) fun c hc =>
      absurd (curlCrossing_eq c) hc).trans ((if_pos ⟨rfl, funext fun c => by
        rw [curlCrossing_eq c]
        exact (Function.update_self (f := curlState false) _ true).symm⟩).trans ?_)
  simp [edgeSign]
  rfl

/-- The isomorphisms at the two states. -/
def stateIso' : ∀ b : Bool,
    (DisCob.of (DisorientedSmoothing.ofCircles (curl.smoothing (curlState b)).Loop) :
      DisCob R ω) ≅ DisCob.of (curlCode.disorientedSmoothing curlOut (curlState b))
  | false => (DisCob.smoothingIso loopsA).symm ≪≫ flipIso outerSide ≪≫
      DisCob.smoothingIso splitIso
  | true => (DisCob.smoothingIso loopsB).symm ≪≫
      markedEquiv outerSide (edgeSign R * (seamUnit outerSide ω)⁻¹) ≪≫
        DisCob.smoothingIso markedIso

/-- The isomorphism at a state. -/
def stateIso (s : curl.State) :
    (DisCob.of (DisorientedSmoothing.ofCircles (curl.smoothing s).Loop) : DisCob R ω) ≅
      DisCob.of (curlCode.disorientedSmoothing curlOut s) :=
  eqToIso (by rw [← eq_curlState s]) ≪≫ stateIso' R ω (s ⟨0, by decide⟩) ≪≫
    eqToIso (by rw [← eq_curlState s])

/-- The isomorphism at the state of one value. -/
theorem stateIso_curlState (b : Bool) : stateIso R ω (curlState b) = stateIso' R ω b := by
  simp [stateIso]

/-- **The isomorphisms carry edge to edge.** -/
theorem stateIso_comm (s t : curl.State) (h : IsCubeEdge s t) :
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map ((Cob3l.quotient 0).map
        (cubeEdge curl.cubeFreeMap Fin.instLinearOrder s t)) ≫ (stateIso R ω t).hom =
      (stateIso R ω s).hom ≫ curlCode.edgeMap curlOut R ω s t := by
  obtain ⟨rfl, rfl⟩ : s = curlState false ∧ t = curlState true := by revert s t; decide
  rw [stateIso_curlState, stateIso_curlState]
  refine (congrArg (· ≫ _) (seamless_edge R ω)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (disoriented_edge R ω)).symm)
  simp only [stateIso', markedEquiv, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Linear.smul_comp, Linear.comp_smul]
  rw [reassoc_of% (pants_comp_toMarkedAt (R := R) (ω := ω) outerSide), Linear.smul_comp,
    Linear.comp_smul, smul_smul, ← Units.val_mul, inv_mul_cancel_right, Category.assoc]

end Export.ClosedCurl

end
