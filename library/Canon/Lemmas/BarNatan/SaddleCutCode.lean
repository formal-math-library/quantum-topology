/-
The diagram outside a window with two arcs and outside small disks around the crossings.
-/
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.SaddleCut
import Canon.Lemmas.BarNatan.SubstAssoc

/-!
# The code of a saddle cut

The arcs and regions of a cut are those of a planar arc diagram with a hole for the window and
one for each crossing.  When two arcs fill the window and a crossing each other hole, the curves
of the composite are the curves of the ends and darts under the arcs outside and in the window.

## Main definitions and results

* `BarNatan.SaddleCut.code`: the diagram outside the disks.
* `BarNatan.SaddleCut.IsWindowTangle`: two arcs that fill a window.
* `BarNatan.SaddleCut.throughEquiv`: the closed curves through the seams of the composite.
* `BarNatan.SaddleCut.through_dartPlace`: its arcs.
-/

noncomputable section

open CombinatorialMapB

namespace BarNatan.SaddleCut

open ArcDiagram

/-- The ends of a window: alternately incoming and outgoing. -/
abbrev windowString (a : Bool) : List Bool := [a, !a, a, !a]

variable {X : OrientedTangleDiagram []} (C : SaddleCut X)

/-- The strings around the holes: the window's first. -/
abbrev strings : Fin (X.numCrossings + 1) → List Bool :=
  withActiveString (windowString C.enters) X.crossingStrings

/-- The marked points outside the disks. -/
abbrev CodeEnd : Type :=
  ArcEnd (Fin (X.numCrossings + 1)) (fun i => (C.strings i).length) ([] : List Bool).length

/-- An end of the window or a dart, as a marked point at the holes. -/
def slot : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4) ≃ C.CodeEnd where
  toFun := Sum.elim (fun q => Sum.inr ⟨0, q⟩) fun d => Sum.inr ⟨d.1.succ, d.2⟩
  invFun := Sum.elim (fun q => Fin.elim0 q) fun y =>
    Fin.cases (motive := fun i => Fin (C.strings i).length →
        Fin 4 ⊕ (Fin X.numCrossings × ZMod 4))
      (fun q => Sum.inl q) (fun j p => Sum.inr (j, p)) y.1 y.2
  left_inv x := by rcases x with q | d <;> rfl
  right_inv x := by
    rcases x with q | ⟨i, p⟩
    · exact Fin.elim0 q
    · cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

theorem rotPerm_slot (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    rotPerm _ _ _ (C.slot x) = C.slot (windowRot x) := by
  rcases x with q | ⟨j, p⟩
  · exact congrArg (fun a : Fin 4 => (Sum.inr ⟨0, a⟩ : C.CodeEnd)) (finRotate_apply q)
  · exact congrArg (fun a : Fin 4 => (Sum.inr ⟨j.succ, a⟩ : C.CodeEnd))
      (finRotate_apply (p : Fin 4))

theorem isStart_slot (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    isStart C.strings [] (C.slot x) = C.start x := by
  rcases x with q | ⟨j, p⟩
  · rw [C.start_inl]
    show (!(windowString C.enters).get q) = _
    revert q
    cases C.enters <;> decide
  · rw [C.start_inr]
    exact OrientedTangleDiagram.isStart_dartString_eq (s := [])
      (fun j p => X.start (Sum.inr ⟨j, p⟩)) (Sum.inr ⟨j, p⟩)

/-- The arcs outside the disks. -/
def codeArcs : ArcDiagram (Fin (X.numCrossings + 1)) (fun i => (C.strings i).length)
    ([] : List Bool).length where
  pair z := C.slot (C.next (C.slot.symm z))
  pair_pair z := by simp [C.next_next]
  pair_ne z h := by
    have h' := congrArg C.start (congrArg C.slot.symm h)
    rw [Equiv.symm_apply_apply, C.start_next] at h'
    exact Bool.not_ne_self _ h'
  loops := C.loops

theorem pair_slot (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    C.codeArcs.pair (C.slot x) = C.slot (C.next x) :=
  congrArg C.slot (congrArg C.next (C.slot.symm_apply_apply x))

/-- The number of a marked point at the end `0` of a hole. -/
def firstEnd : ∀ i : Fin (X.numCrossings + 1), Fin (C.strings i).length :=
  Fin.cases (motive := fun i => Fin (C.strings i).length) (0 : Fin 4) fun _ => (0 : Fin 4)

/-- The region at a marked point at the holes. -/
def codeRegion (z : C.CodeEnd) : Fin C.regions := C.region (C.slot.symm z)

/-- The region at the base points. -/
def codeBase (c : Option (Fin (X.numCrossings + 1))) : Fin C.regions :=
  c.elim C.outer fun i => C.codeRegion (Sum.inr ⟨i, C.firstEnd i⟩)

theorem isRegions_code :
    C.codeArcs.IsRegions C.regions C.codeRegion C.codeBase C.sides := by
  refine isRegions_of_forall_exists_regionCoboundary_eq (fun z => ?_)
    ⟨fun q => Fin.elim0 q, fun i p hp => ?_⟩ (fun f hf hl => C.connected f (fun x => ?_) hl)
    fun z hz m => ?_
  · obtain ⟨x, rfl⟩ := C.slot.surjective z
    show C.region (C.slot.symm _) = C.region (C.slot.symm _)
    rw [pair_slot, rotPerm_slot, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact C.face x
  · cases i using Fin.cases with
    | zero => exact congrArg (fun a => C.codeRegion (Sum.inr ⟨0, a⟩)) (Fin.ext hp)
    | succ j => exact congrArg (fun a => C.codeRegion (Sum.inr ⟨j.succ, a⟩)) (Fin.ext hp)
  · have h := hf (C.slot x)
    simpa only [codeRegion, pair_slot, Equiv.symm_apply_apply] using h
  · have hsum : ∀ i, ∑ p : Fin (C.strings i).length, z (Sum.inr ⟨i, p⟩) = 0 := by
      intro i
      have h := sum_mul_eq_zero_of_mem_oneCycles hz
        (fun x => if circle x = some i then 1 else 0) fun x => by rw [circle_rotPerm]
      rw [Fintype.sum_sum_type, Fintype.sum_sigma,
        Fintype.sum_eq_single i fun i' hi' => Finset.sum_eq_zero fun p _ => by
          show (if some i' = some i then (1 : ZMod 2) else 0) * _ = 0
          rw [if_neg (Option.some_injective _ |>.ne hi'), zero_mul]] at h
      simpa [circle] using h
    obtain ⟨f, hf, hm⟩ := C.potential (fun x => z (C.slot x))
      (fun x => by
        show z (C.slot (C.next x)) = z (C.slot x)
        rw [← pair_slot, show C.codeArcs.pair (C.slot x) = C.codeArcs.pairPerm (C.slot x)
            from rfl,
          apply_of_mem_oneCycles C.codeArcs.pair_pair C.codeArcs.pair_ne hz, CharTwo.neg_eq])
      (fun c => hsum c.succ) (hsum 0) m
    refine ⟨f, Prod.ext (funext fun x => ?_) (funext hm)⟩
    obtain ⟨x, rfl⟩ := C.slot.surjective x
    show f (C.codeRegion (C.slot x)) + f (C.codeRegion (C.codeArcs.pair (C.slot x))) = z (C.slot x)
    simpa only [codeRegion, pair_slot, Equiv.symm_apply_apply] using hf x

/-- The diagram outside the window and the small disks around the crossings. -/
def code : OrientedPlanarArcCode (Fin (X.numCrossings + 1)) C.strings [] :=
  .mk (.mk C.codeArcs C.regions C.codeRegion C.codeBase C.sides C.isRegions_code) C.left
    C.left_mem fun z => by
      obtain ⟨x, rfl⟩ := C.slot.surjective z
      show isStart C.strings [] (C.codeArcs.pair (C.slot x)) = _
      rw [pair_slot, isStart_slot, isStart_slot, C.start_next]

/-- Two arcs fill a window: no crossing, no closed curve, the ends are paired by `τ` and the
regions at the ends are numbered by `ρ`. -/
structure IsWindowTangle {a : Bool} (L : OrientedTangleDiagram (windowString a))
    (τ : Fin 4 → Fin 4) (ρ : Fin 4 → Fin 3) : Prop where
  /-- It has no crossing. -/
  numCrossings_eq : L.numCrossings = 0
  /-- It has no closed curve. -/
  loops_eq : L.arcs.loops = 0
  /-- The ends that the arcs join. -/
  pair_end : ∀ q, L.arcs.pair (Sum.inl q) = Sum.inl (τ q)
  /-- Every region is at an end. -/
  exists_end : ∀ r, ∃ q, L.region (Sum.inl q) = r
  /-- The numbers of the regions at the ends. -/
  number_eq : ∀ q q' : Fin 4, L.region (Sum.inl q) = L.region (Sum.inl q') → ρ q = ρ q'

/-- Two parallel arcs fill a window. -/
theorem isWindowTangle_flat (a : Bool) :
    IsWindowTangle (OrientedTangleDiagram.flat a) ![3, 2, 1, 0] ![0, 1, 0, 2] := by
  refine ⟨rfl, rfl, ?_, ?_, fun q q' h => h⟩
  · intro q
    fin_cases q <;> rfl
  · show ∀ r : Fin 3, ∃ q : Fin 4, TangleDiagram.parallel.region (Sum.inl q) = r
    intro r
    fin_cases r
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]

/-- Two arcs that turn back fill a window. -/
theorem isWindowTangle_turnback (a : Bool) :
    IsWindowTangle (OrientedTangleDiagram.turnback a) ![1, 0, 3, 2] ![0, 1, 2, 1] := by
  refine ⟨rfl, rfl, ?_, ?_, fun q q' h => h⟩
  · intro q
    fin_cases q <;> rfl
  · show ∀ r : Fin 3, ∃ q : Fin 4, TangleDiagram.turnback.region (Sum.inl q) = r
    intro r
    fin_cases r
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

namespace IsWindowTangle

variable {a : Bool} {L : OrientedTangleDiagram (windowString a)} {τ : Fin 4 → Fin 4}
  {ρ : Fin 4 → Fin 3} (h : IsWindowTangle L τ ρ)

include h

theorem involutive : Function.Involutive τ := fun q => by
  have h' := congrArg L.arcs.pair (h.pair_end q)
  rw [L.arcs.pair_pair, h.pair_end] at h'
  exact (Sum.inl_injective h').symm

theorem apply_ne (q : Fin 4) : τ q ≠ q := fun e =>
  L.arcs.pair_ne (Sum.inl q) ((h.pair_end q).trans (congrArg Sum.inl e))

theorem isEmpty_crossings : IsEmpty (Fin L.numCrossings) := by
  rw [h.numCrossings_eq]
  infer_instance

theorem isEmpty_loops : IsEmpty (Fin L.arcs.loops) := by
  rw [h.loops_eq]
  infer_instance

end IsWindowTangle

variable (L : OrientedTangleDiagram (windowString C.enters)) {τ : Fin 4 → Fin 4}
  {ρ : Fin 4 → Fin 3} (h : IsWindowTangle L τ ρ)

/-- The pieces: `L` in the window, the crossings in the other holes. -/
abbrev fill : ∀ i, OrientedTangleDiagram (C.strings i) := withActive L X.holePieces

/-- A marked point of the composite before the seams are closed. -/
abbrev Point : Type :=
  SubstEnd (Fin (X.numCrossings + 1)) (fun i => (C.strings i).length) ([] : List Bool).length
    (fun i => Fin (C.fill L i).numCrossings) fun _ _ => 4

/-- The crossings of the composite. -/
def sigmaCrossing : Fin X.numCrossings ≃ Σ i, Fin (C.fill L i).numCrossings where
  toFun j := ⟨j.succ, (0 : Fin 1)⟩
  invFun y := Fin.cases (motive := fun i => Fin (C.fill L i).numCrossings → Fin X.numCrossings)
    (fun c => h.isEmpty_crossings.elim c) (fun j _ => j) y.1 y.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, c⟩
    cases i using Fin.cases with
    | zero => exact h.isEmpty_crossings.elim c
    | succ j =>
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl

/-- The place of a dart in the composite. -/
def dartPlace (d : Fin X.numCrossings × ZMod 4) : C.Point L :=
  Sum.inr ⟨d.1.succ, Sum.inr ⟨(0 : Fin 1), d.2⟩⟩

/-- The end or dart that a marked point of the composite stands at. -/
def pointBase : C.Point L → Fin 4 ⊕ (Fin X.numCrossings × ZMod 4) :=
  Sum.elim (fun z => C.slot.symm z) fun y =>
    Sum.elim (fun p => C.slot.symm (Sum.inr ⟨y.1, p⟩))
      (fun w : Σ _ : Fin (C.fill L y.1).numCrossings, Fin 4 =>
        Fin.cases (motive := fun i => Fin (C.fill L i).numCrossings → Fin 4 →
            Fin 4 ⊕ (Fin X.numCrossings × ZMod 4))
          (fun _ p => Sum.inl p) (fun j _ p => Sum.inr (j, p)) y.1 w.1 w.2) y.2

theorem pointBase_slot (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    C.pointBase L (Sum.inl (C.slot x)) = x := C.slot.symm_apply_apply x

theorem pointBase_dartPlace (d : Fin X.numCrossings × ZMod 4) :
    C.pointBase L (C.dartPlace L d) = Sum.inr d := rfl

include h in
/-- The marked points that the seams fix are the darts. -/
theorem exists_dartPlace_eq {z : C.Point L} (hz : substSeam z = z) :
    ∃ d, C.dartPlace L d = z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩
  · exact Fin.elim0 q
  · exact absurd hz Sum.inr_ne_inl
  · exact absurd hz Sum.inl_ne_inr
  · cases i using Fin.cases with
    | zero => exact h.isEmpty_crossings.elim c
    | succ j =>
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨(j, p), rfl⟩

theorem substSeam_dartPlace (d : Fin X.numCrossings × ZMod 4) :
    substSeam (C.dartPlace L d) = C.dartPlace L d := rfl

/-- The arcs of the composite before the seams are closed. -/
abbrev fillArc : C.Point L → C.Point L :=
  substArc C.code.toPlanarArcCode.toArcDiagram fun i => (C.fill L i).arcs

theorem fillArc_involutive : Function.Involutive (C.fillArc L) := substArc_involutive _ _

/-- The curves of the composite. -/
abbrev fillCurve : Setoid (C.Point L) :=
  curveSetoid (C.fillArc_involutive L) substSeam_involutive

/-- The curves of the ends and darts. -/
abbrev endCurve : Setoid (Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :=
  curveSetoid C.next_involutive (windowSeam_involutive h.involutive)

theorem fillArc_slot (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    C.fillArc L (Sum.inl (C.slot x)) = Sum.inl (C.slot (C.next x)) :=
  congrArg Sum.inl (C.pair_slot x)

include h in
theorem fillArc_window (q : Fin 4) :
    C.fillArc L (Sum.inr ⟨0, Sum.inl q⟩) = Sum.inr ⟨0, Sum.inl (τ q)⟩ :=
  congrArg (fun y : ArcEnd (Fin L.numCrossings) (fun _ => 4) 4 => (Sum.inr ⟨0, y⟩ : C.Point L))
    (h.pair_end q)

theorem fillArc_piece (j : Fin X.numCrossings) (p : Fin 4) :
    C.fillArc L (Sum.inr ⟨j.succ, Sum.inl p⟩) = C.dartPlace L (j, p) :=
  congrArg (fun y : ArcEnd (Fin 1) (fun _ => 4) 4 => (Sum.inr ⟨j.succ, y⟩ : C.Point L))
    (X.holePieces_pair j p).1

theorem fillArc_dartPlace (d : Fin X.numCrossings × ZMod 4) :
    C.fillArc L (C.dartPlace L d) = Sum.inr ⟨d.1.succ, Sum.inl d.2⟩ :=
  congrArg (fun y : ArcEnd (Fin 1) (fun _ => 4) 4 => (Sum.inr ⟨d.1.succ, y⟩ : C.Point L))
    (X.holePieces_pair d.1 d.2).2

include h in
/-- Every marked point lies on the curve of the outside marked point where it stands. -/
theorem fillCurve_pointBase (z : C.Point L) :
    (C.fillCurve L).r z (Sum.inl (C.slot (C.pointBase L z))) := by
  have hs : ∀ i p, (C.fillCurve L).r (Sum.inr ⟨i, Sum.inl p⟩ : C.Point L)
      (Sum.inl (C.slot (C.pointBase L (Sum.inr ⟨i, Sum.inl p⟩)))) := fun i p => by
    refine (C.fillCurve L).trans (curveSetoid_apply_seam _ _ _) ?_
    show (C.fillCurve L).r (Sum.inl (Sum.inr ⟨i, p⟩)) (Sum.inl (C.slot (C.slot.symm _)))
    rw [Equiv.apply_symm_apply]
  rcases z with z | ⟨i, (p | ⟨c, p⟩)⟩
  · show (C.fillCurve L).r _ (Sum.inl (C.slot (C.slot.symm z)))
    rw [Equiv.apply_symm_apply]
  · exact hs i p
  · cases i using Fin.cases with
    | zero =>
      exact h.isEmpty_crossings.elim c
    | succ j =>
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine (C.fillCurve L).trans (curveSetoid_apply_arc _ _ _) ?_
      rw [show (C.fillArc L (Sum.inr ⟨j.succ, Sum.inr ⟨(0 : Fin 1), p⟩⟩)) =
        Sum.inr ⟨j.succ, Sum.inl p⟩ from C.fillArc_dartPlace L (j, p)]
      exact hs j.succ p

include h in
theorem endCurve_pointBase {z w : C.Point L} (hzw : (C.fillCurve L).r z w) :
    (C.endCurve L h).r (C.pointBase L z) (C.pointBase L w) := by
  refine Quotient.exact (curveSetoid_eq_of_forall (C.fillArc_involutive L) substSeam_involutive
    (fun z => Quotient.mk (C.endCurve L h) (C.pointBase L z)) (fun z => ?_) (fun z => ?_) hzw)
  · refine Quotient.sound ((C.endCurve L h).symm ?_)
    rcases z with z | ⟨i, (p | ⟨c, p⟩)⟩
    · obtain ⟨x, rfl⟩ := C.slot.surjective z
      rw [fillArc_slot, pointBase_slot, pointBase_slot]
      exact curveSetoid_apply_arc _ _ x
    · cases i using Fin.cases with
      | zero =>
        erw [C.fillArc_window L h p]
        exact curveSetoid_apply_seam C.next_involutive (windowSeam_involutive h.involutive)
          (Sum.inl p)
      | succ j =>
        rw [C.fillArc_piece L j p]
        exact (C.endCurve L h).refl _
    · cases i using Fin.cases with
      | zero => exact h.isEmpty_crossings.elim c
      | succ j =>
        obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rw [show (Sum.inr ⟨j.succ, Sum.inr ⟨(0 : Fin 1), p⟩⟩ : C.Point L) =
          C.dartPlace L (j, p) from rfl, fillArc_dartPlace]
        exact (C.endCurve L h).refl _
  · refine congrArg (Quotient.mk _) ?_
    rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
    · exact Fin.elim0 q
    all_goals rfl

include h in
theorem fillCurve_slot {x y : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)}
    (hxy : (C.endCurve L h).r x y) :
    (C.fillCurve L).r (Sum.inl (C.slot x)) (Sum.inl (C.slot y)) := by
  refine Quotient.exact (curveSetoid_eq_of_forall C.next_involutive
    (windowSeam_involutive h.involutive)
    (fun x => Quotient.mk (C.fillCurve L) (Sum.inl (C.slot x))) (fun x => ?_) (fun x => ?_)
    hxy)
  · rw [← fillArc_slot]
    exact Quotient.sound ((C.fillCurve L).symm (curveSetoid_apply_arc _ _ _))
  · rcases x with q | d
    · refine Quotient.sound ((C.fillCurve L).symm ?_)
      refine (C.fillCurve L).trans (curveSetoid_apply_seam _ _ _)
        ((C.fillCurve L).trans (curveSetoid_apply_arc _ _ _) ?_)
      show (C.fillCurve L).r (C.fillArc L (Sum.inr ⟨0, Sum.inl q⟩)) _
      rw [C.fillArc_window L h]
      exact curveSetoid_apply_seam _ _ _
    · rfl

include h in
/-- **The curves of the composite are those of the ends and darts.** -/
theorem fillCurve_iff (z w : C.Point L) :
    (C.fillCurve L).r z w ↔ (C.endCurve L h).r (C.pointBase L z) (C.pointBase L w) :=
  ⟨C.endCurve_pointBase L h, fun hzw => (C.fillCurve L).trans (C.fillCurve_pointBase L h z)
    ((C.fillCurve L).trans (C.fillCurve_slot L h hzw)
      ((C.fillCurve L).symm (C.fillCurve_pointBase L h w)))⟩

/-- The curves of the composite, named by those of the ends and darts. -/
def curveEquiv : Quotient (C.endCurve L h) ≃ Quotient (C.fillCurve L) where
  toFun := Quotient.map (fun x => Sum.inl (C.slot x)) fun _ _ hxy => C.fillCurve_slot L h hxy
  invFun := Quotient.map (C.pointBase L) fun _ _ hzw => C.endCurve_pointBase L h hzw
  left_inv := Quotient.ind fun x => congrArg (Quotient.mk _) (C.pointBase_slot L x)
  right_inv := Quotient.ind fun z =>
    Quotient.sound ((C.fillCurve L).symm (C.fillCurve_pointBase L h z))

theorem curveEquiv_mk (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    C.curveEquiv L h (Quotient.mk _ x) = Quotient.mk _ (Sum.inl (C.slot x)) := rfl

include h in
theorem windowSeam_ne_iff (x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) :
    windowSeam τ x ≠ x ↔ ∃ q, x = Sum.inl q := by
  rcases x with q | d
  · exact iff_of_true (fun e => h.apply_ne q (Sum.inl_injective e)) ⟨q, rfl⟩
  · exact iff_of_false (fun e => e rfl) fun ⟨q, e⟩ => Sum.inr_ne_inl e

/-- The closed curves through the seams of the composite. -/
def throughEquiv : C.Through h.involutive ≃ C.code.SeamLoop (C.fill L) :=
  Equiv.subtypeEquiv (C.curveEquiv L h) <| Quotient.ind fun x => by
    constructor
    · intro hx z hz hfix
      obtain ⟨d, rfl⟩ := C.exists_dartPlace_eq L h hfix
      have hxd := C.endCurve_pointBase L h (Quotient.exact (hz.trans (C.curveEquiv_mk L h x)))
      rw [pointBase_dartPlace, pointBase_slot] at hxd
      exact hx (Sum.inr d) (Quotient.sound hxd) rfl
    · intro hx y hy hfix
      rcases y with q | d
      · exact ((C.windowSeam_ne_iff L h _).2 ⟨q, rfl⟩) hfix
      · exact hx (C.dartPlace L d) ((Quotient.sound (C.fillCurve_pointBase L h _)).trans
          (congrArg (C.curveEquiv L h) hy)) rfl

theorem throughEquiv_val {x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)}
    {c : C.Through h.involutive} (hx : Quotient.mk _ x = c.1) :
    Quotient.mk _ (Sum.inl (C.slot x)) = (C.throughEquiv L h c).1 :=
  congrArg (C.curveEquiv L h) hx

include h in
/-- An arc of the composite leads where the curve of the ends and darts does. -/
theorem through_dartPlace {d d' : Fin X.numCrossings × ZMod 4}
    (hd : through C.next (windowSeam τ) (Sum.inr d) = Sum.inr d') :
    through (C.fillArc L) substSeam (C.dartPlace L d) = C.dartPlace L d' := by
  have ha := C.fillArc_involutive L
  obtain ⟨d₁, h₁⟩ := C.exists_dartPlace_eq L h (b_through ha substSeam_involutive
    (C.substSeam_dartPlace L d))
  have hcurve := C.endCurve_pointBase L h (curveSetoid_through ha substSeam_involutive
    (C.substSeam_dartPlace L d))
  rw [← h₁, pointBase_dartPlace, pointBase_dartPlace] at hcurve
  rcases eq_or_eq_through_of_curveSetoid C.next_involutive (windowSeam_involutive h.involutive)
    (z := Sum.inr d) (y := Sum.inr d₁) rfl rfl hcurve with e | e
  · obtain rfl := Sum.inr_injective e
    exact absurd h₁.symm (through_ne ha substSeam_involutive (substArc_ne _ _)
      (C.substSeam_dartPlace L d₁))
  · rw [hd] at e
    rw [← h₁, Sum.inr_injective e]

end BarNatan.SaddleCut

end
