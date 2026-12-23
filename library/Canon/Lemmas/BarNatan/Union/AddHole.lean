/-
One more endless hole in a planar arc code.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.RecordUnion
import Canon.Lemmas.BarNatan.RegionSubstExists

/-!
# A still record in one more hole

An oriented planar arc code without ends gets one more hole without marked points in its outer
region, the second one.  Its composite with a record in that hole is the union of the composite
without it and of the record.

## Main definitions

* `BarNatan.OrientedPlanarArcCode.addHole`: the code with the extra hole.
* `BarNatan.OrientedPlanarArcCode.addHoleUnion`: its composites are unions.
-/

noncomputable section

namespace BarNatan

open ArcDiagram CombinatorialMapB

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}

/-- The strings of the still holes: none at the new one, then the old ones. -/
abbrev stillStrings (ss : Fin d → List Bool) : Fin (d + 1) → List Bool :=
  Fin.cons (α := fun _ => List Bool) [] ss

/-- The records in the still holes. -/
def withStill (Y : OrientedTangleDiagram []) (T : ∀ j, OrientedTangleDiagram (ss j)) :
    ∀ j, OrientedTangleDiagram (stillStrings ss j) :=
  Fin.cons (α := fun j => OrientedTangleDiagram (stillStrings ss j)) Y T

/-- The old holes among the new ones. -/
def oldHole : Fin (d + 1) → Fin (d + 2) :=
  Fin.cases 0 fun j => j.succ.succ

/-- The holes are the old ones and the new one. -/
def stillHoleEquiv : Fin (d + 1) ⊕ Fin 1 ≃ Fin (d + 2) where
  toFun := Sum.elim oldHole fun _ => Fin.succ 0
  invFun := Fin.cases (.inl 0) (Fin.cases (.inr 0) fun j => .inl j.succ)
  left_inv x := by
    rcases x with i | b
    · cases i using Fin.cases <;> rfl
    · obtain rfl : b = 0 := Subsingleton.elim _ _
      rfl
  right_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl

variable (s₀ ss) in
/-- The marked points at the old holes are all the marked points. -/
def stillEnd : ArcEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0 ≃
    ArcEnd (Fin (d + 2)) (fun i => (withActiveString s₀ (stillStrings ss) i).length) 0 where
  toFun := Sum.elim Sum.inl fun y =>
    Fin.cases (motive := fun i => Fin (withActiveString s₀ ss i).length →
        ArcEnd (Fin (d + 2)) (fun i => (withActiveString s₀ (stillStrings ss) i).length) 0)
      (fun p => .inr ⟨0, p⟩) (fun j p => .inr ⟨j.succ.succ, p⟩) y.1 y.2
  invFun := Sum.elim Sum.inl fun y =>
    Fin.cases (motive := fun i => Fin (withActiveString s₀ (stillStrings ss) i).length →
        ArcEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0)
      (fun p => .inr ⟨0, p⟩)
      (Fin.cases (motive := fun j => Fin (stillStrings ss j).length →
          ArcEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0)
        (fun p => Fin.elim0 p) (fun j p => .inr ⟨j.succ, p⟩)) y.1 y.2
  left_inv x := by
    rcases x with q | ⟨i, p⟩
    · rfl
    · cases i using Fin.cases <;> rfl
  right_inv x := by
    rcases x with q | ⟨i, p⟩
    · rfl
    · cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => exact Fin.elim0 p
        | succ j => rfl

theorem rotPerm_stillEnd (x) :
    stillEnd s₀ ss (rotPerm _ _ _ x) = rotPerm _ _ _ (stillEnd s₀ ss x) := by
  rcases x with q | ⟨i, p⟩
  · exact q.elim0
  · cases i using Fin.cases <;> rfl

theorem isStart_stillEnd (x) :
    isStart (withActiveString s₀ (stillStrings ss)) [] (stillEnd s₀ ss x) =
      isStart (withActiveString s₀ ss) [] x := by
  rcases x with q | ⟨i, p⟩
  · exact q.elim0
  · cases i using Fin.cases <;> rfl

namespace OrientedPlanarArcCode

variable (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])

/-- The arcs with the extra hole. -/
def addHoleArcs :
    ArcDiagram (Fin (d + 2)) (fun i => (withActiveString s₀ (stillStrings ss) i).length) 0 where
  pair x := stillEnd s₀ ss (D.toPlanarArcCode.toArcDiagram.pair ((stillEnd s₀ ss).symm x))
  pair_pair x := by simp [D.toPlanarArcCode.toArcDiagram.pair_pair]
  pair_ne x h := D.toPlanarArcCode.toArcDiagram.pair_ne _ ((Equiv.eq_symm_apply _).2 h)
  loops := D.toPlanarArcCode.toArcDiagram.loops

theorem addHoleArcs_pair (x) :
    D.addHoleArcs.pair (stillEnd s₀ ss x) =
      stillEnd s₀ ss (D.toPlanarArcCode.toArcDiagram.pair x) := by
  simp [addHoleArcs]

/-- The regions with the extra hole in the outer one. -/
theorem isRegions_addHole : D.addHoleArcs.IsRegions D.toPlanarArcCode.regions
    (fun x => D.toPlanarArcCode.region ((stillEnd s₀ ss).symm x))
    (fun c => c.elim (D.toPlanarArcCode.base none)
      (Fin.cases (D.toPlanarArcCode.base (some 0))
        (Fin.cases (D.toPlanarArcCode.base none) fun j => D.toPlanarArcCode.base (some j.succ))))
    D.toPlanarArcCode.sides := by
  obtain ⟨hd, hrot, ⟨-, hbase⟩, hconn, hcount⟩ := D.toPlanarArcCode.isRegions
  obtain ⟨hF, hP⟩ := numFaces_congr (D' := D.addHoleArcs) (stillEnd s₀ ss) rotPerm_stillEnd
    fun x => (D.addHoleArcs_pair x).symm
  have hcycles : ∀ {f : Equiv.Perm _} {g : Equiv.Perm _},
      (∀ x, stillEnd s₀ ss (f x) = g (stillEnd s₀ ss x)) →
        Diagram.numCycles g = Diagram.numCycles f := by
    intro f g h
    have hg : g = (stillEnd s₀ ss).permCongr f := by
      ext y
      rw [Equiv.permCongr_apply, h, Equiv.apply_symm_apply]
    rw [Diagram.numCycles_eq_numOrbits, Diagram.numCycles_eq_numOrbits, hg,
      ← numOrbits_image_permCongr (stillEnd s₀ ss) {f}, Set.image_singleton]
  refine ⟨?_, fun x => ?_, ⟨fun q => q.elim0, fun i p hp => ?_⟩,
    fun f hf hl => hconn f ?_ hl, ?_⟩
  · show Diagram.numCycles _ + _ = Diagram.numCycles _ + _
    rw [hF, hP, hcycles rotPerm_stillEnd,
      hcycles (f := D.toPlanarArcCode.toArcDiagram.pairPerm) (g := D.addHoleArcs.pairPerm) fun x =>
        (D.addHoleArcs_pair x).symm]
    exact hd
  · obtain ⟨x, rfl⟩ := (stillEnd s₀ ss).surjective x
    show D.toPlanarArcCode.region ((stillEnd s₀ ss).symm
      (rotPerm _ _ _ (D.addHoleArcs.pair (stillEnd s₀ ss x)))) = _
    rw [addHoleArcs_pair, ← rotPerm_stillEnd, Equiv.symm_apply_apply]
    exact (hrot x).trans (congrArg _ ((stillEnd s₀ ss).symm_apply_apply x).symm)
  · cases i using Fin.cases with
    | zero => exact hbase 0 p hp
    | succ j =>
      cases j using Fin.cases with
      | zero => exact Fin.elim0 p
      | succ j => exact hbase j.succ p hp
  · intro x
    have h := hf (stillEnd s₀ ss x)
    beta_reduce at h
    rwa [addHoleArcs_pair, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  · show _ + D.toPlanarArcCode.toArcDiagram.loops + 1 = _
    rw [hF, hP]
    exact hcount

/-- The code with one more hole, without marked points, in the outer region. -/
def addHole : OrientedPlanarArcCode (Fin (d + 2)) (withActiveString s₀ (stillStrings ss)) [] :=
  .mk (.mk D.addHoleArcs D.toPlanarArcCode.regions
    (fun x => D.toPlanarArcCode.region ((stillEnd s₀ ss).symm x))
    (fun c => c.elim (D.toPlanarArcCode.base none)
      (Fin.cases (D.toPlanarArcCode.base (some 0))
        (Fin.cases (D.toPlanarArcCode.base none) fun j => D.toPlanarArcCode.base (some j.succ))))
    D.toPlanarArcCode.sides D.isRegions_addHole) D.left D.left_mem
    fun x => by
      obtain ⟨y, rfl⟩ := (stillEnd s₀ ss).surjective x
      show isStart _ [] (D.addHoleArcs.pair (stillEnd s₀ ss y)) = _
      rw [addHoleArcs_pair, isStart_stillEnd, isStart_stillEnd]
      exact D.oriented y

section Pieces

variable (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))
  (Y : OrientedTangleDiagram [])

/-- The crossings of the old pieces and of the new one are those of all the pieces. -/
def stillCrossing :
    (Σ i, Fin (withActive L T i).numCrossings) ⊕ Fin Y.numCrossings ≃
      Σ i, Fin (withActive L (withStill Y T) i).numCrossings :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueSigma fun _ : Fin 1 => Fin Y.numCrossings).symm).trans
    (holeSum (F := fun i => Fin (withActive L (withStill Y T) i).numCrossings) stillHoleEquiv
      (Fin.cases (Equiv.refl _) fun _ => Equiv.refl _) fun _ => Equiv.refl _)

theorem stillCrossing_zero (c) :
    stillCrossing L T Y (.inl ⟨0, c⟩) = ⟨0, c⟩ := rfl

theorem stillCrossing_succ (j : Fin d) (c) :
    stillCrossing L T Y (.inl ⟨j.succ, c⟩) = ⟨j.succ.succ, c⟩ := rfl

theorem stillCrossing_new (c) :
    stillCrossing L T Y (.inr c) = ⟨Fin.succ 0, c⟩ := rfl

/-- The closed curves of the pieces. -/
def stillLoop :
    (Σ i, Fin (withActive L T i).arcs.loops) ⊕ Fin Y.arcs.loops ≃
      Σ i, Fin (withActive L (withStill Y T) i).arcs.loops :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueSigma fun _ : Fin 1 => Fin Y.arcs.loops).symm).trans
    (holeSum (F := fun i => Fin (withActive L (withStill Y T) i).arcs.loops) stillHoleEquiv
      (Fin.cases (Equiv.refl _) fun _ => Equiv.refl _) fun _ => Equiv.refl _)

/-- The ends in the pieces. -/
def stillPiece :
    (Σ i, ArcEnd (Fin (withActive L T i).numCrossings) (fun _ => 4)
        (withActiveString s₀ ss i).length) ⊕ ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0 ≃
      Σ i, ArcEnd (Fin (withActive L (withStill Y T) i).numCrossings) (fun _ => 4)
        (withActiveString s₀ (stillStrings ss) i).length :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueSigma fun _ : Fin 1 =>
      ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0).symm).trans
    (holeSum (F := fun i => ArcEnd (Fin (withActive L (withStill Y T) i).numCrossings) (fun _ => 4)
        (withActiveString s₀ (stillStrings ss) i).length) stillHoleEquiv
      (Fin.cases (Equiv.refl _) fun _ => Equiv.refl _) fun _ => Equiv.refl _)

/-- The ends of the composite with the extra piece. -/
def stillSubstEnd :
    SubstEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0
        (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4) ⊕
      ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0 ≃
    SubstEnd (Fin (d + 2)) (fun i => (withActiveString s₀ (stillStrings ss) i).length) 0
      (fun i => Fin (withActive L (withStill Y T) i).numCrossings) (fun _ _ => 4) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (stillEnd s₀ ss) (stillPiece L T Y))

theorem stillSubstEnd_substArc (z) :
    stillSubstEnd L T Y (Sum.map (substArc D.toPlanarArcCode.toArcDiagram
        fun i => (withActive L T i).arcs) Y.arcs.pair z) =
      substArc D.addHole.toPlanarArcCode.toArcDiagram
        (fun i => (withActive L (withStill Y T) i).arcs) (stillSubstEnd L T Y z) := by
  rcases z with (x | ⟨i, x⟩) | y
  · exact congrArg Sum.inl (D.addHoleArcs_pair x).symm
  · cases i using Fin.cases <;> rfl
  · rfl

theorem stillSubstEnd_substSeam (z) :
    stillSubstEnd L T Y (Sum.map substSeam id z) = substSeam (stillSubstEnd L T Y z) := by
  rcases z with ((q | ⟨i, p⟩) | ⟨i, p | c⟩) | (q | c)
  · rfl
  · cases i using Fin.cases <;> rfl
  · cases i using Fin.cases <;> rfl
  · cases i using Fin.cases <;> rfl
  · exact q.elim0
  · rfl

instance : IsEmpty (ClosedCurve Y.arcs.pair_pair
    (fun _ => rfl : Function.Involutive (id : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0 → _))) :=
  ⟨fun ⟨q, hq⟩ => by
    induction q using Quotient.inductionOn with
    | _ z => exact hq z rfl rfl⟩

/-- The curves through the seams are those without the extra piece. -/
def seamEquiv : D.SeamLoop (withActive L T) ≃ D.addHole.SeamLoop (withActive L (withStill Y T)) :=
  ((Equiv.sumEmpty _ (ClosedCurve Y.arcs.pair_pair
      (fun _ => rfl : Function.Involutive (id : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0 → _))
    )).symm.trans
    (closedCurveSum (substArc_involutive D.toPlanarArcCode.toArcDiagram
      fun i => (withActive L T i).arcs) substSeam_involutive Y.arcs.pair_pair fun _ => rfl)).trans
    (closedCurveEquiv (substArc_involutive D.addHole.toPlanarArcCode.toArcDiagram
      fun i => (withActive L (withStill Y T) i).arcs) substSeam_involutive _ _
      (stillSubstEnd L T Y) (D.stillSubstEnd_substArc L T Y) (stillSubstEnd_substSeam L T Y))

theorem mk_eq_seamEquiv_iff (z) (γ : D.SeamLoop (withActive L T)) :
    Quotient.mk _ (stillSubstEnd L T Y (.inl z)) = (D.seamEquiv L T Y γ).1 ↔
      Quotient.mk _ z = γ.1 := by
  refine (mk_eq_closedCurveEquiv_iff _ _ _ _ (stillSubstEnd L T Y)
    (D.stillSubstEnd_substArc L T Y) (stillSubstEnd_substSeam L T Y) (.inl z) _).trans ?_
  exact (mk_eq_closedCurveSum_iff (substArc_involutive D.toPlanarArcCode.toArcDiagram
      fun i => (withActive L T i).arcs) substSeam_involutive Y.arcs.pair_pair
    (fun _ => rfl : Function.Involutive (id : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0 → _))
    (.inl z) (.inl γ)).trans Sum.liftRel_inl_inl

end Pieces

section Union

variable (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))
  (Y : OrientedTangleDiagram [])

/-- The regions of the pieces. -/
def stillRegion :
    (Σ i, Fin (withActive L T i).regions) ⊕ Fin Y.regions ≃
      Σ i, Fin (withActive L (withStill Y T) i).regions :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueSigma fun _ : Fin 1 => Fin Y.regions).symm).trans
    (holeSum (F := fun i => Fin (withActive L (withStill Y T) i).regions) stillHoleEquiv
      (Fin.cases (Equiv.refl _) fun _ => Equiv.refl _) fun _ => Equiv.refl _)

/-- A region without the extra piece, among those with it. -/
def stillPieceRegion (w : D.PieceRegion (withActive L T)) :
    D.addHole.PieceRegion (withActive L (withStill Y T)) :=
  Sum.map id (fun y => stillRegion L T Y (.inl y)) w

/-- A colouring without the extra piece and one of the extra piece, together. -/
def stillColour (f : D.PieceRegion (withActive L T) → Bool) (g : Fin Y.regions → Bool)
    (w : D.addHole.PieceRegion (withActive L (withStill Y T))) : Bool :=
  Sum.elim (fun a => f (.inl a))
    (fun y => Sum.elim (fun y => f (.inr y)) g ((stillRegion L T Y).symm y)) w

variable {D L T Y} {m m₂ : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {J₂ : D.addHole.PieceRegion (withActive L (withStill Y T)) → Fin m₂}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {ν₂ : Fin (Fintype.card (D.addHole.SeamLoop (withActive L (withStill Y T)))) ≃
    D.addHole.SeamLoop (withActive L (withStill Y T))}
  (hJ : D.IsRegionGluing (withActive L T) J)
  (hJ₂ : D.addHole.IsRegionGluing (withActive L (withStill Y T)) J₂)

include hJ₂ in
/-- Colourings that agree along the seams are constant on the glued regions. -/
theorem stillColour_eq {f : D.PieceRegion (withActive L T) → Bool} {g : Fin Y.regions → Bool}
    (h₁ : ∀ i p, f (.inl (D.toPlanarArcCode.region (.inr ⟨i, p⟩))) =
      f (.inr ⟨i, (withActive L T i).region (rotPerm (Fin (withActive L T i).numCrossings) _
        (withActiveString s₀ ss i).length (.inl p))⟩))
    (h₂ : ∀ i, f (.inl (D.toPlanarArcCode.base (some i))) =
      f (.inr ⟨i, (withActive L T i).base none⟩))
    (h₃ : f (.inl (D.toPlanarArcCode.base none)) = g (Y.base none)) {w w'}
    (h : J₂ w = J₂ w') : D.stillColour L T Y f g w = D.stillColour L T Y f g w' := by
  refine hJ₂.2.2.2 _ (fun i p => ?_) (fun i => ?_) w w' h
  · cases i using Fin.cases with
    | zero => exact h₁ 0 p
    | succ j =>
      cases j using Fin.cases with
      | zero => exact Fin.elim0 p
      | succ j => exact h₁ j.succ p
  · cases i using Fin.cases with
    | zero => exact h₂ 0
    | succ j =>
      cases j using Fin.cases with
      | zero => exact h₃
      | succ j => exact h₂ j.succ

theorem stillColour_stillPieceRegion (f : D.PieceRegion (withActive L T) → Bool)
    (g : Fin Y.regions → Bool) (v : D.PieceRegion (withActive L T)) :
    D.stillColour L T Y f g (D.stillPieceRegion L T Y v) = f v := by
  rcases v with a | y
  · rfl
  · exact congrArg (Sum.elim (fun y => f (.inr y)) g)
      ((stillRegion L T Y).symm_apply_apply (.inl y))

include hJ hJ₂ in
/-- Regions glued without the extra piece are glued with it. -/
theorem stillPieceRegion_congr {w w'} (h : J w = J w') :
    J₂ (D.stillPieceRegion L T Y w) = J₂ (D.stillPieceRegion L T Y w') := by
  have key := hJ.2.2.2
    (fun v => decide (J₂ (D.stillPieceRegion L T Y v) = J₂ (D.stillPieceRegion L T Y w')))
    (fun i p => congrArg (fun r => decide (r = J₂ (D.stillPieceRegion L T Y w'))) (by
      cases i using Fin.cases with
      | zero => exact hJ₂.2.1 0 p
      | succ j => exact hJ₂.2.1 j.succ.succ p))
    (fun i => congrArg (fun r => decide (r = J₂ (D.stillPieceRegion L T Y w'))) (by
      cases i using Fin.cases with
      | zero => exact hJ₂.2.2.1 0
      | succ j => exact hJ₂.2.2.1 j.succ.succ)) w w' h
  exact of_decide_eq_true (key.trans (decide_eq_true rfl))

/-- The regions of the composite, among those of the composite with the extra piece. -/
def stillLeft (_hJ₂ : D.addHole.IsRegionGluing (withActive L (withStill Y T)) J₂) (r : Fin m) :
    Fin m₂ :=
  J₂ (D.stillPieceRegion L T Y (Function.surjInv hJ.1 r))

theorem stillLeft_apply (w : D.PieceRegion (withActive L T)) :
    stillLeft hJ hJ₂ (J w) = J₂ (D.stillPieceRegion L T Y w) :=
  stillPieceRegion_congr hJ hJ₂ (Function.surjInv_eq hJ.1 _)

variable (D L T Y) in
/-- The kinds of closed curves of the composite with the extra piece. -/
def stillKind :
    ((Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ i, Fin (withActive L T i).arcs.loops) ⊕
        D.SeamLoop (withActive L T)) ⊕ Fin Y.arcs.loops ≃
      (Fin D.addHole.toPlanarArcCode.toArcDiagram.loops ⊕
          Σ i, Fin (withActive L (withStill Y T) i).arcs.loops) ⊕
        D.addHole.SeamLoop (withActive L (withStill Y T)) where
  toFun
    | .inl (.inl (.inl a)) => .inl (.inl a)
    | .inl (.inl (.inr y)) => .inl (.inr (stillLoop L T Y (.inl y)))
    | .inl (.inr γ) => .inr (D.seamEquiv L T Y γ)
    | .inr l => .inl (.inr (stillLoop L T Y (.inr l)))
  invFun
    | .inl (.inl a) => .inl (.inl (.inl a))
    | .inl (.inr y) => Sum.map (fun y => .inl (.inr y)) id ((stillLoop L T Y).symm y)
    | .inr γ => .inl (.inr ((D.seamEquiv L T Y).symm γ))
  left_inv := by rintro (((a | y) | γ) | l) <;> simp
  right_inv := by
    rintro ((a | y) | γ)
    · rfl
    · obtain ⟨y | l, rfl⟩ := (stillLoop L T Y).surjective y <;> simp
    · simp

variable (ν ν₂) in
/-- The closed curves of the composite with the extra piece. -/
def stillLoopEquiv :
    Fin (D.composite (withActive L T) J ν hJ).arcs.loops ⊕ Fin Y.arcs.loops ≃
      Fin (D.addHole.composite (withActive L (withStill Y T)) J₂ ν₂ hJ₂).arcs.loops :=
  (Equiv.sumCongr (D.loopKind (withActive L T) ν) (Equiv.refl _)).trans
    ((D.stillKind L T Y).trans (D.addHole.loopKind (withActive L (withStill Y T)) ν₂).symm)

theorem stillLoopEquiv_inl (k) :
    stillLoopEquiv ν ν₂ hJ hJ₂ (.inl ((D.loopKind (withActive L T) ν).symm k)) =
      (D.addHole.loopKind (withActive L (withStill Y T)) ν₂).symm (D.stillKind L T Y (.inl k)) :=
  congrArg (fun k => (D.addHole.loopKind (withActive L (withStill Y T)) ν₂).symm
    (D.stillKind L T Y (.inl k))) ((D.loopKind (withActive L T) ν).apply_symm_apply k)

include hJ hJ₂ in
theorem arcSides_stillSubstEnd (z) :
    D.addHole.arcSides (withActive L (withStill Y T)) J₂ (stillSubstEnd L T Y (.inl z)) =
      Prod.map (stillLeft hJ hJ₂) (stillLeft hJ hJ₂) (D.arcSides (withActive L T) J z) := by
  have hr : ∀ w, J₂ (Sum.map D.addHole.toPlanarArcCode.region
      (Sigma.map id fun i => (withActive L (withStill Y T) i).region)
      (stillSubstEnd L T Y (.inl w))) = stillLeft hJ hJ₂ (J (Sum.map D.toPlanarArcCode.region
        (Sigma.map id fun i => (withActive L T i).region) w)) := by
    intro w
    rw [stillLeft_apply]
    rcases w with x | ⟨i, x⟩
    · exact congrArg (fun y => J₂ (.inl (D.toPlanarArcCode.region y)))
        ((stillEnd s₀ ss).symm_apply_apply x)
    · cases i using Fin.cases <;> rfl
  have hs : ∀ w, Sum.elim (isStart (withActiveString s₀ (stillStrings ss)) [])
      (Sigma.uncurry fun i => (withActive L (withStill Y T) i).start)
      (stillSubstEnd L T Y (.inl w)) = Sum.elim (isStart (withActiveString s₀ ss) [])
        (Sigma.uncurry fun i => (withActive L T i).start) w := by
    rintro (x | ⟨i, x⟩)
    · exact isStart_stillEnd x
    · cases i using Fin.cases <;> rfl
  unfold arcSides
  dsimp only
  rw [← D.stillSubstEnd_substArc L T Y (.inl z), Sum.map_inl, hs, hr, hr]
  split <;> rfl

theorem pair_composite_eq {d' : ℕ} {ts : Fin d' → List Bool}
    (E : OrientedPlanarArcCode (Fin d') ts []) (P : ∀ i, OrientedTangleDiagram (ts i)) {n : ℕ}
    (I : E.PieceRegion P → Fin n) (μ) (hI) (i : Fin d') (c : Fin (P i).numCrossings) (p : Fin 4) :
    (E.composite P I μ hI).arcs.pair (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
      ArcDiagram.reindexEnd finSigmaFinEquiv
        (ArcDiagram.substProj (Sum.inr ⟨(⟨i, c⟩ : Σ i, Fin (P i).numCrossings), p⟩)
          (through (substArc E.toPlanarArcCode.toArcDiagram fun i => (P i).arcs) substSeam
            (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩))) := by
  have hsymm : ArcDiagram.reindexEndSymm (ks := fun _ => 4) (k := 0) finSigmaFinEquiv
      (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
        Sum.inr ⟨(⟨i, c⟩ : Σ i, Fin (P i).numCrossings), p⟩ := by
    simp [ArcDiagram.reindexEndSymm]
  change ArcDiagram.reindexEnd _ ((E.toPlanarArcCode.toArcDiagram.subst
    fun i => (P i).arcs).pair (ArcDiagram.reindexEndSymm _ _)) = _
  erw [hsymm]
  rfl

variable (ν ν₂) in
/-- The crossings of the composite with the extra piece. -/
def stillNumber :
    Fin (D.composite (withActive L T) J ν hJ).numCrossings ⊕ Fin Y.numCrossings ≃
      Fin (D.addHole.composite (withActive L (withStill Y T)) J₂ ν₂ hJ₂).numCrossings :=
  ((Equiv.sumCongr finSigmaFinEquiv.symm (Equiv.refl _)).trans
    (stillCrossing L T Y)).trans finSigmaFinEquiv

theorem stillNumber_inl (y : Σ i, Fin (withActive L T i).numCrossings) :
    stillNumber ν ν₂ hJ hJ₂ (.inl (finSigmaFinEquiv y)) =
      finSigmaFinEquiv (stillCrossing L T Y (.inl y)) :=
  congrArg (fun y => finSigmaFinEquiv (stillCrossing L T Y (.inl y)))
    (finSigmaFinEquiv.symm_apply_apply y)

theorem stillNumber_inr (c : Fin Y.numCrossings) :
    stillNumber ν ν₂ hJ hJ₂ (.inr c) =
      finSigmaFinEquiv (⟨Fin.succ 0, c⟩ : Σ i, Fin (withActive L (withStill Y T) i).numCrossings) :=
  rfl

theorem stillSubstEnd_dart (i : Fin (d + 1)) (c : Fin (withActive L T i).numCrossings)
    (p : Fin 4) :
    stillSubstEnd L T Y (.inl (.inr ⟨i, .inr ⟨c, p⟩⟩)) =
      .inr ⟨(stillCrossing L T Y (.inl ⟨i, c⟩)).1,
        .inr ⟨(stillCrossing L T Y (.inl ⟨i, c⟩)).2, p⟩⟩ := by
  cases i using Fin.cases <;> rfl

/-- Values at the crossings of the pieces, read on the composites. -/
theorem apply_stillNumber_inl {α : Sort*} (f : (Σ i, Fin (withActive L T i).numCrossings) → α)
    (g : (Σ i, Fin (withActive L (withStill Y T) i).numCrossings) → α)
    (h : ∀ y, g (stillCrossing L T Y (.inl y)) = f y) (c) :
    g (finSigmaFinEquiv.symm (stillNumber ν ν₂ hJ hJ₂ (.inl c))) =
      f (finSigmaFinEquiv.symm c) :=
  (congrArg g (finSigmaFinEquiv.symm_apply_apply _)).trans (h _)

/-- Values at the crossings of the extra piece, read on the composite. -/
theorem apply_stillNumber_inr {α : Sort*} (f : Fin Y.numCrossings → α)
    (g : (Σ i, Fin (withActive L (withStill Y T) i).numCrossings) → α)
    (h : ∀ c, g ⟨Fin.succ 0, c⟩ = f c) (c) :
    g (finSigmaFinEquiv.symm (stillNumber ν ν₂ hJ hJ₂ (.inr c))) = f c :=
  (congrArg g (finSigmaFinEquiv.symm_apply_apply _)).trans (h _)

include hJ hJ₂ in
theorem pair_stillNumber_inl (x) :
    (D.addHole.composite (withActive L (withStill Y T)) J₂ ν₂ hJ₂).arcs.pair
        (crossingPoint (stillNumber ν ν₂ hJ hJ₂ ∘ Sum.inl) x) =
      crossingPoint (stillNumber ν ν₂ hJ hJ₂ ∘ Sum.inl)
        ((D.composite (withActive L T) J ν hJ).arcs.pair x) := by
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  have hz := through_map (substArc_involutive D.toPlanarArcCode.toArcDiagram
      fun i => (withActive L T i).arcs) substSeam_involutive
    (substArc_involutive D.addHole.toPlanarArcCode.toArcDiagram
      fun i => (withActive L (withStill Y T) i).arcs) substSeam_involutive (substArc_ne _ _)
    ((stillSubstEnd L T Y).injective.comp Sum.inl_injective)
    (fun y => D.stillSubstEnd_substArc L T Y (.inl y))
    (fun y => stillSubstEnd_substSeam L T Y (.inl y))
    (rfl : substSeam (.inr ⟨i, .inr ⟨c, p⟩⟩) = _)
  have hfix := b_through (substArc_involutive D.toPlanarArcCode.toArcDiagram
    fun i => (withActive L T i).arcs) substSeam_involutive
    (z := .inr ⟨i, .inr ⟨c, p⟩⟩) rfl
  have hnum := congrArg (fun e => (.inr ⟨e, p⟩ : ArcEnd _ (fun _ => 4) 0))
    (stillNumber_inl (ν := ν) (ν₂ := ν₂) hJ hJ₂ ⟨i, c⟩)
  refine ((congrArg _ hnum).trans ((pair_composite_eq D.addHole _ J₂ ν₂ hJ₂
    (stillCrossing L T Y (.inl ⟨i, c⟩)).1 (stillCrossing L T Y (.inl ⟨i, c⟩)).2 p).trans ?_))
  refine Eq.trans ?_ (congrArg _ (pair_composite_eq D _ J ν hJ i c p).symm)
  rw [← stillSubstEnd_dart]
  erw [← hz]
  generalize through (substArc D.toPlanarArcCode.toArcDiagram
    fun i => (withActive L T i).arcs) substSeam (.inr ⟨i, .inr ⟨c, p⟩⟩) = w at hfix ⊢
  rcases w with (q | ⟨k, q⟩) | ⟨k, q | ⟨c₁, p₁⟩⟩
  · exact q.elim0
  · exact absurd hfix Sum.inr_ne_inl
  · exact absurd hfix Sum.inl_ne_inr
  · change ArcDiagram.reindexEnd _ (ArcDiagram.substProj _ (stillSubstEnd L T Y
      (.inl (.inr ⟨k, .inr ⟨c₁, p₁⟩⟩)))) = _
    rw [stillSubstEnd_dart]
    exact congrArg (fun e => (.inr ⟨e, p₁⟩ : ArcEnd _ (fun _ => 4) 0))
      (stillNumber_inl (ν := ν) (ν₂ := ν₂) hJ hJ₂ ⟨k, c₁⟩).symm

include hJ hJ₂ in
theorem pair_stillNumber_inr (x) :
    (D.addHole.composite (withActive L (withStill Y T)) J₂ ν₂ hJ₂).arcs.pair
        (crossingPoint (stillNumber ν ν₂ hJ hJ₂ ∘ Sum.inr) x) =
      crossingPoint (stillNumber ν ν₂ hJ hJ₂ ∘ Sum.inr) (Y.arcs.pair x) := by
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  refine (pair_composite_eq D.addHole _ J₂ ν₂ hJ₂ (Fin.succ 0) c p).trans ?_
  rcases h : Y.arcs.pair (.inr ⟨c, p⟩) with q | ⟨c', p'⟩
  · exact q.elim0
  have hz : ArcDiagram.substArc D.addHole.toPlanarArcCode.toArcDiagram
      (fun i => (withActive L (withStill Y T) i).arcs) (.inr ⟨Fin.succ 0, .inr ⟨c, p⟩⟩) =
        .inr ⟨Fin.succ 0, .inr ⟨c', p'⟩⟩ :=
    congrArg (fun w => (Sum.inr ⟨Fin.succ 0, w⟩ : SubstEnd (Fin (d + 2))
      (fun i => (withActiveString s₀ (stillStrings ss) i).length) 0
      (fun i => Fin (withActive L (withStill Y T) i).numCrossings) (fun _ _ => 4))) h
  rw [through, hz, iterate_throughStep_fixed rfl]
  rfl

theorem seamCrossing_seamEquiv (γ : D.SeamLoop (withActive L T)) :
    seamCrossing hJ₂ (D.seamEquiv L T Y γ) =
      Prod.map (stillLeft hJ hJ₂) (stillLeft hJ hJ₂) (seamCrossing hJ γ) := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  have hz' := (D.mk_eq_seamEquiv_iff L T Y z γ).2 hz
  unfold seamCrossing
  rw [← hz, ← hz']
  exact arcSides_stillSubstEnd hJ hJ₂ z

theorem compositeSides_stillLoopEquiv (l) :
    compositeSides hJ₂ ν₂ (stillLoopEquiv ν ν₂ hJ hJ₂ (.inl l)) =
      (compositeSides hJ ν l).map (stillLeft hJ hJ₂) := by
  obtain ⟨k, rfl⟩ := (D.loopKind (withActive L T) ν).symm.surjective l
  rw [stillLoopEquiv_inl]
  erw [compositeSides_symm, compositeSides_symm]
  rcases k with (l₀ | ⟨i, l₀⟩) | γ
  · refine Eq.trans ?_ (Sym2.map_map _).symm
    exact Sym2.map_congr fun a _ => (stillLeft_apply hJ hJ₂ (.inl a)).symm
  · cases i using Fin.cases with
    | zero =>
      refine Eq.trans ?_ (Sym2.map_map _).symm
      exact Sym2.map_congr fun a _ => (stillLeft_apply hJ hJ₂ (.inr ⟨0, a⟩)).symm
    | succ j =>
      refine Eq.trans ?_ (Sym2.map_map _).symm
      exact Sym2.map_congr fun a _ => (stillLeft_apply hJ hJ₂ (.inr ⟨j.succ, a⟩)).symm
  · exact congrArg (fun q : Fin m₂ × Fin m₂ => s(q.1, q.2)) (seamCrossing_seamEquiv hJ hJ₂ γ)

theorem compositeLeft_stillLoopEquiv (l) :
    compositeLeft hJ₂ ν₂ (stillLoopEquiv ν ν₂ hJ hJ₂ (.inl l)) =
      stillLeft hJ hJ₂ (compositeLeft hJ ν l) := by
  obtain ⟨k, rfl⟩ := (D.loopKind (withActive L T) ν).symm.surjective l
  rw [stillLoopEquiv_inl]
  erw [compositeLeft_symm, compositeLeft_symm]
  rcases k with (l₀ | ⟨i, l₀⟩) | γ
  · exact (stillLeft_apply hJ hJ₂ (.inl _)).symm
  · cases i using Fin.cases <;> exact (stillLeft_apply hJ hJ₂ (.inr ⟨_, _⟩)).symm
  · exact congrArg Prod.snd (seamCrossing_seamEquiv hJ hJ₂ γ)

variable (ν ν₂) in
/-- **The composite with the extra piece is a union.** -/
def addHoleUnion : OrientedTangleDiagram.Union (D.composite (withActive L T) J ν hJ) Y
    (D.addHole.composite (withActive L (withStill Y T)) J₂ ν₂ hJ₂) where
  crossing := stillNumber ν ν₂ hJ hJ₂
  loop := stillLoopEquiv ν ν₂ hJ hJ₂
  regionLeft := stillLeft hJ hJ₂
  regionRight b := J₂ (.inr ⟨Fin.succ 0, b⟩)
  regionLeft_injective a a' h := by
    obtain ⟨w, rfl⟩ := hJ.1 a
    obtain ⟨w', rfl⟩ := hJ.1 a'
    have h := (stillLeft_apply hJ hJ₂ w).symm.trans (h.trans (stillLeft_apply hJ hJ₂ w'))
    have key := stillColour_eq (f := fun v => decide (J v = J w'))
      (g := fun _ => decide (J (.inl (D.toPlanarArcCode.base none)) = J w')) hJ₂
      (fun i p => congrArg (fun r => decide (r = J w')) (hJ.2.1 i p))
      (fun i => congrArg (fun r => decide (r = J w')) (hJ.2.2.1 i)) rfl h
    rw [stillColour_stillPieceRegion, stillColour_stillPieceRegion] at key
    exact of_decide_eq_true (p := J w = J w') (key.trans (decide_eq_true rfl))
  regionRight_injective b b' h := by
    have key := stillColour_eq (f := fun _ => decide (Y.base none = b'))
      (g := fun v => decide (v = b')) hJ₂ (fun _ _ => rfl) (fun _ => rfl) rfl h
    exact of_decide_eq_true (key.trans (decide_eq_true rfl))
  region_eq_iff a b := by
    obtain ⟨w, rfl⟩ := hJ.1 a
    have hb : J₂ (.inl (D.toPlanarArcCode.base none)) = J₂ (.inr ⟨Fin.succ 0, Y.base none⟩) :=
      hJ₂.2.2.1 (Fin.succ 0)
    refine (Iff.of_eq (congrArg (· = J₂ (.inr ⟨Fin.succ 0, b⟩))
      (stillLeft_apply hJ hJ₂ w))).trans ?_
    constructor
    · intro h
      have key := stillColour_eq (f := fun v => decide (J v = J w))
        (g := fun _ => decide (J (.inl (D.toPlanarArcCode.base none)) = J w)) hJ₂
        (fun i p => congrArg (fun r => decide (r = J w)) (hJ.2.1 i p))
        (fun i => congrArg (fun r => decide (r = J w)) (hJ.2.2.1 i)) rfl h
      have hw : J (.inl (D.toPlanarArcCode.base none)) = J w := by
        rw [stillColour_stillPieceRegion] at key
        refine of_decide_eq_true (Eq.trans ?_ (key.symm.trans (decide_eq_true rfl)))
        exact (congrArg (Sum.elim (fun y => decide (J (.inr y) = J w))
          fun _ : Fin Y.regions => decide (J (.inl (D.toPlanarArcCode.base none)) = J w))
          ((stillRegion L T Y).symm_apply_apply (.inr b))).symm
      refine ⟨hw.symm, ?_⟩
      have h' : J₂ (.inr ⟨Fin.succ 0, b⟩) = J₂ (.inr ⟨Fin.succ 0, Y.base none⟩) := by
        rw [← h, stillPieceRegion_congr hJ hJ₂ hw.symm]
        exact hb
      have key := stillColour_eq (f := fun _ => decide (Y.base none = Y.base none))
        (g := fun v => decide (v = Y.base none)) hJ₂ (fun _ _ => rfl) (fun _ => rfl) rfl h'
      exact of_decide_eq_true (key.trans (decide_eq_true rfl))
    · rintro ⟨hw, rfl⟩
      rw [stillPieceRegion_congr hJ hJ₂ hw]
      exact hb
  region_surjective c := by
    obtain ⟨a | y, rfl⟩ := hJ₂.1 c
    · exact .inl ⟨J (.inl a), stillLeft_apply hJ hJ₂ _⟩
    · obtain ⟨y | b, rfl⟩ := (stillRegion L T Y).surjective y
      · exact .inl ⟨J (.inr y), stillLeft_apply hJ hJ₂ _⟩
      · exact .inr ⟨b, rfl⟩
  base_eq := (stillLeft_apply hJ hJ₂ (.inl (D.toPlanarArcCode.base none))).symm
  pair_left := pair_stillNumber_inl hJ hJ₂
  pair_right := pair_stillNumber_inr hJ hJ₂
  oddOver_left c :=
    apply_stillNumber_inl hJ hJ₂ (fun y => (withActive L T y.1).oddOver y.2)
      (fun y => (withActive L (withStill Y T) y.1).oddOver y.2)
      (by rintro ⟨i, c⟩; cases i using Fin.cases <;> rfl) c
  oddOver_right c :=
    apply_stillNumber_inr hJ hJ₂ Y.oddOver
      (fun y => (withActive L (withStill Y T) y.1).oddOver y.2) (fun _ => rfl) c
  start_left x := by
    rcases x with q | ⟨c, p⟩
    · exact q.elim0
    exact apply_stillNumber_inl hJ hJ₂
      (fun y => (withActive L T y.1).start (.inr ⟨y.2, p⟩))
      (fun y => (withActive L (withStill Y T) y.1).start (.inr ⟨y.2, p⟩))
      (by rintro ⟨i, c⟩; cases i using Fin.cases <;> rfl) c
  start_right x := by
    rcases x with q | ⟨c, p⟩
    · exact q.elim0
    exact apply_stillNumber_inr hJ hJ₂ (fun c => Y.start (.inr ⟨c, p⟩))
      (fun y => (withActive L (withStill Y T) y.1).start (.inr ⟨y.2, p⟩)) (fun _ => rfl) c
  region_left x := by
    rcases x with q | ⟨c, p⟩
    · exact q.elim0
    exact apply_stillNumber_inl hJ hJ₂
      (fun y => stillLeft hJ hJ₂ (J (.inr ⟨y.1, (withActive L T y.1).region (.inr ⟨y.2, p⟩)⟩)))
      (fun y => J₂ (.inr ⟨y.1, (withActive L (withStill Y T) y.1).region (.inr ⟨y.2, p⟩)⟩))
      (by
        rintro ⟨i, c⟩
        cases i using Fin.cases <;> exact (stillLeft_apply hJ hJ₂ (.inr ⟨_, _⟩)).symm) c
  region_right x := by
    rcases x with q | ⟨c, p⟩
    · exact q.elim0
    exact apply_stillNumber_inr hJ hJ₂ (fun c => J₂ (.inr ⟨Fin.succ 0, Y.region (.inr ⟨c, p⟩)⟩))
      (fun y => J₂ (.inr ⟨y.1, (withActive L (withStill Y T) y.1).region (.inr ⟨y.2, p⟩)⟩))
      (fun _ => rfl) c
  sides_left := compositeSides_stillLoopEquiv hJ hJ₂
  sides_right _ := compositeSides_symm hJ₂ ν₂ (Sum.inl (Sum.inr _))
  left_left := compositeLeft_stillLoopEquiv hJ hJ₂
  left_right _ := compositeLeft_symm hJ₂ ν₂ (Sum.inl (Sum.inr _))

end Union

end OrientedPlanarArcCode

end BarNatan

end
