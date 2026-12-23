import Canon.CobordismProgram.DomainWall.Proofs.Transfer
import Canon.CobordismProgram.Wall.Proofs.Continuous.LineSide
import Canon.CobordismProgram.Wall.Proofs.OffWall.Halves
import Canon.CobordismProgram.Wall.Proofs.Line.Point
import Canon.CobordismProgram.Wall.Proofs.Strands.Relabel
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Steps

/-!
# Domain walls in dimension one: from all curves to strands

Among the framed curves with a wall the strands and the curves off the wall include locally.  For
a target to which the framed curves and those increasing in time look alike, the curves off the
wall therefore add nothing to the strands, and evaluation at the crossing interval is decided on
the strands.

## Main results

* `CobordismProgram.Line.isWeakEquivalence_precomp_strandSub_le`: strands among all walls.
* `CobordismProgram.Line.isWeakEquivalence_evalCrossing_of_strandSub`: evaluation at the crossing.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon Canon.Bordism
open CobordismLow (Opens.fieldBord)
open CobordismLow.Local.Sub (inter union)
open CobordismLow.Tower (pointSub)
open CobordismProgram.Excision (sideSub lineWallSide offWall isPointProperty_offWall)
open CobordismProgram.Strata (positiveSide)
open CobordismProgram.Strands (strandSub risingSub increasingInTime
  isPointProperty_increasingInTime)

noncomputable section

namespace CobordismProgram.Line

open CobordismLow

/-- No condition on the points. -/
theorem isPointProperty_true {n : ℕ} (D : FieldType n) :
    Tower.IsPointProperty (D := D) fun _ _ _ _ _ ↦ True where
  congr _ := Iff.rfl
  isOpen _ := isOpen_univ

/-- The bordisms with no condition on the points are all bordisms. -/
theorem pointSub_true {n : ℕ} (D : FieldType n) :
    pointSub (isPointProperty_true D) = Local.Sub.full (Opens.fieldBord D) :=
  Local.Sub.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Strands are framed curves with a wall. -/
theorem strandSub_le : strandSub ≤ sideSub lineWallSide :=
  fun _ _ _ h ↦ ((Strata.isAdmissible_positiveSide_iff (S := lineWallSide)).1 h.2).1

/-- A curve off the wall is a curve with a wall along which the time is positive. -/
theorem offWall_le_positiveSide :
    pointSub (isPointProperty_offWall (frameType 1 1)) ≤ sideSub (positiveSide lineWallSide) :=
  fun _ _ _ h ↦ ⟨fun p ↦ ⟨fun h0 ↦ absurd h0 (h p), fun h0 ↦ absurd h0 (h p)⟩,
    fun _ _ p _ ↦ h p⟩

/-- Shifts to a side keep the times of the frames. -/
theorem increasingInTime_shiftFamily {ε : ℝ} {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    {u : C(TopologicalSimplex a.len, unitInterval)}
    {τ : StructuredFamily (fieldStructure (frameType 1 1)) m k a}
    (h : ∀ p, increasingInTime τ p) (p : (OffWall.shiftFamily ε u τ).family.total) :
    increasingInTime (OffWall.shiftFamily ε u τ) p := by
  obtain ⟨q, -, -, -, hv⟩ := OffWall.exists_oldPoint p
  show 0 < ((Opens.value (OffWall.shiftFamily ε u τ) p : Fin 1 → Ambient 1) 0).2 0
  rw [hv]
  show 0 < ((OffWall.shiftMove ε u).tangentMap q.1
    ((Opens.value τ q : Fin 1 → Ambient 1) 0)).2 0
  rw [OffWall.snd_tangentMap_shiftMove]
  exact h q

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- **Off the wall**: where framed curves and those increasing in time look alike, so do those
off the wall. -/
theorem isWeakEquivalence_precomp_offWall (hC : Local.IsTarget C)
    (h : Canon.IsWeakEquivalence (mapSpace.precomp risingSub.ι (Local.model C)))
    (hle : inter (pointSub (isPointProperty_offWall (frameType 1 1))) strandSub ≤
      pointSub (isPointProperty_offWall (frameType 1 1))) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hle) (Local.model C)) := by
  have hi : pointSub isPointProperty_increasingInTime ≤
      pointSub (isPointProperty_true (frameType 1 1)) := fun _ _ _ _ _ ↦ trivial
  have hfull : Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.homOfLE hi) (Local.model C)) := by
    have hι : IsIso (pointSub (isPointProperty_true (frameType 1 1))).ι := by
      rw [pointSub_true]
      exact Local.Sub.isIso_ι_full _
    have h' : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hi ≫
        (pointSub (isPointProperty_true (frameType 1 1))).ι) (Local.model C)) := h
    rw [mapSpace.precomp_comp] at h'
    exact (Canon.IsWeakEquivalence.comp_iff_right
      ((Local.isLocal_of_isIso _).isWeakEquivalence hC)).1 h'
  have hoff : OffWall.offSub isPointProperty_increasingInTime =
      inter (pointSub (isPointProperty_offWall (frameType 1 1))) strandSub :=
    Local.Sub.ext fun _ ↦ ⟨fun hz ↦ ⟨hz.1, hz.2, offWall_le_positiveSide _ hz.1⟩,
      fun hz ↦ ⟨hz.1, hz.2.1⟩⟩
  have hall : OffWall.offSub (isPointProperty_true (frameType 1 1)) =
      pointSub (isPointProperty_offWall (frameType 1 1)) :=
    Local.Sub.ext fun _ ↦ ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, fun _ ↦ trivial⟩⟩
  suffices ∀ S T, S = OffWall.offSub isPointProperty_increasingInTime →
      T = OffWall.offSub (isPointProperty_true (frameType 1 1)) → ∀ hST : S ≤ T,
      Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hST) (Local.model C)) from
    this _ _ hoff.symm hall.symm hle
  rintro S T rfl rfl hST
  exact OffWall.isWeakEquivalence_precomp_offSub isPointProperty_increasingInTime
    (isPointProperty_true _) hi (fun h p ↦ increasingInTime_shiftFamily h p)
    (fun _ _ ↦ trivial) hC hfull hST

/-- **Strands among all framed curves with a wall**: restriction to them is a weak equivalence
where framed curves and those increasing in time look alike. -/
theorem isWeakEquivalence_precomp_strandSub_le (hC : Local.IsTarget C)
    (h : Canon.IsWeakEquivalence (mapSpace.precomp risingSub.ι (Local.model C))) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE strandSub_le)
      (Local.model C)) := by
  let U := pointSub (isPointProperty_offWall (frameType 1 1))
  let W := inter (union U (pointSub isPointProperty_increasingInTime))
    (sideSub (positiveSide lineWallSide))
  have hVW : strandSub ≤ W := fun _ _ _ hz ↦ ⟨Or.inr hz.1, hz.2⟩
  have hWS : W ≤ sideSub (positiveSide lineWallSide) := Local.Sub.inter_le_right _ _
  have hS : sideSub (positiveSide lineWallSide) ≤ sideSub lineWallSide :=
    Strata.sideSub_positiveSide_le lineWallSide
  have h₁ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hVW) (Local.model C)) :=
    OffWall.isWeakEquivalence_precomp_union hC (r := inter U strandSub)
      (Local.Sub.inter_le_left _ _) hVW rfl
      (Local.Sub.ext fun _ ↦ ⟨fun hz ↦ Or.imp id (fun h ↦ ⟨h, hz.2⟩) hz.1,
        fun hz ↦ Or.elim hz (fun h ↦ ⟨Or.inl h, offWall_le_positiveSide _ h⟩)
          fun h ↦ ⟨Or.inr h.1, h.2⟩⟩)
      (isWeakEquivalence_precomp_offWall hC h _)
  have h₂ : Local.IsLocal (Local.Sub.homOfLE hWS ≫ Local.Sub.homOfLE hS) :=
    Strands.isLocal_strandRegions.comp (Strata.isLocal_positiveSide lineWallSide
      (fun _ h ↦ Excision.isWallTransverse_of_lineWallSide h)
      fun x _ _ hF h hx ↦ Excision.isAdmissible_moveField_lineWallSide x hF h hx)
  have := (h₂.isWeakEquivalence hC).comp h₁
  rwa [← mapSpace.precomp_comp, Local.Sub.homOfLE_comp, Local.Sub.homOfLE_comp] at this

/-- **Evaluation at the crossing** is a weak equivalence when it is one on the strands and
framed curves and those increasing in time look alike to the target. -/
theorem isWeakEquivalence_evalCrossing_of_strandSub (hC : IsSymmetricMonoidalComplete C)
    (h : Canon.IsWeakEquivalence (mapSpace.precomp risingSub.ι (Local.model C)))
    (y : (strandSub.toDiagram.obj (Wall.crossingIndex 0)) _⦋0⦌)
    (hy : y.1 = (Wall.sideCrossing 0).1)
    (heval : Canon.IsWeakEquivalence
      (mapSpace.precomp (Slices.elementMap y) (Local.model C))) :
    HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing 0 C) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hle : strandSub ≤ sideSub (Wall.wallSide 0) := Wall.sideSub_wallSide_zero ▸ strandSub_le
  have hstrand : Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.homOfLE hle) (Local.model C)) := by
    suffices ∀ S, S = sideSub lineWallSide → ∀ hS : strandSub ≤ S,
        Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hS) (Local.model C)) from
      this _ Wall.sideSub_wallSide_zero hle
    rintro S rfl hS
    exact isWeakEquivalence_precomp_strandSub_le hT h
  refine Wall.isWeakEquivalence_evalCrossing_of_isLocal_comp 0 hC (φ := 𝟙 _) (ψ := 𝟙 _)
    (Local.isLocal_of_isIso _) (Wall.sideCrossing 0) rfl ?_
  refine (isWeakEquivalence_evalAt_iff _ C).2 ?_
  have e : ((Local.Sub.homOfLE hle).app (Wall.crossingIndex 0)).app (op ⦋0⦌) y =
      Wall.sideCrossing 0 := Subtype.ext hy
  have hc := hstrand.comp heval
  rw [← mapSpace.precomp_comp, Local.elementMap_comp, e] at hc
  exact hc

end CobordismProgram.Line
