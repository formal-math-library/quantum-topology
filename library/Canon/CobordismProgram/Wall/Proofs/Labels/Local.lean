import Canon.CobordismGeneral.FramedFunctions.Proofs.RightInverse
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Canon.CobordismProgram.DomainWall.Proofs.Transfer
import Canon.CobordismProgram.Wall.Proofs.Folded.CollarData
import Canon.CobordismProgram.Wall.Proofs.Labels.Deformation
import Canon.CobordismProgram.Wall.Proofs.Labels.Forget

/-!
# Bordisms with a wall from the collared filtration

Every family of labelled bordisms with a wall whose walls over the boundary of the parameters have
completed data deforms, through families with a wall and keeping this over the boundary, to one
with completed data on the wall.  So the bordisms with completed data on the wall and a standard
collar are local among the framed bordisms with a wall, through the top of the collared
filtration, and the crossing lies in them.

## Main definitions

* `CobordismProgram.Wall.completedSide n`: completed data on the wall, as a side condition.
* `CobordismProgram.Wall.padLabel n`: the list of a pair of labels as one for the bordism.
* `CobordismProgram.Wall.forgetCollar n k`, `toCollarTop n`: the two maps.

## Main results

* `CobordismProgram.Wall.isAdmissible_wallLabelSide_id_iff`.
* `CobordismProgram.Wall.isLocal_toCollarTop_forgetCollar`.
* `CobordismProgram.Wall.exists_local_toCollarTop`: the form used by evaluation at the crossing.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismGeneral (labelType forgetLabels constLabel CriticalData HasCriticalPointsIn
  IsOpenCondition)
open CobordismGeneral.FramedFunctions (IsCompletedData PairLabel isOpenCondition_isCompletedData
  mapLabels)
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord value)
open CobordismProgram.Excision (Side IsAdmissible sideSub)
open CobordismProgram.Collar (collarSub collarFiltration monotone_collarFiltration)
open CobordismProgram.Folded (wallPlace wallLift wallLabelSide labelledWallSide)

noncomputable section

namespace CobordismProgram.Wall

variable {n : ℕ}

/-- The side condition on the data of the wall, with the labels as they are, asks for a wall with
data in the condition. -/
theorem isAdmissible_wallLabelSide_id_iff {L : Type} [TopologicalSpace L]
    {Q : CriticalData (n + 1) L → Prop} {hQ : IsOpenCondition Q} {m : ℕ} {k : Fin (n + 2) → ℕ}
    {a : SimplexCategory} {x : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k a} :
    IsAdmissible (wallLabelSide (w := id) continuous_id hQ) x ↔ IsWallDataIn Q x := by
  have hfib : ∀ (hx : IsWalled x) (s : TopologicalSimplex a.len),
      fibre (wallFamily hx).family.total s = wallLift (n + 1) ⁻¹' fibre x.family.total s :=
    fun hx s ↦ congrArg (fibre · s) (total_wallBordism hx)
  constructor
  · refine fun h ↦ ⟨Folded.isAdmissible_labelledWallSide h, fun q c hc hcrit ↦ ?_⟩
    refine (h.1 _ (wallPoint_fst_zero _ q)).2 c ?_ hcrit
    rw [hfib] at hc
    have e : wallPlace (n + 1) (wallLift (n + 1) q.1.1) = q.1.1 := Folded.wallPlace_wallLift _
    exact e.symm ▸ hc
  · rintro ⟨hx, h⟩
    refine ⟨fun p h0 ↦ ⟨hx.1 p h0, fun c hc hcrit ↦ ?_⟩, hx.2⟩
    have hq : ((wallPlace (n + 1) p.1.1, p.1.2) : Point (n + 1) a.len) ∈
        (wallFamily hx).family.total := by
      rw [show (wallFamily hx).family.total = _ from total_wallBordism hx]
      show (wallLift (n + 1) (wallPlace (n + 1) p.1.1), p.1.2) ∈ x.family.total
      rw [Folded.wallLift_wallPlace h0]
      exact p.2
    have e : wallPoint hx ⟨_, hq⟩ = p :=
      Subtype.ext (Prod.ext (Folded.wallLift_wallPlace h0) rfl)
    have hv : value (wallFamily hx) ⟨_, hq⟩ =
        (Folded.wallFrame (value x p).1, (value x p).2) :=
      congrArg (fun r ↦ (Folded.wallFrame (value x r).1, (value x r).2)) e
    have := h ⟨_, hq⟩ c
    rw [hv, hfib] at this
    exact this hc hcrit

variable (n) in
/-- Completed data on the wall, as a side condition. -/
abbrev completedSide : Side (labelType (n + 2) (PairLabel n)) :=
  wallLabelSide (w := id) continuous_id (isOpenCondition_isCompletedData (n := n))

variable (n) in
/-- The list of a pair of labels, with a row and a column of zeros added. -/
def padLabel : PairLabel n →L[ℝ] (Fin (n + 2) → Fin (n + 2) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun l ↦ Fin.snoc (fun i ↦ Fin.snoc (l.2 i) 0) 0
      map_add' := fun l l' ↦ by
        ext i j
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
      map_smul' := fun r l ↦ by
        ext i j
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp }

/-- The padded list restricts to the list on the wall. -/
theorem wallLabel_padLabel (l : PairLabel n) : Folded.wallLabel (padLabel n l) = l.2 :=
  funext fun i ↦ funext fun j ↦ by simp [Folded.wallLabel, padLabel]

variable (n) in
/-- The completed bordisms with a collar in the top of the collared filtration. -/
def toCollarTop :
    (Local.Sub.inter (sideSub (completedSide n)) (collarSub (n + 1) (PairLabel n))).toDiagram ⟶
      (collarFiltration (n + 1) (n + 2)).toDiagram :=
  Local.Sub.lift ((Local.Sub.inter _ _).ι ≫ mapLabels (padLabel n)) _ fun z ↦ by
    rw [Folded.collarFiltration_eq]
    refine ⟨⟨fun p h0 ↦ ⟨(z.2.1.1 p h0).1, fun c hc hcrit ↦ ?_⟩, z.2.1.2⟩,
      ⟨z.2.2.frame_tangent, z.2.2.frame_normal, z.2.2.product⟩⟩
    exact (congrArg (fun a ↦ CriticalData.IsInFiltration (n + 2)
      (CobordismGeneral.criticalData c a)) (wallLabel_padLabel _)).mpr
        ((z.2.1.1 p h0).2 c hc hcrit).isInFiltration

variable (n) in
/-- Forgetting the labels on the collared filtration. -/
def forgetCollar (k : ℕ) :
    (collarFiltration (n + 1) k).toDiagram ⟶ (sideSub (wallSide (n + 1))).toDiagram :=
  forgetSub fun z ↦ Folded.isAdmissible_labelledWallSide_of_hasCollar z.2.2

variable (n) in
/-- Completed walls include by weak equivalences among the walls. -/
theorem isLocal_completedSide_le :
    Local.IsLocal (Local.Sub.homOfLE
      (show sideSub (completedSide n) ≤ sideSub (labelledWallSide (n + 1) (PairLabel n)) from
        fun _ _ _ hσ ↦ Folded.isAdmissible_labelledWallSide hσ)) :=
  Local.isLocal_of_levelwise fun d ↦ by
    have := Strata.kanComplex_sideSub (completedSide n) d
    have := Strata.kanComplex_sideSub (labelledWallSide (n + 1) (PairLabel n)) d
    refine (Stage.fieldPullbacks (labelType (n + 2) (PairLabel n))
      ).isWeakEquivalence_homOfLE_of_deformations
      (show sideSub (completedSide n) ≤ sideSub (labelledWallSide (n + 1) (PairLabel n)) from
        fun _ _ _ hσ ↦ Folded.isAdmissible_labelledWallSide hσ)
      (fun {_ _ _} u {_} hσ ↦ Excision.mem_pull_sideSub _ u hσ) fun {l} x hxS hx ↦ ?_
    let x' : StructuredFamily (fieldStructure (labelType (n + 2) (PairLabel n))) _ _ ⦋l⦌ := x
    have hbd : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) →
        IsWallDataIn IsCompletedData (atParam x' s) := by
      rintro s ⟨i, hi⟩
      cases l with
      | zero =>
        have h₁ := s.2.2
        rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h₁
        exact absurd (hi.symm.trans h₁) zero_ne_one
      | succ l =>
        obtain ⟨u, rfl⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i s hi
        have h₂ := hx (SimplexCategory.δ i) fun hs ↦ by
          obtain ⟨j, hj⟩ := hs i
          exact Fin.succAbove_ne i j hj
        rw [← (Stage.fieldPullbacks (labelType (n + 2) (PairLabel n))).pull_map (a := l)
          (b := l + 1) (SimplexCategory.δ i) x] at h₂
        have h₃ := Excision.mem_pull_sideSub _
          (ContinuousMap.const (TopologicalSimplex 0) u) h₂
        rw [(Stage.fieldPullbacks (labelType (n + 2) (PairLabel n))).pull_pull] at h₃
        exact isAdmissible_wallLabelSide_id_iff.1 h₃
    obtain ⟨y, G, hwall, hkeep, hy⟩ := exists_deformation_completedWall (x := x') hxS hbd
    refine ⟨fun {a} w ↦ G.family ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w),
      fun {a a'} α w ↦ (DimensionOne.pullField_map α _).symm.trans
        (G.natural _ _ (TopologicalSimplex.map α)), fun u ↦ G.start _ _ fun _ ↦ rfl,
      fun w ↦ Strata.isAdmissible_of_atParam _ fun t ↦ ?_,
      fun w hw ↦ Strata.isAdmissible_of_atParam _ fun t ↦ ?_⟩
    · rw [G.atParam_family]
      exact hwall _ (mem_univ _) _
    · rw [G.atParam_family, isAdmissible_wallLabelSide_id_iff]
      rcases hw t with ht | ht
      · rw [show ContinuousMap.fst.comp w t = 1 from ht, G.member_one]
        exact isAdmissible_wallLabelSide_id_iff.1 (IsAdmissible.piece_top
          (S := completedSide n) (isAdmissible_wallLabelSide_id_iff.2 hy)
          (Stage.isPiece_pullField _ _ _))
      · exact hkeep _ ht _

/-- **The completed bordisms with a collar are local through the collared filtration.** -/
theorem isLocal_toCollarTop_forgetCollar :
    Local.IsLocal (toCollarTop n ≫ forgetCollar n (n + 2)) := by
  have e : toCollarTop n ≫ forgetCollar n (n + 2) =
      (Local.Sub.homOfLE (show Local.Sub.inter (sideSub (completedSide n)) (collarSub (n + 1)
          (PairLabel n)) ≤ sideSub (completedSide n) from fun _ _ _ h ↦ h.1) ≫
        Local.Sub.homOfLE (show sideSub (completedSide n) ≤
          sideSub (labelledWallSide (n + 1) (PairLabel n)) from
            fun _ _ _ h ↦ Folded.isAdmissible_labelledWallSide h)) ≫
        forgetWall (PairLabel n) (n + 1) := by
    ext d l z
    exact Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl)
  rw [e]
  exact ((Folded.isLocal_inter_collarSub (completedSide n)
    (fun _ h ↦ Folded.isAdmissible_labelledWallSide h)
    (fun _ r h ↦ Folded.isAdmissible_wallData_sheared h r)
    fun _ h' r h ↦ Folded.isAdmissible_wallData_straighten h' r h).comp
      (isLocal_completedSide_le n)).comp (isLocal_forgetWall (PairLabel n) (n + 1))

/-- **The comparison at the crossing.** For a vertex of the bottom of the collared filtration
which is the crossing up to a path after forgetting the labels. -/
theorem exists_local_toCollarTop
    (x : ((collarFiltration (n + 1) 0).toDiagram.obj (crossingIndex (n + 1))) _⦋0⦌)
    (hx : SSet.π₀.mk (((forgetCollar n 0).app (crossingIndex (n + 1))).app (op ⦋0⦌) x) =
      SSet.π₀.mk (sideCrossing (n + 1))) :
    ∃ (φ : (collarFiltration (n + 1) (n + 2)).toDiagram ⟶ (sideSub (wallSide (n + 1))).toDiagram)
      (Y : Local.Diagram (n + 2)) (ψ : Y ⟶ (collarFiltration (n + 1) (n + 2)).toDiagram)
      (y : (Y.obj (crossingIndex (n + 1))) _⦋0⦌),
      φ ≫ (sideSub (wallSide (n + 1))).ι =
          (collarFiltration (n + 1) (n + 2)).ι ≫ forgetLabels (n + 2) ∧
        Local.IsLocal (ψ ≫ φ) ∧
        SSet.π₀.mk ((ψ.app _).app (op ⦋0⦌) y) = SSet.π₀.mk (((Local.Sub.homOfLE
          (monotone_collarFiltration (Nat.zero_le (n + 2)))).app _).app (op ⦋0⦌) x) ∧
        SSet.π₀.mk (((ψ ≫ φ).app _).app (op ⦋0⦌) y) = SSet.π₀.mk (sideCrossing (n + 1)) := by
  let x₀ := ((forgetLabels (n + 2)).app (crossingIndex (n + 1))).app (op ⦋0⦌) x.1
  have hx₀ : (collarFiltration (n + 1) 0).Mem
      (((constLabel (0 : Fin (n + 2) → Fin (n + 2) → ℝ)).app _).app _ x₀) :=
    ⟨fun p h0 c hc hcrit ↦ (CriticalData.not_isInFiltration_zero _ (x.2.1 p h0 c hc hcrit)).elim,
      ⟨x.2.2.frame_tangent, x.2.2.frame_normal, x.2.2.product⟩⟩
  have hwall := (Folded.collarFiltration_eq (n := n) 0).le _ x.2
  let y : ((Local.Sub.inter (sideSub (completedSide n))
      (collarSub (n + 1) (PairLabel n))).toDiagram.obj (crossingIndex (n + 1))) _⦋0⦌ :=
    ⟨((constLabel (0 : PairLabel n)).app _).app _ x₀,
      ⟨fun p h0 ↦ ⟨(hwall.1.1 p h0).1, fun c hc hcrit ↦
        (CriticalData.not_isInFiltration_zero _ ((hwall.1.1 p h0).2 c hc hcrit)).elim⟩, hwall.1.2⟩,
      ⟨x.2.2.frame_tangent, x.2.2.frame_normal, x.2.2.product⟩⟩
  refine ⟨forgetCollar n (n + 2), _, toCollarTop n, y, rfl,
    isLocal_toCollarTop_forgetCollar, ?_, hx⟩
  have hpath := π₀_mk_constLabel_forgetLabels (collarFiltration (n + 1) 0)
    (fun {_ _ z} r hz ↦ ⟨fun p h0 c hc hcrit ↦
      (CriticalData.not_isInFiltration_zero _ (hz.1 p h0 c hc hcrit)).elim,
        ⟨hz.2.frame_tangent, hz.2.frame_normal, hz.2.product⟩⟩) x hx₀
  refine (congrArg SSet.π₀.mk (Subtype.ext ?_)).trans (congrArg (SSet.mapπ₀ ((Local.Sub.homOfLE
    (monotone_collarFiltration (Nat.zero_le (n + 2)))).app _)) hpath).symm
  exact StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl (map_zero (padLabel n))

end CobordismProgram.Wall
