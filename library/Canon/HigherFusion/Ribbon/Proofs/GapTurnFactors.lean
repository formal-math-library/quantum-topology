import Canon.HigherFusion.Ribbon.Proofs.FramePathPictures
import Canon.HigherFusion.Ribbon.Proofs.GapTurns

/-!
# The turn of a gap as a framed picture

The rotations about the last axis by an angle are joined to the identity by the rotations by its
multiples in `[0, 1]`.  Factoring this path off the turn of a gap leaves a framed picture, natural
in the operators that keep the gap on either side.  At the vertex `0` of the interval it is the
operator, at the vertex `1` the loop of one turn of the frames followed by the operator.  So on a
cell of one step it restricts to the framed turns of the two levels, which makes the path from a
value to its turn natural in morphisms.

## Main definitions

* `HigherFusion.axisPath α`: the paths of rotations about the last axis.
* `HigherFusion.gapTurnFactor w hw τ`: the framed factor of the turn.

## Main results

* `HigherFusion.picture_comp_gapTurnFactor`: the factorisation.
* `HigherFusion.operator_comp_gapTurnFactor`, `HigherFusion.gapTurnFactor_comp_operator`
* `HigherFusion.gapTurnFactor_zero`, `HigherFusion.gapTurnFactor_one`
-/

open scoped Matrix Real

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

/-- Rotating by an angle and then by another is rotating by their sum. -/
theorem axisMatrix_mul (α β : ℝ) : axisMatrix α * axisMatrix β = axisMatrix (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- The rotation by the angle zero is the identity. -/
theorem axisMatrix_zero : axisMatrix 0 = 1 := by
  simp [axisMatrix, ← Matrix.one_fin_three]

/-- The rotations about the last axis depend continuously on the angle. -/
theorem continuous_axisMatrix : Continuous axisMatrix := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [axisMatrix] <;> fun_prop

variable {l m : ℕ}

/-- A family of angles gives the paths of rotations by their multiples. -/
def axisPath (α : C(ExtSimplex l, ℝ)) : FramePath l where
  rot := ⟨fun s => axisRotation (α s),
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_axisMatrix.comp' α.continuous) _) _⟩
  frame := ⟨fun p => axisMatrix ((p.2 : ℝ) * α p.1),
    continuous_axisMatrix.comp' ((continuous_subtype_val.comp' continuous_snd).mul
      (α.continuous.comp' continuous_fst))⟩
  frame_zero _ := by simp [axisMatrix_zero]
  frame_one _ := by
    change axisMatrix _ = axisMatrix _
    simp
  det_pos s t := by
    change 0 < (axisMatrix _).det
    refine lt_of_lt_of_eq one_pos (Eq.symm ?_)
    exact (axisRotation ((t : ℝ) * α s)).2

/-- The angles add. -/
theorem axisPath_mul (α β : C(ExtSimplex l, ℝ)) :
    axisPath α * axisPath β = axisPath (α + β) :=
  FramePath.ext (ContinuousMap.ext fun _ => Subtype.ext (Subtype.ext (axisMatrix_mul _ _)))
    (ContinuousMap.ext fun _ => (axisMatrix_mul _ _).trans
      (congrArg axisMatrix (mul_add _ _ _).symm))

/-- The constant angle zero gives the constant paths. -/
theorem axisPath_zero : axisPath (0 : C(ExtSimplex l, ℝ)) = 1 :=
  FramePath.ext (ContinuousMap.ext fun _ => Subtype.ext (Subtype.ext axisMatrix_zero))
    (ContinuousMap.ext fun _ => (congrArg axisMatrix (mul_zero _)).trans axisMatrix_zero)

/-- Pulling back the angles pulls back the paths. -/
theorem comap_axisPath (f : Fin (m + 1) →o Fin (l + 1)) (α : C(ExtSimplex l, ℝ)) :
    (axisPath α).comap f = axisPath (α.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map _⟩) :=
  rfl

variable {J K N : BoxCell} {w : J ⟶ K} {w' : K ⟶ N}

/-- Factoring the path of rotations off the turn of a gap leaves a framed picture. -/
def gapTurnFactor (w : J ⟶ K) (τ : Fin (J.cell.dim + 1) →o Fin 2) (hw : KeepsGap w) :
    BoxCell.toFramed.obj J ⟶ BoxCell.toFramed.obj K :=
  ⟨FramePath.picture (J := J.cell) (axisPath (-angleAlong τ)) ≫ gapTurn w τ hw,
    ContinuousMap.ext fun (s : ExtSimplex J.cell.dim) => Subtype.ext (Subtype.ext (by
      change axisMatrix (turnAngle (ExtSimplex.map τ (ExtSimplex.map OrderHom.id s))) *
        axisMatrix (-turnAngle (ExtSimplex.map τ s)) = 1
      rw [OrderHom.id_coe, ExtSimplex.map_id, axisMatrix_mul, add_neg_cancel, axisMatrix_zero]))⟩

/-- **The path of rotations followed by the framed factor is the turn.** -/
theorem picture_comp_gapTurnFactor (τ : Fin (J.cell.dim + 1) →o Fin 2) (hw : KeepsGap w) :
    FramePath.picture (J := J.cell) (axisPath (angleAlong τ)) ≫
      FramedPictureCell.incl.map (gapTurnFactor w τ hw) = gapTurn w τ hw := by
  change _ ≫ FramePath.picture (J := J.cell) _ ≫ gapTurn w τ hw = _
  rw [← Category.assoc]
  refine (congrArg (· ≫ gapTurn w τ hw) ?_).trans (Category.id_comp _)
  rw [FramePath.picture_comp, axisPath_mul, neg_add_cancel, axisPath_zero]
  exact FramePath.picture_one

/-- **An operator that keeps the gap, then the factor, is the factor over the composite.** -/
theorem operator_comp_gapTurnFactor (hw : KeepsGap w) (hw' : KeepsGap w')
    (σ : Fin (K.cell.dim + 1) →o Fin 2) :
    BoxCell.toFramed.map w ≫ gapTurnFactor w' σ hw' =
      gapTurnFactor (w ≫ w') (σ.comp w.1.1) (hw.comp hw') := by
  refine Subtype.ext ?_
  change BoxCell.toPicture.map w ≫ FramePath.picture (J := K.cell) _ ≫ gapTurn w' σ hw' =
    FramePath.picture (J := J.cell) _ ≫ _
  have e : (axisPath (-angleAlong σ)).comap w.1.1 = axisPath (-angleAlong (σ.comp w.1.1)) :=
    (comap_axisPath _ _).trans (congrArg axisPath
      (ContinuousMap.ext fun s => congrArg Neg.neg (angleAlong_comp σ w.1.1 s).symm))
  have h₁ := FramePath.toPicture_comp_picture w (axisPath (-angleAlong σ))
  rw [e] at h₁
  exact (Category.assoc (BoxCell.toPicture.map w)
      (FramePath.picture (J := K.cell) (axisPath (-angleAlong σ))) (gapTurn w' σ hw')).symm.trans
    ((congrArg (· ≫ gapTurn w' σ hw') h₁).trans
      ((Category.assoc (FramePath.picture (J := J.cell) (axisPath (-angleAlong (σ.comp w.1.1))))
          (BoxCell.toPicture.map w) (gapTurn w' σ hw')).trans
        (congrArg (FramePath.picture (J := J.cell) (axisPath (-angleAlong (σ.comp w.1.1))) ≫ ·)
          (operator_comp_gapTurn hw hw' σ))))

/-- **The factor, then an operator that keeps the gap, is the factor over the composite.** -/
theorem gapTurnFactor_comp_operator (τ : Fin (J.cell.dim + 1) →o Fin 2) (hw : KeepsGap w)
    (hw' : KeepsGap w') :
    gapTurnFactor w τ hw ≫ BoxCell.toFramed.map w' =
      gapTurnFactor (w ≫ w') τ (hw.comp hw') := by
  refine Subtype.ext ?_
  change (FramePath.picture (J := J.cell) _ ≫ gapTurn w τ hw) ≫ BoxCell.toPicture.map w' = _
  exact (Category.assoc _ _ _).trans (congrArg (FramePath.picture (J := J.cell) _ ≫ ·)
    (gapTurn_comp_operator τ hw hw'))

/-- The loop of one turn of the frames: the picture at the vertex `1` of the interval. -/
def turnLoop (J : BoxCell) : BoxCell.toFramed.obj J ⟶ BoxCell.toFramed.obj J :=
  FramePath.loopPicture (J := FramedPictureCell.mk J.cell)
    (axisPath (ContinuousMap.const (ExtSimplex J.cell.dim) (2 * π)))
    (ContinuousMap.ext fun _ => Subtype.ext (Subtype.ext (by
      change axisMatrix (2 * π) = 1
      simp [axisMatrix, ← Matrix.one_fin_three])))

/-- Operators carry the loop of one turn to the loop of one turn. -/
theorem operator_comp_turnLoop (u : J ⟶ K) :
    BoxCell.toFramed.map u ≫ turnLoop K = turnLoop J ≫ BoxCell.toFramed.map u :=
  Subtype.ext ((FramePath.toPicture_comp_picture u _).trans rfl)

/-- **At the vertex `0` of the interval the factor is the operator.** -/
theorem gapTurnFactor_zero (hw : KeepsGap w) :
    gapTurnFactor w (OrderHom.const _ 0) hw = BoxCell.toFramed.map w := by
  refine Subtype.ext ?_
  change FramePath.picture (J := J.cell) _ ≫ gapTurn w (OrderHom.const _ 0) hw = _
  rw [gapTurn_const hw 0]
  refine (congrArg (· ≫ BoxCell.toPicture.map w) ?_).trans (Category.id_comp _)
  refine Eq.trans (congrArg (fun α => FramePath.picture (J := J.cell) (axisPath α)) ?_)
    ((congrArg FramePath.picture axisPath_zero).trans FramePath.picture_one)
  refine ContinuousMap.ext fun s => ?_
  change -angleAlong (OrderHom.const _ 0) s = 0
  rw [angleAlong_const]
  simp [turnAngle, ExtSimplex.vertex]

/-- **At the vertex `1` it is the loop of one turn followed by the operator.** -/
theorem gapTurnFactor_one (hw : KeepsGap w) :
    gapTurnFactor w (OrderHom.const _ 1) hw = turnLoop J ≫ BoxCell.toFramed.map w := by
  refine Subtype.ext ?_
  change FramePath.picture (J := J.cell) _ ≫ gapTurn w (OrderHom.const _ 1) hw =
    FramePath.picture (J := J.cell) _ ≫ BoxCell.toPicture.map w
  rw [gapTurn_const hw 1]
  refine congrArg (fun α => FramePath.picture (J := J.cell) (axisPath α) ≫ _) ?_
  refine ContinuousMap.ext fun s => ?_
  change -angleAlong (OrderHom.const _ 1) s = 2 * π
  rw [angleAlong_const]
  simp [turnAngle, ExtSimplex.vertex]

end HigherFusion

end
