import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.HalfIntervalTarget
import Canon.Bordism.Higher.FramedAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Turning the frame of the half-interval back

In dimension three the frame of the half-interval is a cyclic permutation of the standard one,
a rotation by a third of a full turn, so the cube with this frame is joined to the standard
framed point by the rotations about the diagonal.

## Main results

* `HigherFusion.HalfInterval.π₀_targetVertex`: in dimension three the target of the
  half-interval is in the component of the included framed point.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismProgram
open CobordismProgram.Retract Matrix

noncomputable section

namespace HigherFusion.HalfInterval

/-- The circulant matrix with first row `a`, `b`, `c`. -/
def circulantThree (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a, b, c; c, a, b; b, c, a]

/-- The rotation by `t` times a third of a full turn about the diagonal. -/
def diagonalTurn (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  circulantThree ((1 + 2 * Real.cos (2 * Real.pi / 3 * t)) / 3)
    ((1 - Real.cos (2 * Real.pi / 3 * t)) / 3 + Real.sin (2 * Real.pi / 3 * t) / √3)
    ((1 - Real.cos (2 * Real.pi / 3 * t)) / 3 - Real.sin (2 * Real.pi / 3 * t) / √3)

/-- It is orthogonal. -/
theorem diagonalTurn_mem (t : ℝ) : diagonalTurn t ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, diagonalTurn]
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 3 * t)
  generalize Real.sin (2 * Real.pi / 3 * t) = s at h
  generalize Real.cos (2 * Real.pi / 3 * t) = c at h
  have hr : (s / √3) ^ 2 = s ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  generalize s / √3 = r at hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circulantThree, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
      | linear_combination (2 : ℝ) * hr + 2 / 3 * h
      | linear_combination -hr - 1 / 3 * h

/-- It starts at the identity. -/
theorem diagonalTurn_zero : diagonalTurn 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalTurn, circulantThree] <;> norm_num

/-- It ends at the cyclic permutation. -/
theorem diagonalTurn_one : diagonalTurn 1 = circulantThree 0 1 0 := by
  have hang : 2 * Real.pi / 3 * 1 = Real.pi - Real.pi / 3 := by ring
  have hs : √3 ≠ 0 := by positivity
  rw [diagonalTurn, hang, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  have h : √3 / 2 / √3 = 1 / 2 := by field_simp
  rw [h]
  norm_num

/-- It is continuous. -/
theorem continuous_diagonalTurn : Continuous diagonalTurn := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [diagonalTurn, circulantThree] <;> fun_prop

/-- The simplex of rotations along an edge. -/
def turnSimplex : C(ExtSimplex 1, Matrix.orthogonalGroup (Fin 3) ℝ) :=
  ⟨fun s => ⟨diagonalTurn (weightTime edgeTime s.1), diagonalTurn_mem _⟩,
    Continuous.subtype_mk (continuous_diagonalTurn.comp
      ((contDiff_weightTime edgeTime).continuous.comp continuous_subtype_val)) _⟩

/-- The standard point, constant along an edge. -/
def constPointEdge : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋1⦌ :=
  (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3))).σ 0 (PBordFrGamma.point 3)

/-- The edge of framed points along the rotations. -/
def turnEdge : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋1⦌ :=
  StableStrTuple.rotate turnSimplex constPointEdge

/-- The rotations at an end of the edge. -/
theorem turnEdge_δ (j : Fin 2) :
    (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3))).δ j turnEdge =
      StableStrTuple.rotate
        (ContinuousMap.const _ ⟨diagonalTurn (if j = 0 then 1 else 0), diagonalTurn_mem _⟩)
        (PBordFrGamma.point 3) := by
  refine (StableStrTuple.rotate_spatial turnSimplex (SimplexCategory.δ j).toOrderHom
    constPointEdge).trans ?_
  refine congrArg₂ (fun γ p => StableStrTuple.rotate γ p) (ContinuousMap.ext fun s => ?_) ?_
  · refine Subtype.ext ?_
    show diagonalTurn (ExtSimplex.stepTime edgeTime
      (ExtSimplex.map (SimplexCategory.δ j).toOrderHom s)) = diagonalTurn (if j = 0 then 1 else 0)
    rw [stepTime_edge]
  · fin_cases j
    · exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self'
        (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3))) (i := 0) rfl) _
    · exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ'
        (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3))) (i := 0) rfl) _

/-- The cube with the frame of the half-interval is in the component of the framed point. -/
theorem π₀_turnedPoint :
    SSet.π₀.mk (X := ((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3))) (turnedPoint 2) =
      SSet.π₀.mk (PBordFrGamma.point 3) := by
  refine (SSet.π₀.sound (X := ((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3)))
    { edge := turnEdge
      src_eq := ?_
      tgt_eq := ?_ }).symm
  · refine (turnEdge_δ 1).trans (Eq.trans ?_ (StableStrTuple.rotate_one _))
    refine congrArg (fun γ => StableStrTuple.rotate γ _) ?_
    exact ContinuousMap.ext fun _ => Subtype.ext ((by simp [diagonalTurn_zero] :
      diagonalTurn (if (1 : Fin 2) = 0 then 1 else 0) = 1))
  · refine (turnEdge_δ 0).trans (StableStrTuple.postcomp_congr (funext fun q => ?_) _ _ _)
    refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) q.2.proj) ?_
    refine (orthogonalLinearEquiv_apply _ _).trans ?_
    ext i
    fin_cases i <;>
      simp [crossingTurn, crossingFrame, diagonalTurn_one, circulantThree, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, finRotate_apply]

/-- **The target of the half-interval in dimension three** is in the component of the included
framed point. -/
theorem π₀_targetVertex :
    SSet.π₀.mk (X := ((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (zeroIndex 3))) (targetVertex 2) =
      SSet.π₀.mk ((((PBordFrBdryGamma.inclusion 2 3).app (1 : ℕ)).app
        (op (zeroIndex 3))).app (op ⦋0⦌) (PBordFrGamma.point 3)) := by
  refine (SSet.π₀.sound (X := ((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (zeroIndex 3)))
    { edge := slideEdge 2
      src_eq := slideEdge_start
      tgt_eq := slideEdge_finish }).trans ?_
  exact congrArg
    (SSet.mapπ₀ (((PBordFrBdryGamma.inclusion 2 3).app (1 : ℕ)).app (op (zeroIndex 3))))
    π₀_turnedPoint

end HigherFusion.HalfInterval
