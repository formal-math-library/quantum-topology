import Canon.Bordism.Cylinder
import Canon.Lemmas.DefectTQFT.Orbifold.PointModel
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.Interval

/-!
# The cylinder over the point as a triangulated space

One edge triangulates the cylinder over the positive point.

## Main definitions

* `DefectTQFT.IntervalModel.intervalTriangulation`: this triangulation.
-/

noncomputable section

namespace DefectTQFT.IntervalModel

open scoped Manifold ContDiff
open AbstractSimplicialComplex PointModel

attribute [local instance] PointModel.uniquePointCarrier

/-- The carrier of the cylinder over the point as the segment times the point. -/
abbrev toProduct := BordismB.cylinderDiffeomorph BordismB.point

/-- A segment times a point is the segment. -/
def fstHomeomorph : Set.Icc (0 : ℝ) 1 × BordismB.point.carrier ≃ₜ unitInterval where
  toFun := Prod.fst
  invFun t := (t, default)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun := continuous_fst
  continuous_invFun := continuous_id.prodMk continuous_const

/-- The triangulation of the cylinder over the point by one edge. -/
def intervalTriangulation : TriangulationB (BordismB.cylinder BordismB.point).carrier :=
  TriangulationB.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin 2))
    (((Homeomorph.setCongr realization_top).trans stdSimplexHomeomorphUnitInterval).trans
      (fstHomeomorph.symm.trans toProduct.toHomeomorph.symm))

theorem apply_eq (y : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization) :
    intervalTriangulation.toHomeomorph y = toProduct.symm
      (⟨(y : Fin 2 → ℝ) 1, mem_Icc_of_mem_stdSimplex (realization_top.subset y.2) 1⟩, default) :=
  rfl

theorem isOfClass : intervalTriangulation.IsOfClass (𝓡∂ 1) 1 := by
  refine ⟨le_rfl, fun s hs => ⟨fun w : Fin 2 → ℝ =>
    toProduct.symm (Set.projIcc (0 : ℝ) 1 zero_le_one (w 1), default), fun y hy => ?_, ?_, ?_⟩⟩
  · refine Eq.trans ?_ (apply_eq y).symm
    exact congrArg (fun c => toProduct.symm (c, default))
      (Set.projIcc_of_mem zero_le_one (mem_Icc_of_mem_stdSimplex hy.1 (1 : Fin 2)))
  · refine (toProduct.symm.contMDiff.of_le (by simp)).comp_contMDiffOn
      (ContMDiffOn.prodMk ?_ contMDiffOn_const)
    exact unitInterval.contMDiffOn_projIcc_comp (F := Fin 2 → ℝ) (contDiff_apply ℝ ℝ (1 : Fin 2))
      fun w hw => mem_Icc_of_mem_stdSimplex hw.1 (1 : Fin 2)
  · intro y hy L hL v hv hsum hLv
    have hΨ := (((contMDiff_fst (I := 𝓡∂ 1) (J := 𝓡 0) (n := 1)).comp
      (toProduct.contMDiff.of_le (by simp))).mdifferentiable one_ne_zero
        (toProduct.symm
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((show Fin 2 → ℝ from y) 1), default))).hasMFDerivAt
    have h := hΨ.comp_hasMFDerivWithinAt y hL
    refine TriangulationB.eq_zero_of_hasMFDerivWithinAt_coord (s := s) (fun w hw => ?_) hy h hv
      hsum ?_
    · show ((toProduct (toProduct.symm _)).1 : ℝ) = _
      rw [Diffeomorph.apply_symm_apply]
      exact congrArg Subtype.val
        (Set.projIcc_of_mem zero_le_one (mem_Icc_of_mem_stdSimplex hw.1 (1 : Fin 2)))
    · show (mfderiv _ _ _ _) (L v) = 0
      rw [hLv]
      exact (mfderiv _ _ _ _).map_zero

/-- The point of the half-line with coordinate zero starts both collars at the ends. -/
theorem collar_eq {t : EuclideanHalfSpace 1} (ht : t.1 0 = 0) :
    BordismB.collarProfile (Manifold.halfLineCoord t) = 0 := by
  simp [BordismB.collarProfile, Manifold.halfLineCoord, ht]

end DefectTQFT.IntervalModel

end
