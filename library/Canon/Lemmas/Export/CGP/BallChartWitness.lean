/-
A ball chart of the round unknot of the 3-sphere, and charts that are none.
-/
import Canon.Export.CGP.BallChart
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.SpaceChart

/-!
# Ball charts of the round unknot and of a coupon

An inverse stereographic projection whose pole lies on the round unknot reads the unknot as a
straight line through the centre, and is a ball chart.  One whose pole is off the unknot sees a
round circle, which is not star-shaped about its point, and is none.

## Main results

* `Export.isBallChart_roundGraph`: the ball chart.
* `Export.not_isBallChart_roundGraph`: a chart at a point of the unknot that is none.
* `Export.not_isBallChart_void`: the empty graph has no ball chart.
* `Export.exists_isBallChart_coupon_corner`: a coupon has a ball chart at a corner, where the
  graph is a sector.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Export

/-- The rotation `(a, b, c, d) ↦ (d, a, c, b)` of `ℝ⁴`. -/
def poleRotation : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1 * Equiv.swap 1 3)

/-- The coordinates of a rotated point. -/
theorem poleRotation_apply (x : EuclideanSpace ℝ (Fin 4)) :
    poleRotation x = !₂[x 3, x 0, x 2, x 1] := by
  ext i
  fin_cases i <;> simp [poleRotation, LinearIsometryEquiv.piLpCongrLeft_apply] <;> rfl

/-- The rotation has determinant one. -/
theorem det_poleRotation :
    LinearMap.det (poleRotation.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (poleRotation.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [poleRotation_apply]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

/-- The rotation as a diffeomorphism of the 3-sphere. -/
def rotationDiffeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv poleRotation
  contMDiff_toFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) poleRotation).of_le le_top
  contMDiff_invFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) poleRotation.symm).of_le le_top

/-- The rotation of the sphere acts as the rotation of space. -/
theorem coe_rotationDiffeomorph (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (rotationDiffeomorph x : EuclideanSpace ℝ (Fin 4)) = poleRotation x :=
  rfl

/-- The inverse stereographic projection followed by the rotation. -/
def lineChart (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  rotationDiffeomorph (Knot.stereoInv v)

/-- The chart reads the great circle as the first axis. -/
theorem lineChart_mem_greatCircle_iff (v : EuclideanSpace ℝ (Fin 3)) :
    lineChart v ∈ Sphere3.greatCircle ↔ v 1 = 0 ∧ v 2 = 0 := by
  have h : ‖Knot.stereoVec v‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (Knot.stereoVec_ne_zero v))
  simp [lineChart, Sphere3.greatCircle, coe_rotationDiffeomorph, poleRotation_apply, Knot.stereoInv, Knot.stereoVec]
  tauto

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The round unknot has a ball chart about one of its points. -/
theorem isBallChart_roundGraph (X : C) (d : Bool) : IsBallChart (roundGraph X d) lineChart := by
  have hA : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (rotationDiffeomorph) :=
    (Manifold.preserves_sphereEquiv_iff 3 poleRotation).2 (by rw [det_poleRotation]; norm_num)
  refine ⟨fun v => ?_,
    (EquivLike.injective (rotationDiffeomorph)).comp
      Knot.stereoInv_injective, ?_, ?_, ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
        (Filter.Eventually.of_forall fun y => Knot.contMDiff_stereoInv y)
        (Knot.mfderiv_stereoInv_bijective v))
      (rotationDiffeomorph.isLocalDiffeomorph _)
  · exact Manifold.Orientation.Preserves.comp hA Knot.preserves_stereoInv
      (rotationDiffeomorph.mdifferentiable (by simp))
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp))
  · rw [roundGraph_support, lineChart_mem_greatCircle_iff]
    simp
  · intro v _ hv t _ _
    rw [roundGraph_support, lineChart_mem_greatCircle_iff] at hv ⊢
    simp [hv.1, hv.2]

/-- An inverse stereographic projection centred at a point of the round unknot with pole off it
is no ball chart. -/
theorem not_isBallChart_roundGraph (X : C) (d : Bool) :
    ¬ IsBallChart (roundGraph X d)
      fun v => Knot.stereoInv (v + EuclideanSpace.single 0 (1 : ℝ)) := by
  rintro ⟨-, -, -, -, h⟩
  have hv : (EuclideanSpace.single 0 (-2 : ℝ) : EuclideanSpace ℝ (Fin 3)) ∈ closedBall 0 4 := by
    simp
    norm_num
  have h1 := h _ hv ?_ (1 / 2) (by norm_num) (by norm_num [norm_smul])
  · rw [roundGraph_support] at h1
    have h2 := h1.2
    simp [Knot.stereoInv, Knot.stereoVec, EuclideanSpace.norm_eq, Fin.sum_univ_succ] at h2
  · rw [roundGraph_support]
    refine ⟨?_, ?_⟩ <;>
      simp [Knot.stereoInv, Knot.stereoVec, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    norm_num

/-- A coupon without ribbons has a ball chart at a corner: the graph is a quarter plane there, so
it contains a point of the ball and not its opposite. -/
theorem exists_isBallChart_coupon_corner (f : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ (T : InManifold C (Manifold.Orientation.euclidean 3))
      (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsBallChart T φ ∧ φ (EuclideanSpace.single 1 1) ∈ T.support ∧
        φ (EuclideanSpace.single 1 (-1)) ∉ T.support := by
  let o : ℝ × ℝ × ℝ := (1 / 2, 1 / 4, 1 / 4)
  have ho : o ∈ openCube := by norm_num [o, openCube, openSquare]
  have ho' : (o.1, o.2.1 + 1 / 4, o.2.2 + 1 / 4) ∈ openCube := by
    norm_num [o, openCube, openSquare]
  let D : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    Diagram.floatingRect rfl rfl o (1 / 4) (1 / 4) (by norm_num) (by norm_num) ho ho' f
  let T := (InManifold.Drawing.mk D univ Skein.ofCoords3 isOpen_univ (subset_univ _)
    Skein.ofCoords3.contMDiff.contMDiffOn injective_ofCoords3.injOn
    fun p _ => preserves_ofCoords3 p).graph (M := EuclideanSpace ℝ (Fin 3))
  have hT : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ T.support ↔
      x 0 = 1 / 2 ∧ x 1 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ x 2 ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
    intro x
    rw [show T.support = Skein.ofCoords3 '' D.support from InManifold.Drawing.support_graph _]
    constructor
    · rintro ⟨_, (hr | hc), rfl⟩
      · obtain ⟨r, -⟩ := mem_iUnion.1 hr
        exact r.elim0
      · obtain ⟨c, q, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hc
        simp only [mem_Icc] at h1 h2
        simp [D, o, Diagram.floatingRect, flatPlaque, Skein.ofCoords3_apply]
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
    · rintro ⟨h0, ⟨h1, h1'⟩, h2, h2'⟩
      refine ⟨flatPlaque o (1 / 4) (1 / 4) (4 * x 1 - 1, 4 * x 2 - 1), Or.inr (mem_iUnion.2
        ⟨(0 : Fin 1), _, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩), ?_⟩
      rw [Skein.ofCoords3_apply]
      ext i
      fin_cases i <;> simp [o, flatPlaque, h0] <;> ring
  let P : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 1 / 4, 1 / 4]
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => (1 / 32 : ℝ) • v + P
  have hφi : ∀ v i, φ v i = 1 / 32 * v i + ![(1 / 2 : ℝ), 1 / 4, 1 / 4] i := fun v i => rfl
  have hφ : IsBallChart T φ := by
    refine ⟨({ toFun := φ
               invFun := fun w => (32 : ℝ) • (w - P)
               left_inv := fun v => by simp [φ, smul_smul]
               right_inv := fun w => by simp [φ, smul_smul]
               contMDiff_toFun := contMDiff_iff_contDiff.2
                ((contDiff_id.const_smul (1 / 32 : ℝ)).add contDiff_const)
               contMDiff_invFun := contMDiff_iff_contDiff.2
                (show ContDiff ℝ ∞ (fun w => (32 : ℝ) • (w - P)) from
                  (contDiff_id.sub contDiff_const).const_smul _) } :
        EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)).isLocalDiffeomorph,
      ?_, fun z => ?_, (hT _).2 ⟨by simp [hφi], by norm_num [hφi],
        by norm_num [hφi, Matrix.cons_val_two]⟩, fun v _ hv t ht htv => (hT _).2 ?_⟩
    · exact (add_left_injective P).comp (smul_right_injective _ (by norm_num))
    · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
      rw [show fderiv ℝ φ z = (1 / 32 : ℝ) • ContinuousLinearMap.id ℝ _ from
        (((hasFDerivAt_id z).const_smul (1 / 32 : ℝ)).add_const P).fderiv]
      simp [ContinuousLinearMap.det, LinearMap.det_smul]
    · obtain ⟨h0, ⟨h1, -⟩, h2, -⟩ := (hT _).1 hv
      have h4 := fun i => abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le (t • v) i).trans (mem_closedBall_zero_iff.1 htv)))
      have h41 := h4 1
      have h42 := h4 2
      simp [hφi, Matrix.cons_val_two] at h0 h1 h2 h41 h42 ⊢
      refine ⟨Or.inr h0, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  refine ⟨T, φ, hφ, (hT _).2 ?_, fun h => ?_⟩
  · exact ⟨by simp [hφi], by norm_num [hφi],
      by norm_num [hφi, Matrix.cons_val_two, show ¬((2 : Fin 3) = 1) by decide]⟩
  · have := ((hT _).1 h).2.1.1
    norm_num [φ, P] at this

/-- The empty graph has no ball chart. -/
theorem not_isBallChart_void {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (φ : EuclideanSpace ℝ (Fin 3) → M) :
    ¬ IsBallChart (InManifold.void (C := C) o) φ := by
  rintro ⟨-, -, -, h, -⟩
  rwa [InManifold.void_support] at h

/-- A ball chart centres on the graph. -/
theorem IsBallChart.center_mem {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {T : InManifold C o} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsBallChart T φ) : φ 0 ∈ T.support :=
  h.2.2.2.1

end Export

end
