/-
The curvature of connections on bounding four-manifolds and on normed spaces.
-/
import Canon.Lemmas.Bordism.FlatConnection
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CurvatureFormula
import Canon.Lemmas.Manifold.AlgebraConnection.Alternatization
import Canon.Lemmas.Manifold.VectorBundle.ConnectionOfForm
import Canon.Lemmas.FurtherNotions.TopologicalWedge

/-!
# The curvature `dA + A ∧ A`

The curvature of a connection on a tangent bundle is a two-form with values in the endomorphisms of
the tangent spaces.  This file computes it for the smooth connections of a four-manifold with
boundary, from the connection form in the chart at each point, and for the connections `d + A` of a
normed space.

## Main definitions

* `ComparisonTheorems.FramingNumber.curvatureTwoForm D a`: the two-form `D + a ∧ a`.
* `ComparisonTheorems.FramingNumber.curvatureForm cov`: the curvature of a smooth connection of a bounding
  four-manifold.
* `ComparisonTheorems.FramingNumber.spaceConnection A`: the connection `d + A` of a normed space.

## Main results

* `ComparisonTheorems.FramingNumber.curvatureForm_fields`,
  `ComparisonTheorems.FramingNumber.spaceConnection_fields`: both are
  `∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` for vector fields smooth at a point.
* `ComparisonTheorems.FramingNumber.contMDiffCovariantDerivative_spaceConnection`: the connection `d + A`
  is smooth if `A` is.
* `ComparisonTheorems.FramingNumber.clmTrace_wedgeAt`: the trace of the exterior square of a two-form.
-/

open Set Filter Manifold VectorField
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

section TwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bilinear map as a multilinear map of two vectors. -/
def pairMultilinear {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] E →L[ℝ] G) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) G where
  toFun m := B (m 0) (m 1)
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> simp
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> simp
  cont := by fun_prop

/-- The alternating form `(u, v) ↦ D u v - D v u + [a u, a v]` with values in the endomorphisms. -/
def curvatureTwoForm (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (a : E →L[ℝ] E →L[ℝ] E) :
    E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) :=
  ContinuousMultilinearMap.alternatization
    (pairMultilinear (D + (ContinuousLinearMap.compL ℝ E E E).bilinearComp a a))

/-- The values of the form. -/
theorem curvatureTwoForm_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (a : E →L[ℝ] E →L[ℝ] E) (u v : E) :
    curvatureTwoForm D a ![u, v] = D u v - D v u + (a u * a v - a v * a u) := by
  refine (AlgebraValuedConnection.alternatization_apply_pair _ u v).trans ?_
  show (D u v + a u * a v) - (D v u + a v * a u) = _
  abel

/-- The trace of the exterior square of a two-form with values in the endomorphisms, as a sum over
all permutations. -/
theorem clmTrace_wedgeAt [FiniteDimensional ℝ E] (r : E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E))
    (v : Fin 4 → E) :
    clmTrace E (wedgeAt r r v) = 1 / 4 * altSum fun σ =>
      clmTrace E (r ![v (σ 0), v (σ 1)] * r ![v (σ 2), v (σ 3)]) := by
  have h3 : ∀ (G : (Fin 4 → E) → E →L[ℝ] E) (u : Fin 4 → E),
      clmTrace E (FurtherNotions.TopologicalWedge.signedSum G u) =
        altSum fun σ => clmTrace E (G (u ∘ σ)) := fun G u => by
    unfold FurtherNotions.TopologicalWedge.signedSum altSum
    rw [map_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, map_zsmul, zsmul_eq_mul]
  rw [FurtherNotions.TopologicalWedge.wedgeAt_apply (p := 2) (q := 2) r r v, map_smul, h3, smul_eq_mul]
  congr 1
  · norm_num [Nat.factorial]
  · refine congrArg altSum (funext fun σ => ?_)
    have h1 : (v ∘ σ) ∘ Fin.castAdd 2 = ![v (σ 0), v (σ 1)] :=
      funext fun i => by fin_cases i <;> rfl
    have h2 : (v ∘ σ) ∘ Fin.natAdd 2 = ![v (σ 2), v (σ 3)] :=
      funext fun i => by fin_cases i <;> rfl
    rw [h1, h2]

end TwoForm

section Bounding

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  (cov : CovariantDerivative boundingCorners BoundingModel (fun x : W => TangentSpace
    boundingCorners x))

/-- The curvature of a connection on a bounding manifold, from its connection form in the chart at
each point. -/
def curvatureForm (x : W) : TangentSpace boundingCorners x [⋀^Fin 2]→L[ℝ]
    (TangentSpace boundingCorners x →L[ℝ] TangentSpace boundingCorners x) :=
  show BoundingModel [⋀^Fin 2]→L[ℝ] (BoundingModel →L[ℝ] BoundingModel) from
  curvatureTwoForm
    (fderivWithin ℝ (connectionForm cov x) (range boundingCorners) (extChartAt boundingCorners x x))
    (connectionForm cov x (extChartAt boundingCorners x x))

/-- The values of the curvature form. -/
theorem curvatureForm_apply (x : W) (u v : BoundingModel) :
    (show BoundingModel [⋀^Fin 2]→L[ℝ] (BoundingModel →L[ℝ] BoundingModel) from
        curvatureForm cov x) ![u, v] =
      localCurvature (connectionForm cov x) (range boundingCorners)
        (extChartAt boundingCorners x x) u v :=
  curvatureTwoForm_apply _ _ u v

variable [T2Space W] {cov}

/-- The curvature form of a smooth connection is its curvature in the chart at each point. -/
theorem curvatureForm_eq_chartCurvature
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (x : W)
    (u v w : BoundingModel) :
    (show BoundingModel [⋀^Fin 2]→L[ℝ] (BoundingModel →L[ℝ] BoundingModel) from
        curvatureForm cov x) ![u, v] w = chartCurvature cov x u v w := by
  rw [curvatureForm_apply, chartCurvature_eq cov x
    (differentiableWithinAt_connectionForm hcov (mem_extChartAt_source x))]
  rfl

/-- The curvature form of a smooth connection on vector fields smooth at a point. -/
theorem curvatureForm_fields (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) {x : W}
    {X Y Z : (q : W) → TangentSpace boundingCorners q}
    (hX : ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (X q)) x)
    (hY : ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (Y q)) x)
    (hZ : ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (Z q)) x) :
    curvatureForm cov x ![X x, Y x] (Z x) =
      cov (fun q => cov Z q (Y q)) x (X x) - cov (fun q => cov Z q (X q)) x (Y x) -
        cov Z x (mlieBracket boundingCorners X Y x) :=
  (curvatureForm_eq_chartCurvature hcov x (X x) (Y x) (Z x)).trans
    (chartCurvature_apply hcov hX hY hZ)

end Bounding

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The connection `d + A` on the tangent bundle of a normed space. -/
def spaceConnection (A : E → E →L[ℝ] E →L[ℝ] E) :
    CovariantDerivative 𝓘(ℝ, E) E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
  (FlatFrame.leviCivita E).addOneForm fun x => (A x).flip

/-- The values of the connection `d + A`. -/
theorem spaceConnection_apply (A : E → E →L[ℝ] E →L[ℝ] E) (Z : (x : E) → TangentSpace 𝓘(ℝ, E) x)
    (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    spaceConnection A Z x v = fderiv ℝ (Z : E → E) x v + A x v (Z x) :=
  rfl

/-- The connection `d + A` is smooth if `A` is. -/
theorem contMDiffCovariantDerivative_spaceConnection {A : E → E →L[ℝ] E →L[ℝ] E}
    (hA : ContDiff ℝ ∞ A) :
    CovariantDerivative.ContMDiffCovariantDerivative (spaceConnection A) ∞ := by
  refine ⟨⟨fun {Z} hZ => contMDiffOn_univ.2 fun x => contMDiffAt_hom_bundle _ |>.2
    ⟨contMDiffAt_id, ?_⟩⟩⟩
  have hZ' : ContDiff ℝ ∞ (Z : E → E) :=
    Bundle.Trivial.contMDiff_vectorField_iff.1 (contMDiffOn_univ.1 hZ)
  have h : ContDiff ℝ ∞ fun x => fderiv ℝ (Z : E → E) x + (A x).flip (Z x) :=
    (hZ'.fderiv_right le_rfl).add
      (((ContinuousLinearMap.flipₗᵢ ℝ E E E).contDiff.comp hA).clm_apply hZ')
  refine h.contMDiff.contMDiffAt.congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
    TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- The curvature `dA + A ∧ A` of the connection `d + A`. -/
def spaceCurvature (A : E → E →L[ℝ] E →L[ℝ] E) (x : E) : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ]
    (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :=
  show E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) from curvatureTwoForm (fderiv ℝ A x) (A x)

/-- The curvature of `d + A` on vector fields smooth at a point. -/
theorem spaceConnection_fields {A : E → E →L[ℝ] E →L[ℝ] E} {x : E} (hA : DifferentiableAt ℝ A x)
    {X Y Z : (y : E) → TangentSpace 𝓘(ℝ, E) y} (hX : CMDiffAt ∞ (T% X) x)
    (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) :
    spaceCurvature A x ![X x, Y x] (Z x) =
      spaceConnection A (fun y => spaceConnection A Z y (Y y)) x (X x) -
        spaceConnection A (fun y => spaceConnection A Z y (X y)) x (Y x) -
        spaceConnection A Z x (mlieBracket 𝓘(ℝ, E) X Y x) := by
  have hX' : ContDiffAt ℝ ∞ (X : E → E) x := contMDiffAt_vectorSpace_iff_contDiffAt.1 hX
  have hY' : ContDiffAt ℝ ∞ (Y : E → E) x := contMDiffAt_vectorSpace_iff_contDiffAt.1 hY
  have hZ' : ContDiffAt ℝ ∞ (Z : E → E) x := contMDiffAt_vectorSpace_iff_contDiffAt.1 hZ
  have h := Bundle.Trivial.connectionOfForm_commutator hA (hX'.differentiableAt (by simp))
    (hY'.differentiableAt (by simp)) (hZ'.of_le ENat.LEInfty.out)
  rw [Bundle.Trivial.mlieBracket_eq]
  refine Eq.trans ?_ h.symm
  refine (congrArg (fun L : E →L[ℝ] E => L (Z x)) (curvatureTwoForm_apply _ _ _ _)).trans ?_
  exact (add_sub_assoc _ _ _).symm

end Space

end ComparisonTheorems.FramingNumber
