/-
Tests of the connections for which a boundary framing is parallel.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollarCurvature
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CurvatureForm
import Canon.Lemmas.Manifold.Pontryagin.CollarCoframe
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Manifold.Models.QuaternionFramingNumber
import Canon.FurtherNotions.FramingNumber.BoundaryParallelConnection

/-!
# Tests of the connections for which a boundary framing is parallel

* There is such a connection for every smooth framing, and near the boundary there is only one
  (`nonempty_boundaryParallelConnection`, `eventually_eq`).
* It has a curvature, which vanishes near the boundary, and the integral of its Pontryagin form does
  not depend on the choice (`exists_isCurvature`, `integral_pontryaginForm_eq`).
* For a manifold without boundary every smooth connection will do (`exists_eq_of_isEmpty`).
* For the four-ball and the quaternion framing of the three-sphere the integral is two, so that a
  flat connection is not of this kind (`integral_quatFrame`, `not_isCurvature_zero`,
  `exists_ne_quatFrame`); hence not every smooth connection is (`exists_forall_ne`).
* `Manifold.IsFramingNumber` takes its integral over such a connection (`isFramingNumber_iff`).
-/

namespace ComparisonTheorems.FramingNumber.BoundaryParallelTest

open BordismB.Bounding Manifold
open scoped Manifold ContDiff Topology

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (W : BordismB.Bounding (𝓡 3) M o)
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)

include hτ

/-- **Existence.**  There is such a connection for every smooth framing. -/
theorem nonempty_boundaryParallelConnection : Nonempty (BoundaryParallelConnection W hτ) :=
  let ⟨cov, hcov, hpar⟩ := exists_connection_isParallelNearBoundary W hτ
  ⟨⟨cov, hcov, hpar⟩⟩

variable {W}

/-- **Near the boundary** all these connections are the same. -/
theorem eventually_eq (D D' : BoundaryParallelConnection W hτ) :
    ∀ᶠ x in 𝓝ˢ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier),
      ∀ s : (y : W.carrier) → TangentSpace boundingCorners y,
        MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
            (fun y => Bundle.TotalSpace.mk' BoundingModel y (s y)) x →
          D.toCovariantDerivative s x = D'.toCovariantDerivative s x := by
  obtain ⟨ε, hε, h⟩ := connectionForm_eq_of_isParallelNearBoundary W hτ D.isParallel D'.isParallel
  filter_upwards [(isOpen_collarNhd W ε).mem_nhdsSet.2 (boundary_subset_collarNhd W hε)]
    with x hx s hs
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := tangentCoordChange_cov D.toCovariantDerivative (mem_extChartAt_source x) hs v
  have h2 := tangentCoordChange_cov D'.toCovariantDerivative (mem_extChartAt_source x) hs v
  rw [h x x (mem_extChartAt_source x) hx] at h2
  have hid (w : TangentSpace boundingCorners x) : tangentCoordChange boundingCorners x x x w = w :=
    tangentCoordChange_self (mem_extChartAt_source x)
  exact (hid _).symm.trans ((h1.trans h2.symm).trans (hid _))

/-- **The curvature** exists and vanishes near the boundary. -/
theorem exists_isCurvature (D : BoundaryParallelConnection W hτ) :
    ∃ R, IsCurvature D.toCovariantDerivative R ∧
      ∀ᶠ x in 𝓝ˢ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier), R x = 0 := by
  refine ⟨curvatureForm D.toCovariantDerivative, isCurvature_curvatureForm D.contMDiff, ?_⟩
  filter_upwards [eventually_chartCurvature_eq_zero D.contMDiff hτ D.isParallel] with x hx
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  refine (curvatureForm_eq_chartCurvature D.contMDiff x (v 0) (v 1) w).trans ?_
  rw [hx]
  rfl

/-- **The Pontryagin integral** does not depend on the connection. -/
theorem integral_pontryaginForm_eq [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]
    (D D' : BoundaryParallelConnection W hτ) :
    Manifold.integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation
        (Manifold.pontryaginForm D'.toCovariantDerivative) =
      Manifold.integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation
        (Manifold.pontryaginForm D.toCovariantDerivative) :=
  integral_pontryaginForm_eq_of_isParallelNearBoundary W hτ D.contMDiff D'.contMDiff D.isParallel
    D'.isParallel

end General

/-- For a manifold without boundary every smooth connection is of this kind. -/
theorem exists_eq_of_isEmpty {M : Type} [TopologicalSpace M] [IsEmpty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (W : BordismB.Bounding (𝓡 3) M o)
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    {cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    ∃ D : BoundaryParallelConnection W hτ, D.toCovariantDerivative = cov :=
  ⟨⟨cov, hcov, 1, one_pos, fun _ _ _ p => isEmptyElim p.2⟩, rfl⟩

/-- **The link with `Manifold.IsFramingNumber`**, which asks for one such connection. -/
theorem isFramingNumber_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hF : IsFraming o τ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ) (p : ℝ) :
    letI : MeasurableSpace BoundingModel := borel BoundingModel
    haveI : BorelSpace BoundingModel := ⟨rfl⟩
    IsFramingNumber o τ p ↔ ∃ (W : BordismB.Bounding (𝓡 3) M o) (s : ℤ)
      (D : BoundaryParallelConnection W hτ), IsSignature 1 W.orientation s ∧
        p = Manifold.integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation
          (Manifold.pontryaginForm D.toCovariantDerivative) - 3 * s :=
  ⟨fun ⟨_, _, W, s, cov, hs, hcov, hpar, hp⟩ => ⟨W, s, ⟨cov, hcov, hpar⟩, hs, hp⟩,
    fun ⟨W, s, D, hs, hp⟩ => ⟨hF, hτ, W, s, D.toCovariantDerivative, hs, D.contMDiff, D.isParallel,
      hp⟩⟩

/-- **The quaternion framing** of the three-sphere: the Pontryagin integral of each such connection
on the four-ball is two. -/
theorem integral_quatFrame (D : BoundaryParallelConnection fourBall isLocalFrameOn_quatFrame) :
    letI : MeasurableSpace BoundingModel := borel BoundingModel
    haveI : BorelSpace BoundingModel := ⟨rfl⟩
    Manifold.integral ((𝓡∂ 1).prod (𝓡 3)) fourBall.orientation
      (Manifold.pontryaginForm D.toCovariantDerivative) = 2 := by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  exact integral_pontryaginForm_fourBall_quatFrame D.contMDiff D.isParallel

/-- A flat connection on the four-ball is not of this kind for the quaternion framing of its
boundary. -/
theorem not_isCurvature_zero (D : BoundaryParallelConnection fourBall isLocalFrameOn_quatFrame) :
    ¬ IsCurvature D.toCovariantDerivative 0 := fun h => by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  have h1 := integral_quatFrame D
  have h0 : ComparisonTheorems.FramingNumber.pontryaginForm (I := boundingCorners)
      (M := fourBall.carrier) 0 = (0 : ℝ) • 0 := by
    funext x
    ext v
    rw [pontryaginForm_apply_sum]
    simp [altSum]
  rw [← pontryaginForm_curvatureForm D.contMDiff, ← (isCurvature_iff D.contMDiff).1 h, h0] at h1
  simp [Manifold.integral] at h1
  have h2 : (2 : ℝ) = 0 := by
    refine h1.symm.trans (finsum_eq_zero_of_forall_eq_zero fun c => ?_)
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    exact mul_eq_zero_of_right _ rfl
  exact two_ne_zero h2

/-- The flat connection of four-space gives a smooth connection on the four-ball for which the
outward normal and the quaternion framing are not parallel near the boundary. -/
theorem exists_ne_quatFrame :
    ∃ cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
        (fun x : fourBall.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
        ∀ D : BoundaryParallelConnection fourBall isLocalFrameOn_quatFrame,
          D.toCovariantDerivative ≠ cov := by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨cov, hsm, hcov⟩ := exists_covariantDerivative_of_immersion contMDiff_fourBallVal
    fourBallDeriv fourBallDeriv_apply (contDiff_const (c := 0))
  refine ⟨cov, hsm, fun D h => ?_⟩
  have h1 := integral_quatFrame D
  rw [h, integral_pontryaginForm_fourBall contDiff_const hsm hcov] at h1
  simp [pontryaginDensity, localCurvature, altSum] at h1

/-- Not every smooth connection is of this kind. -/
theorem exists_forall_ne : ∃ (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
    (o : Manifold.Orientation (𝓡 3) M) (W : BordismB.Bounding (𝓡 3) M o)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)),
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      ∀ D : BoundaryParallelConnection W hτ, D.toCovariantDerivative ≠ cov :=
  ⟨_, _, _, _, _, fourBall, quatFrame, isLocalFrameOn_quatFrame, exists_ne_quatFrame⟩

end ComparisonTheorems.FramingNumber.BoundaryParallelTest
