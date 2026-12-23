import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Topology.VectorBundle.ContinuousFunctor
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic


open Bundle Set
open scoped ContDiff Bundle

namespace CovariantDerivative

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N]

noncomputable def christoffel [FiniteDimensional ℝ F]
    (cov : CovariantDerivative J F (TangentSpace J : N → Type _)) (y : N) :
    F →L[ℝ] F →L[ℝ] F :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ F F
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord i)) ∘L
    (cov (FiberBundle.extend F (x := y) ((Module.finBasis ℝ F) i : TangentSpace J y)) y :
      F →L[ℝ] F)

end CovariantDerivative

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N] [RiemannianBundle (fun y : N => TangentSpace J y)]

noncomputable def submanifoldSecondFundamentalForm [FiniteDimensional ℝ F]
    (cov : CovariantDerivative J F (TangentSpace J : N → Type _)) (f : M → N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] normalSpace I J f x :=
  haveI : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ F)
  haveI : CompleteSpace (TangentSpace J (f x)) := FiniteDimensional.complete ℝ _
  haveI : (normalSpace I J f x).HasOrthogonalProjection := by
    unfold normalSpace Bundle.orthogonalComplement; infer_instance
  ContinuousLinearMap.compL ℝ E F (normalSpace I J f x)
      ((normalSpace I J f x).orthogonalProjectionOnto : F →L[ℝ] normalSpace I J f x) ∘L
    (fderivWithin ℝ (fderivWithin ℝ (writtenInExtChartAt I J x f) (range I)) (range I)
        (extChartAt I x x) +
      ((cov.christoffel (f x)).bilinearComp (mfderiv I J f x : E →L[ℝ] F)
        (mfderiv I J f x : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] F))

end Manifold
