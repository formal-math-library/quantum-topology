/-
The value of the relative first Pontryagin class on the fundamental class.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollarCurvature
import Canon.Lemmas.ComparisonTheorems.FramingNumber.FundamentalValue
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginPeriods

/-!
# The value of the relative first Pontryagin class on the fundamental class

Let `W` be a compact oriented four-manifold with framed boundary.  The first Pontryagin class of `W`
relative to the framing has on the fundamental class the value `∫_W -tr (R ∧ R) / 8π²`, for every
connection for which the outward normal and the framing are parallel near the boundary.

## Main result

* `ComparisonTheorems.FramingNumber.evalChain_eq_integral_pontryaginForm`.
-/

open AlgebraicTopology Manifold
open scoped ContDiff Topology

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- **The value of the relative first Pontryagin class on the fundamental class is the integral of
the Pontryagin form.** -/
theorem evalChain_eq_integral_pontryaginForm {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    {W : BordismB.Bounding (𝓡 3) M o} [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]
    {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W.carrier => TangentSpace boundingCorners x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hp : IsParallelNearBoundary W τ cov) (X : CollapsedTangentBundle W τ)
    {e : relativeCohomology ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4}
    (he : IsChernClass (Complexified (EuclideanSpace ℝ (Fin 4))) (fun y => Complexified (X.E y)) 2
      (-relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4 e))
    {z : singularChain W.carrier 4} (hz : IsFundamentalCycle W.orientation z) :
    (relativeCohomology.evalChain ℤ ℤ z hz.2.1 (relativeCohomology.map ℤ ℤ 4 (collapse W)
      (fun _ hx => KTheory.collapseIncl_of_mem hx) e) : ℝ) =
      integral boundingCorners W.orientation (Manifold.pontryaginForm cov) := by
  obtain ⟨h1, h2⟩ := representsClass_pontryaginForm hτ hsmooth hcov hp X he
  obtain ⟨K, hK, hKi, hK0⟩ := exists_isCompact_pontryaginForm_eq_zero hcov hsmooth hp
  refine (integral_eq_evalChain W h1 (fun x hx => ?_) h2 hz).symm
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h =>
    Set.disjoint_left.1 (boundingCorners.disjoint_interior_boundary) (hKi h) hx] with y hy
  exact hK0 y hy

end ComparisonTheorems.FramingNumber
