import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# The hyperbolic plane and surfaces cut along a curve

## Main definitions

* `UpperHalfPlane.poincareBivector`: the bivector dual to the hyperbolic area form.
* `UpperHalfPlane.displacementLength`: the least displacement of a motion of the plane.
* `SplitSurface`: a surface cut along a subset, with its two sides.
-/

open Topology Filter Matrix UpperHalfPlane
open scoped MatrixGroups Manifold ContinuousMap

noncomputable section

universe u

variable {S : Type u} [TopologicalSpace S]

namespace UpperHalfPlane

def poincareBivector (z : ℍ) : Module.Dual ℝ ℂ →ₗ[ℝ] Module.Dual ℝ ℂ →ₗ[ℝ] ℝ :=
  z.im ^ 2 • LinearMap.mk₂ ℝ (fun a b : Module.Dual ℝ ℂ => a 1 * b Complex.I - a Complex.I * b 1)
    (fun _ _ _ => by simp only [LinearMap.add_apply]; ring)
    (fun _ _ _ => by simp only [LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [LinearMap.add_apply]; ring)
    (fun _ _ _ => by simp only [LinearMap.smul_apply, smul_eq_mul]; ring)

def displacementLength (g : PGL(2, ℝ)) : ℝ :=
  ⨅ z : ℍ, dist (g • z) z

end UpperHalfPlane

variable (S) in
structure SplitSurface (α : Set S) where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  proj : C(carrier, S)
  isQuotientMap_proj : IsQuotientMap proj
  isEmbedding_interior : IsEmbedding fun y : (𝓡∂ 2).interior carrier => proj y
  image_interior : proj '' (𝓡∂ 2).interior carrier = αᶜ
  plus : Set carrier
  minus : Set carrier
  disjoint_plus_minus : Disjoint plus minus
  plus_union_minus : plus ∪ minus = (𝓡∂ 2).boundary carrier
  isEmbedding_plus : IsEmbedding fun y : plus => proj y
  image_plus : proj '' plus = α
  isEmbedding_minus : IsEmbedding fun y : minus => proj y
  image_minus : proj '' minus = α

attribute [instance] SplitSurface.topologicalSpace SplitSurface.t2Space SplitSurface.chartedSpace
