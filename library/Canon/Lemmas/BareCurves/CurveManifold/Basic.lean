/-
Oriented manifolds of holomorphic curves with parameters.
-/
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.Manifold.SignedZeros.Atlas

/-!
# Oriented manifolds of curves

If the almost complex structure depends on enough parameters, the embedded holomorphic curves, each
with its parameter, are a manifold.  The parameter is a smooth function on it, with values in a
space of the same dimension.  The manifold has an orientation for which the Jacobian determinant of
the parameter has, at each regular curve, the sign of the curve.

## Main definitions

* `BareCurves.IsFreeCurve`: embedded curves whose linearised equation with parameters is onto.
* `BareCurves.IsCurveManifold`: the oriented manifold of these curves.

This file contains definitions for lemmas only.
-/

open Filter Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The clean curve `u`, which is not empty, is holomorphic for the structure with the parameter
`c`, and its linearised equation with parameters is onto. -/
structure IsFreeCurve (i : M → X) (J' : P → EndoField E X) (c : P) (u : BareMap (range i)) :
    Prop where
  nonempty : Nonempty u.carrier
  isClean : IsClean E u
  isHolomorphic : u.IsHolomorphic fun _ => J' c
  isOntoFor : IsOntoFor i (fun c _ => J' c) c u.toFun

/-- **The oriented manifold of the free curves** with parameters in `O`: its points `x` are the
curves `v x` with the parameters `c x`, up to isomorphism. -/
structure IsCurveManifold [IsManifold (𝓡 3) ∞ M] (i : M → X) {o : Manifold.Orientation (𝓡 3) M}
    (closes : C(Circle, OrientedFrameBundle o) → Prop) (J' : P → EndoField E X) (O : Set P)
    {𝓜 : Type} [TopologicalSpace 𝓜] (κ : 𝓜 → OpenPartialHomeomorph 𝓜 P) (c : 𝓜 → P)
    (v : 𝓜 → BareMap (range i)) : Prop where
  isOrientedAtlas : IsOrientedAtlas κ
  smoothAt : ∀ x, SmoothAt κ c x
  isFreeCurve : ∀ x, c x ∈ O ∧ IsFreeCurve i J' (c x) (v x)
  exists_eq : ∀ e ∈ O, ∀ u, IsFreeCurve i J' e u → ∃ x, c x = e ∧ u.IsIsomorphic (v x)
  eq_of_isIsomorphic : ∀ x x', c x = c x' → (v x).IsIsomorphic (v x') → x = x'
  /-- The curve depends continuously on the point. -/
  exists_tendsto : ∀ x, ∃ A, Tendsto v (𝓝 x) (((v x).exactApproach A).map Sigma.fst)
  /-- The holomorphic curves near `v x` belong to points near `x`. -/
  eventually_exists_eq : ∀ x, ∀ U ∈ 𝓝 x, ∀ A, ∀ᶠ q in 𝓝 (c x) ×ˢ (v x).exactApproach A,
    q.2.1.IsHolomorphic (fun _ => J' q.1) → ∃ x' ∈ U, c x' = q.1 ∧ q.2.1.IsIsomorphic (v x')
  /-- At a regular curve the determinant of the parameters has its sign. -/
  jacobianSign_eq : ∀ x, ∀ s : ℤˣ, HasSignFor (J' (c x)) i closes (v x).toFun s →
    jacobianSign κ c x = s

end BareCurves
